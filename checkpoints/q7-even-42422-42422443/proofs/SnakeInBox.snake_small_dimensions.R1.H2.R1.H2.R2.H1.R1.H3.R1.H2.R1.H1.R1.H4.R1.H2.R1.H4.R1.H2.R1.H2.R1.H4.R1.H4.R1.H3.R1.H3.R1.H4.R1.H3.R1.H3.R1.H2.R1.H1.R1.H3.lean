import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37867 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389500989) (lf 7674512145478718750734) (lf 286725)) (node (lf 55528894341157) (lf 119855693643822) (lf 6789140497428692369440) (lf 55528894341157)) (node (lf 8523341871) (lf 963864884029276204) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 9298194953222417596492) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1812045835) (lf 3391789) (lf 828740403741523982) (lf 1812045835)) (node (lf 33538124898317) (lf 963872580610506757) (lf 7674638258362913259556) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 119852807864366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 9298240002412830916708) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10134659219) (lf 3359063) (lf 7231970434992514236436) (lf 10134659219)) (node (lf 12550856883) (lf 138547525812302) (lf 7674692312553558081592) (lf 12550856883)) (node (lf 100344827939107644646129676) (lf 9371909858729212428340) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1022420480512458788) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698111115) (lf 3539325) (lf 846759199492243478) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 1080990361923141637) (lf 891820485338775620) (lf 9076653868811560468630)) (node (lf 119311307530389) (lf 9371864826031473524794) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 7010402336126691033100) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 1148555360443678910) (lf 5903651735997144842254) (lf 1204363)) (node (lf 8412526040113757855876) (lf 837768495663366196) (lf 8191147090228696973344) (lf 8412526040113757855876)) (node (lf 17047216314) (lf 9371909854331165917228) (lf 17047216314) (lf 17047216314)) (node (lf 1567320846287716428) (lf 1135026961187029070) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 81000834017446539126980612) (lf 3506485) (lf 7674728318260832927758) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1144016568860000314) (lf 999889283538714660) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 1144034160575987758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 124803965747212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295408787) (lf 3539291) (lf 7969930269934786052116) (lf 14295408787)) (node (lf 93091568025198314593337364) (lf 1135023663256404052) (lf 972878680756518968) (lf 93091568025198314593337364)) (node (lf 52232104534087) (lf 8412553067204515938358) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 103364831690892) (lf 126452897726469) (lf 8191246163922941165590) (lf 103364831690892)) (node (lf 34638710399003) (lf 1144046255808168048) (lf 999913473465630800) (lf 34638710399003)) (node (lf 52232775720983) (lf 8855401027962940342330) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 8191029985643268849676) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 122887) (lf 3383707) (lf 7305631307199385174030) (lf 122887)) (node (lf 1384489) (lf 1035926879268028468) (lf 7674701306558673305632) (lf 1384489)) (node (lf 499761) (lf 98961281417262) (lf 499761) (lf 499761)) (node (lf 140202699612375) (lf 8855419056655101018196) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370723237347941498886) (lf 3375425) (lf 6789077440436839301140) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 1026932871938015239) (lf 7674701309857208188966) (lf 34637770711055)) (node (lf 14027399367) (lf 7822257255745224917044) (lf 14027399367) (lf 14027399367)) (node (lf 1007725) (lf 882786899080019988) (lf 1007725) (lf 1007725))) (node (node (lf 963870386017198214) (lf 3506535) (lf 6493974572352735019030) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 1135024762163740677) (lf 891816086486958140) (lf 9002839869819446395028)) (node (lf 16174948553) (lf 1135007169977630774) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 1022431477239513148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228079631) (lf 94567060324396) (lf 7969714100451206758426) (lf 4228079631)) (node (lf 9224218816401005428890) (lf 810742496161595436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 7231862344203410636812) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253511) (lf 3162391) (lf 8191102044336818536462) (lf 1253511)) (node (lf 1400875) (lf 981884780365135877) (lf 936836689597956128) (lf 1400875)) (node (lf 1613893) (lf 102259816349742) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 9371927891819419615318) (lf 811043) (lf 811043))) (node (node (lf 5436219409) (lf 3539277) (lf 8191075026037589147668) (lf 5436219409)) (node (lf 132503030833297) (lf 116557158711374) (lf 8191210149419573297200) (lf 132503030833297)) (node (lf 14698504331) (lf 963869282075787316) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 1022431474957811738) (lf 1958115) (lf 1958115))) (node (node (lf 14563877015) (lf 3359091) (lf 6936768487716607623190) (lf 14563877015)) (node (lf 101717107957927) (lf 1135026961791287386) (lf 8191237178713918963774) (lf 101717107957927)) (node (lf 14698569923) (lf 8486529194683838267446) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 124807723843652) (lf 958563) (lf 958563))) (node (node (lf 1335331) (lf 1135001673023848492) (lf 846761399320805402) (lf 1335331)) (node (lf 12685107373) (lf 7527109346167288709164) (lf 12685107373) (lf 12685107373)) (node (lf 1549287205720621080) (lf 9371900864724097204300) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 135256306548920) (lf 882782498953134092) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 286739) (lf 139105000128748) (lf 5903633721598635327502) (lf 286739)) (node (lf 125905424130211) (lf 126452897726510) (lf 7674584212968361459744) (lf 125905424130211)) (node (lf 69823216705591) (lf 1144008871808450604) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825607806998102042) (lf 9372081008709192351820) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 10403029131) (lf 3522861) (lf 7674692289463813898254) (lf 10403029131)) (node (lf 33538124849165) (lf 981886982408585274) (lf 828752497564123172) (lf 33538124849165)) (node (lf 1630279) (lf 981901273039798318) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 9372026979807314968678) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403111059) (lf 3490135) (lf 846758099980615700) (lf 10403111059)) (node (lf 12550824083) (lf 963886874261880837) (lf 7674701319752812838968) (lf 12550824083)) (node (lf 114912724033677) (lf 9298140896832749518900) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1022431475628900388) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805797005) (lf 3441023) (lf 7305766419586253045782) (lf 10805797005)) (node (lf 3825655833) (lf 1135033558861054054) (lf 936856481612562500) (lf 3825655833)) (node (lf 134704470204565) (lf 1035930175722340410) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056403) (lf 8190993956846249820172) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 8523849841) (lf 7231817309306648477710) (lf 1597587)) (node (lf 56628540203047) (lf 98964972617780) (lf 7674674284960909033504) (lf 56628540203047)) (node (lf 4228358177) (lf 9371927868729675431980) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 1144039658134208590) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11610988683) (lf 3473719) (lf 7969885230639977381902) (lf 11610988683)) (node (lf 130304007577741) (lf 112159112151116) (lf 792724800056721446) (lf 130304007577741)) (node (lf 1646665) (lf 1135033558256893998) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 1022405085873045518) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295670933) (lf 3318163) (lf 972858890352525332) (lf 14295670933)) (node (lf 103916265447603) (lf 1144030862511161428) (lf 999900279326097464) (lf 103916265447603)) (node (lf 100949364644900102929432590) (lf 9371783759039157452854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 1022431476434206768) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214813711) (lf 139647037456389) (lf 936831192845123606) (lf 2214813711)) (node (lf 94905178124558541550665754) (lf 1144052852877934716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 8486484160886587736122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 6493974566855176880140) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1171591) (lf 3260681) (lf 8191075022739054264334) (lf 1171591)) (node (lf 7046766631) (lf 1080962875676033076) (lf 855771897110446112) (lf 7046766631)) (node (lf 466977) (lf 1035926877187244078) (lf 466977) (lf 466977)) (node (lf 14966988961) (lf 9298185950421209350228) (lf 14966988961) (lf 14966988961))) (node (node (lf 9664848006) (lf 3547567) (lf 675621314140225556) (lf 9664848006)) (node (lf 91277957943850287122169870) (lf 1080976068271767557) (lf 999890383050342438) (lf 91277957943850287122169870)) (node (lf 14564335817) (lf 8855274923874838855732) (lf 14564335817) (lf 14564335817)) (node (lf 1007727) (lf 1022401787874983958) (lf 1007727) (lf 1007727))) (node (node (lf 2214797335) (lf 3228009) (lf 7231844335302459260950) (lf 2214797335)) (node (lf 34638441930791) (lf 1144031962022789206) (lf 936852082760745020) (lf 34638441930791)) (node (lf 5839167571) (lf 8855392018564662329398) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 124807187071036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375530511) (lf 981879282806915077) (lf 6494001596149522546714) (lf 6375530511)) (node (lf 4094124077) (lf 8412526040109193527340) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 981896874993238092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 7010555458514021908492) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1253509) (lf 3522847) (lf 7231916388498450808846) (lf 1253509)) (node (lf 3959808043) (lf 1080963973643681799) (lf 8191327234213792120864) (lf 3959808043)) (node (lf 55531042086981) (lf 1035930175722176558) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 9372081014206750490710) (lf 1859747) (lf 1859747))) (node (node (lf 14026940559) (lf 3490127) (lf 7010501419716539875348) (lf 14026940559)) (node (lf 131953275011216) (lf 119852807864325) (lf 882802290967740464) (lf 131953275011216)) (node (lf 51132458688581) (lf 1135006070466002996) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859787) (lf 1022413883174158368) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 3506547) (lf 8191147084731138834454) (lf 12416458905)) (node (lf 135802505339063) (lf 1144034161180262490) (lf 891817186803892286) (lf 135802505339063)) (node (lf 51132995625029) (lf 8855473083357955145782) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 124807858061382) (lf 974931) (lf 974931))) (node (node (lf 3422871587) (lf 1144008871808172039) (lf 855768597770256410) (lf 3422871587)) (node (lf 16980091061) (lf 8486340038001930223660) (lf 16980091061) (lf 16980091061)) (node (lf 1777879) (lf 8855401037858544992332) (lf 1777879) (lf 1777879)) (node (lf 1024123) (lf 936825695286984716) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 6936651389728249266190) (lf 1138821)) (node (lf 99517413531813) (lf 138546786975749) (lf 7010510433512864399392) (lf 99517413531813)) (node (lf 4228309039) (lf 8486457131592242069548) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967331803290) (lf 1135023662652096590) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 11476787339) (lf 3457327) (lf 846754802251038734) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1035930177937129530) (lf 7674692301558441803812) (lf 90673421238059478307651596)) (node (lf 56630687948871) (lf 1144030862041055278) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 1022405085738827788) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14161240211) (lf 3277145) (lf 7674701299961603538964) (lf 14161240211)) (node (lf 29140480991253) (lf 1026937269984591877) (lf 7969876246530466807864) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 9371972909123995729972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 1130506871703568422) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684845197) (lf 3211649) (lf 8191210135125922136086) (lf 12684845197)) (node (lf 101717107974297) (lf 1144040758115811430) (lf 107759119597636) (lf 101717107974297)) (node (lf 9002984002601856041108) (lf 7896161328929044070458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 666609716838957068) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 211114689265776) (lf 693632414114856974) (lf 106501)) (node (lf 88859811120685952419553286) (lf 963869285229969460) (lf 7231970441589584003104) (lf 88859811120685952419553286)) (node (lf 516153) (lf 9371972904725949218860) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 1144046255204073550) (lf 8523604059) (lf 8523604059))) (node (node (lf 13758505101) (lf 3277113) (lf 936826794798612494) (lf 13758505101)) (node (lf 8707655931444491223180) (lf 963882476215304197) (lf 7010591501604692099110) (lf 8707655931444491223180)) (node (lf 7047028807) (lf 7527091336166825705524) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 882783598934523918) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838659603) (lf 3424613) (lf 6493947550754970746902) (lf 5838659603)) (node (lf 103916265447589) (lf 981902375571374166) (lf 855787289467928636) (lf 103916265447589)) (node (lf 44535523155985) (lf 8412634131997808754742) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735119) (lf 124806381764656) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 810742499852582956) (lf 82470352158742) (lf 4228128791)) (node (lf 105016045559979) (lf 981879282806931500) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110882003) (lf 8486529196882861523002) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547861) (lf 7305631306099873546252) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 204805) (lf 3244301) (lf 7674584203072756809742) (lf 204805)) (node (lf 7046832169) (lf 1135006071204577332) (lf 882793494069411872) (lf 7046832169)) (node (lf 97322144410151951708749891) (lf 837769590141796398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14899937440) (lf 9371981933915436531796) (lf 14899937440) (lf 14899937440))) (node (node (lf 2214731791) (lf 3342661) (lf 6051252713483388846100) (lf 2214731791)) (node (lf 3288719405) (lf 1135019264605519877) (lf 828759094633889840) (lf 3288719405)) (node (lf 6107537483) (lf 7822338320538517733428) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 1022431474689376278) (lf 811051) (lf 811051))) (node (node (lf 3825410069) (lf 3391851) (lf 720658409925640214) (lf 3825410069)) (node (lf 30239992635415) (lf 1026940570868416602) (lf 972880880585080892) (lf 30239992635415)) (node (lf 6107586579) (lf 8412679167994082541622) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 1130517868430622782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613844508686) (lf 1026915279751708679) (lf 7674638252865355120666) (lf 10551960982613844508686)) (node (lf 68723570860077) (lf 6863008545114027376684) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061472918) (lf 1135019264605536332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 792710507210866700) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1384593) (lf 3195173) (lf 792711605917188110) (lf 1384593)) (node (lf 11611234467) (lf 1135007170716205110) (lf 6494001601647080685604) (lf 11611234467)) (node (lf 117111747289283) (lf 112155421147182) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 8855473103149164445786) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879587985) (lf 3260753) (lf 6936723450620822208532) (lf 11879587985)) (node (lf 3691421747) (lf 125353251864654) (lf 8191291214212866113584) (lf 3691421747)) (node (lf 44535388872717) (lf 8412670159695316156468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1130507970812559392) (lf 1663147) (lf 1663147))) (node (node (lf 3959644179) (lf 3187075) (lf 7674674279463350894614) (lf 3959644179)) (node (lf 105015642841239) (lf 1080989263820882020) (lf 936853183077679166) (lf 105015642841239)) (node (lf 48933972254741) (lf 918836583800078394) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 124808529248336) (lf 679987) (lf 679987))) (node (node (lf 12013838499) (lf 102263641554990) (lf 936833391063072794) (lf 12013838499)) (node (lf 4228341815) (lf 918828887218683948) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 8486484170782192386124) (lf 14564368585) (lf 14564368585)) (node (lf 2072827) (lf 5682263785514463297550) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 7674521152677973508110) (lf 1138823)) (node (lf 6641602578041397330052) (lf 139646903238702) (lf 6936768493214165762080) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 8043744281021662281772) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718605909) (lf 1135024762163740750) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 7969849201842958352398) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 1135009369000722437) (lf 855774095328395300) (lf 103915728511147)) (node (lf 118210990497987) (lf 1026940568519524398) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798918) (lf 1022424876948422668) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801155093) (lf 3391835) (lf 7674728321559367811092) (lf 46732801155093)) (node (lf 33538661720085) (lf 1080980466318344197) (lf 8191246182614638837816) (lf 33538661720085)) (node (lf 52232238784583) (lf 9298239976024551850036) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 1022431475763118118) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 112159246352389) (lf 882787996511272982) (lf 12684796045)) (node (lf 12416622761) (lf 1135039056553410672) (lf 999907975236386886) (lf 12416622761)) (node (lf 52232775721043) (lf 9298113878533520130106) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566549) (lf 7231799293808627335180) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1155205) (lf 3293443) (lf 6789122473134578204686) (lf 1155205)) (node (lf 1035920284480454790) (lf 981883683873701940) (lf 8191201133424225517600) (lf 1035920284480454790)) (node (lf 4094107697) (lf 9372026947921477763116) (lf 4094107697) (lf 4094107697)) (node (lf 8523604047) (lf 9298122900026426048596) (lf 8523604047) (lf 8523604047))) (node (node (lf 5301739535) (lf 3473723) (lf 78072305647630) (lf 5301739535)) (node (lf 34637904994343) (lf 981896877879017548) (lf 7231970444888118886438) (lf 34637904994343)) (node (lf 5973352521) (lf 9297978767246163886132) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 124804100063246) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 118209782145171) (lf 3359079) (lf 7674539171474529533974) (lf 118209782145171)) (node (lf 134702591025301) (lf 1035945571099918422) (lf 7969876248729490063420) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 954863182198456374) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114734831) (lf 1022424880169648188) (lf 17114734831) (lf 17114734831))) (node (node (lf 6375858209) (lf 837764097751072812) (lf 7010483408616565243930) (lf 6375858209)) (node (lf 105015911211163) (lf 1144008871808188460) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653084887) (lf 8855473085556978401338) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 720652913172807692) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598057) (lf 3178773) (lf 7010510423617259749390) (lf 598057)) (node (lf 12416524455) (lf 1144013270459334708) (lf 7969885240535582031904) (lf 12416524455)) (node (lf 13624729795) (lf 1080963973643681838) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8412697199984778100822) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3375437) (lf 7231844334202947633172) (lf 3288473613)) (node (lf 62125695672361) (lf 1144026464464650316) (lf 8191201142220318539824) (lf 62125695672361)) (node (lf 13758980291) (lf 8486421107193269551156) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 1130525562327777302) (lf 1941731) (lf 1941731))) (node (node (lf 5973155865) (lf 3539307) (lf 8191093041535610290198) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 1080983764853276677) (lf 7305793463174249873470) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 8486484158687564480566) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 1130525565012131902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270361) (lf 1080958477495304236) (lf 7010609509406131847194) (lf 270361)) (node (lf 68723570810925) (lf 8412535047308448284716) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549287205854937160) (lf 8412670172889455689804) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577667257) (lf 7231970430594467725324) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1646761) (lf 3211559) (lf 7010591488410552565774) (lf 1646761)) (node (lf 12550758539) (lf 918836587491065914) (lf 6936768495413189017636) (lf 12550758539)) (node (lf 125907840344261) (lf 1080976068271767598) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 9372026973210245202010) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1204243) (lf 3424597) (lf 7231952420594004721684) (lf 1204243)) (node (lf 12282405043) (lf 131950321729614) (lf 999895880608481328) (lf 12282405043)) (node (lf 59928551661581) (lf 8043744285419708792884) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389533805) (lf 124805307924512) (lf 8389533805) (lf 8389533805))) (node (node (lf 50031738707979) (lf 3416479) (lf 7010609507207108591638) (lf 50031738707979)) (node (lf 9076653869361651925158) (lf 1135032459483644004) (lf 104460584714302) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 8412634134196832010298) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007267) (lf 15234564188) (lf 2007267) (lf 2007267))) (node (node (lf 29140078338083) (lf 9060335662) (lf 999883785980575770) (lf 29140078338083)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 52233044189267) (lf 8855464088253328293964) (lf 52233044189267) (lf 52233044189267)) (node (lf 2072701) (lf 6936642382528994508814) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 548869) (lf 8389369917) (lf 8191020979543525720078) (lf 548869)) (node (lf 88253503491431971867082756) (lf 119855827861550) (lf 6936714450018637217824) (lf 88253503491431971867082756)) (node (lf 1040447) (lf 1026915279751987244) (lf 1040447) (lf 1040447)) (node (lf 104576584825608357357961242) (lf 9371981929517390020684) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 2885787659) (lf 3440941) (lf 7010609502809062080526) (lf 2885787659)) (node (lf 33538393350181) (lf 963872583899070522) (lf 792723700545093668) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 126450682937390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 9372026978707803340900) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10403094675) (lf 3408215) (lf 7305757411287486660628) (lf 10403094675)) (node (lf 12282388643) (lf 139646433083397) (lf 846777891189915704) (lf 12282388643)) (node (lf 114912724082885) (lf 8412697181293080428596) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 1022421580024102948) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698373275) (lf 3359103) (lf 8191201127926667378710) (lf 14698373275)) (node (lf 1515577) (lf 1080990363332509798) (lf 7969930296323065118788) (lf 1515577)) (node (lf 117112149942421) (lf 954865381221711930) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 7231763265011608305676) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335435) (lf 1148555360443547838) (lf 6493947546356924235790) (lf 1335435)) (node (lf 1368103) (lf 837768495797583924) (lf 792721502327144480) (lf 1368103)) (node (lf 17047216310) (lf 8412697176895033917484) (lf 17047216310) (lf 17047216310)) (node (lf 1567320846287667276) (lf 1144034160575987790) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 9887797121270128132100) (lf 3522869) (lf 882783598464761870) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 1144016568389681159) (lf 90166933553188) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 1135032458745249838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 124803965845516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147957909) (lf 3244381) (lf 936830092528189460) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 1135023662652096519) (lf 8191327247407931654200) (lf 93091568007182266614972436)) (node (lf 52232104501263) (lf 8486340043499488362550) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 1022424879364341808) (lf 7584211047) (lf 7584211047))) (node (node (lf 103364428988556) (lf 131950455947269) (lf 891795196571336726) (lf 103364428988556)) (node (lf 34638576115755) (lf 1144052852273938437) (lf 999917870841036888) (lf 34638576115755)) (node (lf 48934106488855) (lf 9298122885732774887482) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 675616916899020812) (lf 2072821) (lf 2072821)))) (node (node (node (lf 188423) (lf 3178761) (lf 7674566188674247294990) (lf 188423)) (node (lf 2751782949) (lf 1035926879402246196) (lf 7969849211738563002400) (lf 2751782949)) (node (lf 499745) (lf 963869282075574318) (lf 499745) (lf 499745)) (node (lf 139652943790294) (lf 9298140914424935563348) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 79174434898054) (lf 3408193) (lf 6936651393026784149524) (lf 79174434898054)) (node (lf 61027123585063) (lf 1026932874287022156) (lf 7969849215037097885734) (lf 61027123585063)) (node (lf 14564270279) (lf 8043618184630142189620) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 124804502618132) (lf 893003) (lf 893003))) (node (node (lf 963870385950048390) (lf 3539303) (lf 6789122477532624715798) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 1135024762768031830) (lf 8191246184813662093372) (lf 9002857884217955877012)) (node (lf 16174948497) (lf 7896161326730020814902) (lf 16174948497) (lf 16174948497)) (node (lf 7584194665) (lf 1022435875286089788) (lf 7584194665) (lf 7584194665))) (node (node (lf 6375563279) (lf 954857684640038917) (lf 720660608948895770) (lf 6375563279)) (node (lf 9224227823600260169882) (lf 7822230229749414133804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631447) (lf 9372080998813587701818) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 738667310877016076) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384583) (lf 3211543) (lf 747675610448707598) (lf 1384583)) (node (lf 3154485291) (lf 1035927976698888197) (lf 8191291205416773091360) (lf 3154485291)) (node (lf 55530505150531) (lf 954865381221548078) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 8855473100950141190230) (lf 1876195) (lf 1876195))) (node (node (lf 9731956877) (lf 3408207) (lf 720657311219318804) (lf 9731956877)) (node (lf 97318323159184) (lf 116557292929102) (lf 7674728336952530599984) (lf 97318323159184)) (node (lf 981896882577490058) (lf 981883680853704756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056431) (lf 124804905369626) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 3391859) (lf 7010555464011580047382) (lf 10805780629)) (node (lf 101717107957911) (lf 1135026961925505114) (lf 7674737351848366751806) (lf 101717107957911)) (node (lf 14698569875) (lf 8855464076158700388406) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1022439174357893188) (lf 958547) (lf 958547))) (node (node (lf 2617548835) (lf 1135001673158066220) (lf 7305766421785276301338) (lf 2617548835)) (node (lf 139100906021037) (lf 7822257251347178405932) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384981) (lf 8043744298613848326220) (lf 14564384981) (lf 14564384981)) (node (lf 135256306548920) (lf 8191237151226128269324) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 548883) (lf 1139548161054703804) (lf 6124994650483552600078) (lf 548883)) (node (lf 99517413499043) (lf 131948911902725) (lf 738678305993293856) (lf 99517413499043)) (node (lf 4228341807) (lf 7896161321232462676012) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 981901273039798350) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11476770955) (lf 3359023) (lf 7969840194643703595022) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1026922978548154426) (lf 828752498369429540) (lf 90671650296583557193433100)) (node (lf 47834058006599) (lf 1026937269984591918) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 9372081023002843512934) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3539287) (lf 846758100785922068) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 963886877416013908) (lf 855785090444673080) (lf 6863008549520194945170)) (node (lf 130306155323533) (lf 9371927873127721943092) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 124805576359972) (lf 16175177957) (lf 16175177957))) (node (node (lf 12684894363) (lf 3473791) (lf 7674701301061115166742) (lf 12684894363)) (node (lf 3825639449) (lf 1135033558256893959) (lf 972885277826285636) (lf 3825639449)) (node (lf 1098997070630109380) (lf 1080966172667134010) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 1040509) (lf 7305604285601620901902) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 98965106835508) (lf 828750298540867616) (lf 88858040197222780681601030)) (node (lf 516157) (lf 8486529189186280128556) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 1080990361923141710) (lf 6376087639) (lf 6376087639))) (node (node (lf 13758472331) (lf 3506487) (lf 891790797719519246) (lf 13758472331)) (node (lf 103915460010125) (lf 112159246368844) (lf 8191147093527231856678) (lf 103915460010125)) (node (lf 4899528773) (lf 1135039055815114798) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 792711606386950158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 999880487445692436) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 1144030862041055239) (lf 7231979464182001549372) (lf 101716973740197)) (node (lf 100949364644899552838074382) (lf 918834384776822838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 96763667775536) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228128795) (lf 139646903238663) (lf 972859989058846742) (lf 4228128795)) (node (lf 94905178124558541550600218) (lf 918828887084220460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151126) (lf 8855419042361449857082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 6936696424625011425292) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1237127) (lf 3293449) (lf 720654012684435470) (lf 1237127)) (node (lf 3825541157) (lf 1135006070465789957) (lf 7305793446681575456800) (lf 3825541157)) (node (lf 401441) (lf 1080962874132037678) (lf 401441) (lf 401441)) (node (lf 14564335777) (lf 9371972926716181774420) (lf 14564335777) (lf 14564335777))) (node (node (lf 9597698182) (lf 3359043) (lf 8191029990041315360788) (lf 9597698182)) (node (lf 91277957943850287122137102) (lf 1080976069681348684) (lf 6936804530807277813808) (lf 91277957943850287122137102)) (node (lf 972891882211819716) (lf 9297996781644673400884) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 909387) (lf 1022405086409916438) (lf 909387) (lf 909387))) (node (node (lf 3825410071) (lf 3309929) (lf 7305631311597431685142) (lf 3825410071)) (node (lf 34638441930775) (lf 1144031962157006934) (lf 8191291220809935880252) (lf 34638441930775)) (node (lf 6107603027) (lf 9298113876334496874550) (lf 6107603027) (lf 6107603027)) (node (lf 7583965233) (lf 138001326604348) (lf 7583965233) (lf 7583965233))) (node (node (lf 6375858199) (lf 981879285692973100) (lf 6936723453919357091866) (lf 6375858199)) (node (lf 8389107771) (lf 8855247897879028072492) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 1026932871938031692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 7231916387398939181068) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1384581) (lf 3359011) (lf 7305703364793423233038) (lf 1384581)) (node (lf 3154468875) (lf 1080963975187660854) (lf 999887084515459104) (lf 3154468875)) (node (lf 97926090784102505085681668) (lf 1080966172666970158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 8855464095949909688410) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3539279) (lf 7231862348601457147924) (lf 10805715085)) (node (lf 131953274978448) (lf 119855693643854) (lf 8191246178216592326704) (lf 131953274978448)) (node (lf 42336231399437) (lf 1144013269854961716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 1022418281220735008) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 3539315) (lf 792716004769005590) (lf 14563942553)) (node (lf 101717107859607) (lf 1035953265466703877) (lf 7969930293024530235454) (lf 101717107859607)) (node (lf 46734814781461) (lf 9298239977124063477814) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 1022439174492110918) (lf 974899) (lf 974899))) (node (node (lf 87650737709102135901454371) (lf 1144008872412823596) (lf 8191210137324945391642) (lf 87650737709102135901454371)) (node (lf 16980091053) (lf 8855274919476792344620) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 9298122895628379537484) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 972854492306014220) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 7010438366023221690382) (lf 1204357)) (node (lf 125905692598437) (lf 138547391594542) (lf 7674593220167616217120) (lf 125905692598437)) (node (lf 69823216672815) (lf 8855392013067104190508) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126020317460381850) (lf 1144030862041055310) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 13624270987) (lf 3506479) (lf 7231979438893234110478) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 1080966172666970117) (lf 7969840206738331500580) (lf 90673421238057828838834188)) (node (lf 98530627489893313900199942) (lf 981902372551442478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 738667312957390860) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 7969849205141493235732) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1026937272199315540) (lf 882806688208945208) (lf 33538930286629)) (node (lf 1062963875027697804) (lf 8855473082258443518004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484325) (lf 1022424878693253158) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805747853) (lf 3277185) (lf 855766399552307222) (lf 10805747853)) (node (lf 12416639157) (lf 1144040758250029158) (lf 936857580318883910) (lf 12416639157)) (node (lf 1098995421161226388) (lf 8043735281518988918842) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 3162371) (lf 8191048001141289992206) (lf 172037)) (node (lf 127005875314855) (lf 963869285364187188) (lf 7305757417884556427296) (lf 127005875314855)) (node (lf 4228259873) (lf 8855473077860397006892) (lf 4228259873) (lf 4228259873)) (node (lf 69825364418639) (lf 1144052852273938510) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13758734477) (lf 3359035) (lf 972855591012335630) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 963882479369502796) (lf 7231952430489609371686) (lf 8707709976289488486540)) (node (lf 5436416069) (lf 8043600170231632674868) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 1022424877082640398) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5838921751) (lf 3457381) (lf 7010456384819777716246) (lf 5838921751)) (node (lf 103916265447573) (lf 1026938369496236037) (lf 8191210156016643063868) (lf 103916265447573)) (node (lf 62127843434513) (lf 8855355989767643299894) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 1022420481854636088) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375612439) (lf 810742499986800684) (lf 999881587628425238) (lf 6375612439)) (node (lf 105016045559963) (lf 1026915279751725100) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748167) (lf 8855464078357723643962) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 7674566187574735667212) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 335877) (lf 3260685) (lf 738668411193950222) (lf 335877)) (node (lf 7046897705) (lf 1144013269854748677) (lf 8191237162221244547104) (lf 7046897705)) (node (lf 13356277955) (lf 918834384642424878) (lf 13356277955) (lf 13356277955)) (node (lf 14899871904) (lf 9298239993616737894484) (lf 14899871904) (lf 14899871904))) (node (node (lf 3288473615) (lf 3162439) (lf 6789122476433113088020) (lf 3288473615)) (node (lf 62125695688749) (lf 1135019265209892940) (lf 8191183127821809025072) (lf 62125695688749)) (node (lf 6107553867) (lf 7896125296833490157620) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 124804636835862) (lf 614443) (lf 614443))) (node (node (lf 5972893717) (lf 3441003) (lf 8191075027137100775446) (lf 5972893717)) (node (lf 34638307581975) (lf 1035947767908483077) (lf 999902477678247996) (lf 34638307581975)) (node (lf 14430150867) (lf 8855401025763917086774) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990160) (lf 972881979761164350) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10551960982613844475918) (lf 1035922479140667397) (lf 792718202986954778) (lf 10551960982613844475918)) (node (lf 4094074925) (lf 7527091331768779194412) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 1144026463994495052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8191183108030599725068) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646737) (lf 3227941) (lf 8191147080333092323342) (lf 1646737)) (node (lf 12550774955) (lf 1144014369366392837) (lf 6789149506826970382372) (lf 12550774955)) (node (lf 125907840311491) (lf 954875276826345518) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162274341) (lf 9298194960918998990938) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14027071633) (lf 3293521) (lf 7010510426915794632724) (lf 14027071633)) (node (lf 3959857203) (lf 125353386082382) (lf 936845486496284720) (lf 3959857203)) (node (lf 59929625501773) (lf 8855392017465150701620) (lf 59929625501773) (lf 59929625501773)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3959644171) (lf 3219847) (lf 828744800982728726) (lf 3959644171)) (node (lf 105015642742935) (lf 1080989263955099748) (lf 972881979291402302) (lf 105015642742935)) (node (lf 51132995510293) (lf 7822338323837052616762) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 1130525566756962392) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476983971) (lf 112159112134702) (lf 936833391868379162) (lf 11476983971)) (node (lf 4228341807) (lf 7822338316140471222316) (lf 4228341807) (lf 4228341807)) (node (lf 1777865) (lf 8855419052257054507084) (lf 1777865) (lf 1777865)) (node (lf 2089211) (lf 5903624714399380570126) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204359) (lf 140204310257855) (lf 675618015605342222) (lf 1204359)) (node (lf 8412490009117514285188) (lf 139647037456430) (lf 7010555469509138186272) (lf 8412490009117514285188)) (node (lf 12819316918) (lf 8412679162496524402732) (lf 12819316918) (lf 12819316918)) (node (lf 68725718605901) (lf 1144031961552699470) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1155085) (lf 3391797) (lf 855762000700489742) (lf 1155085)) (node (lf 97318390292621) (lf 1135009369605242938) (lf 882795693897973796) (lf 97318390292621)) (node (lf 127008023060679) (lf 1035947767908483118) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 882782501033508876) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182836929063844724740) (lf 3440987) (lf 882786896999645204) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 1080980467727859796) (lf 891813888269008952) (lf 64324987297813)) (node (lf 44535523106831) (lf 9372026952319524274228) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 124805710676006) (lf 16980484269) (lf 16980484269))) (node (node (lf 846764701211852940) (lf 116557292929029) (lf 8191237156723686408214) (lf 846764701211852940)) (node (lf 12416622745) (lf 1144046255204073477) (lf 972891874896052304) (lf 12416622745)) (node (lf 48934106587207) (lf 9371900854828492554298) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 7305586270103599759372) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1220741) (lf 3416479) (lf 6936696425724523053070) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1026919677798285317) (lf 846764697855688736) (lf 8486322021408760414342)) (node (lf 4094107681) (lf 9372080991117006307372) (lf 4094107681) (lf 4094107681)) (node (lf 14967070935) (lf 9371909876321398472788) (lf 14967070935) (lf 14967070935))) (node (node (lf 5301723147) (lf 3506491) (lf 999877189581914126) (lf 5301723147)) (node (lf 26941189316623) (lf 981896878013235276) (lf 8191201136722760400934) (lf 26941189316623)) (node (lf 7047094345) (lf 9371765743541136310324) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960214593576) (lf 1022413882368851988) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 819738705199775878) (lf 3408231) (lf 693636812161368086) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 1080981565829988357) (lf 882808887232200764) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 981884780365332534) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 882808889312575548) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127759) (lf 918828887084204037) (lf 7231844337501482516506) (lf 1812127759)) (node (lf 9224227824150620029098) (lf 6715425585324827770924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 9298194943326812946490) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 6125057699778824273932) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 79791760605869320014184452) (lf 3195157) (lf 7305658328797149446158) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 918834384642424837) (lf 891800693324169248) (lf 11879653541)) (node (lf 14161600707) (lf 1135007169977434158) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8486484176279750525014) (lf 827491) (lf 827491))) (node (node (lf 5435957261) (lf 3440973) (lf 7674566191972782178324) (lf 5435957261)) (node (lf 7583703085) (lf 1144026463994478599) (lf 7231979457584931782704) (lf 7583703085)) (node (lf 14698520779) (lf 8855355988668131672116) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 1022405086678351898) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 3285391) (lf 7305658333195195957270) (lf 10268893333)) (node (lf 93696104730989123407757334) (lf 1080983766262743130) (lf 7674728344649111994430) (lf 93696104730989123407757334)) (node (lf 14698602707) (lf 8855419040162426601526) (lf 14698602707) (lf 14698602707)) (node (lf 132507124760752) (lf 1022425980218163268) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 270353) (lf 1080958476085460999) (lf 7305757414586021543962) (lf 270353)) (node (lf 103916399665325) (lf 8855256905078282829868) (lf 103916399665325) (lf 103916399665325)) (node (lf 1549287205854937112) (lf 8486457149184428113996) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16443449529) (lf 846753701934104588) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7379454317793767374980) (lf 3227943) (lf 7674674275065304383502) (lf 7379454317793767374980)) (node (lf 837764100167843978) (lf 918836587625283642) (lf 7010555471708161441828) (lf 837764100167843978)) (node (lf 125908377215173) (lf 1135019264605519918) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598382910851810972958756) (lf 9372081016405773746266) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1543675923) (lf 3473749) (lf 7969822183543728963604) (lf 1543675923)) (node (lf 12550840499) (lf 131950455947342) (lf 96764003319856) (lf 12550840499)) (node (lf 100344827939109294114947140) (lf 8486466143189543338036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 124805308022816) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627475) (lf 3441021) (lf 7305757412386998288406) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 1144039658134208517) (lf 7674737355146901635140) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 8486421110491804434490) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007251) (lf 5682236762817187397644) (lf 2007251) (lf 2007251))) (node (node (lf 55528894275619) (lf 116557158711342) (lf 84669375414298) (lf 55528894275619)) (node (lf 516151) (lf 9298077842039919706156) (lf 516151) (lf 516151)) (node (lf 52233044189211) (lf 9298185946023162839116) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566557) (lf 7010429358823966933006) (lf 8389566557) (lf 8389566557)))))) (node (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 666610817155891214) (lf 155655)) (node (lf 88255274414891845003001860) (lf 125353251864622) (lf 7010501426313609642016) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 1080958476085739564) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357895706) (lf 9298239989218691383372) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 5033271307) (lf 3457325) (lf 7231970431693979353102) (lf 5033271307)) (node (lf 26941055082509) (lf 981886979388424197) (lf 792723701350400036) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 131948912164910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062975421309026468) (lf 9372081021903331885156) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12013707411) (lf 3424599) (lf 7674692292762348781588) (lf 12013707411)) (node (lf 12282388627) (lf 139646903238734) (lf 8191201146618365050936) (lf 12282388627)) (node (lf 114912724082829) (lf 8486484157588052852788) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1022424878559035428) (lf 8389501005) (lf 8389501005))) (node (node (lf 981886983751221386) (lf 3383707) (lf 846759200297549846) (lf 981886983751221386)) (node (lf 3825655861) (lf 1080990363466727526) (lf 936856480807256132) (lf 3825655861)) (node (lf 134704738771141) (lf 963872580610670650) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023603) (lf 7305550241306580729868) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 6936669404126758780942) (lf 1597579)) (node (lf 56628540153895) (lf 918833285130780677) (lf 6936804522011184791584) (lf 56628540153895)) (node (lf 139650796044470) (lf 8855419034664868462636) (lf 139650796044470) (lf 139650796044470)) (node (lf 1826911) (lf 1080989262411497550) (lf 1826911) (lf 1826911))) (node (node (lf 9887797121270329483268) (lf 3408183) (lf 8191237152325639897102) (lf 9887797121270329483268)) (node (lf 103915728511117) (lf 1144016568994218042) (lf 6789194543922755797030) (lf 103915728511117)) (node (lf 1035945575462789254) (lf 1144039658134208558) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1108016365720846534) (lf 1022399588314824718) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295441557) (lf 3277149) (lf 8191291198819703324692) (lf 14295441557)) (node (lf 93091568025196665124454420) (lf 1135023663390621780) (lf 999900278654992440) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465414) (lf 8855274924974350483510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 882802292242808880) (lf 8523751535) (lf 8523751535))) (node (node (lf 103364831641740) (lf 138547525812229) (lf 936831192039817238) (lf 103364831641740)) (node (lf 94902964506261946789871642) (lf 1144052852743716988) (lf 118754235875416) (lf 94902964506261946789871642)) (node (lf 65427317907527) (lf 9371909862027747311674) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007269) (lf 6051252709085342334988) (lf 2007269) (lf 2007269)))) (node (node (node (lf 319495) (lf 3211529) (lf 7969714093854136991758) (lf 319495)) (node (lf 3288670247) (lf 1080962874132037637) (lf 855771896305139744) (lf 3288670247)) (node (lf 3825606689) (lf 981883680853491758) (lf 3825606689) (lf 3825606689)) (node (lf 14967054545) (lf 9371927890719907987540) (lf 14967054545) (lf 14967054545))) (node (node (lf 79174434898054) (lf 3440961) (lf 7010438369321756573716) (lf 79174434898054)) (node (lf 91276186993368266130636814) (lf 1035940071326973957) (lf 855775194840023078) (lf 91276186993368266130636814)) (node (lf 14027399365) (lf 8412553066105004310580) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 124804502716436) (lf 892971) (lf 892971))) (node (node (lf 1253401) (lf 3178857) (lf 6936696430122569564182) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1135024762902249558) (lf 891816087292264508) (lf 9002857885867424645268)) (node (lf 1080978823225868432) (lf 8043735279319965663286) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584161873) (lf 124807186972732) (lf 7584161873) (lf 7584161873))) (node (node (lf 6375858203) (lf 954857687928700972) (lf 8191075029336124031002) (lf 6375858203)) (node (lf 1548349) (lf 7896017206044386557996) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 954875276826361932) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 738667311682322444) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1646727) (lf 3408159) (lf 6936768483318561112078) (lf 1646727)) (node (lf 3959791659) (lf 1080963973643681797) (lf 936836690403262496) (lf 3959791659)) (node (lf 55531042021443) (lf 981886979388424238) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 9298239994716249522262) (lf 1892579) (lf 1892579))) (node (node (lf 10805715087) (lf 3440975) (lf 6493992585651732906004) (lf 10805715087)) (node (lf 131953275011240) (lf 117653516173317) (lf 882802290162434096) (lf 131953275011240)) (node (lf 1679437) (lf 1035926877187457076) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 1022407286104293408) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 3424627) (lf 7674638250666331865110) (lf 12416393365)) (node (lf 105015777091751) (lf 1144034160575987717) (lf 891817185998585918) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 9298185933928534933558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958515) (lf 124807723941956) (lf 958515) (lf 958515))) (node (node (lf 2885984291) (lf 1144008871808172037) (lf 7674701303260138422298) (lf 2885984291)) (node (lf 16980091067) (lf 8043618180232095678508) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 8412679180088710447180) (lf 14564384981) (lf 14564384981)) (node (lf 16510550200) (lf 882782499758440460) (lf 16510550200) (lf 16510550200))))) (node (node (node (node (lf 548899) (lf 139105000128700) (lf 6493929531958414721038) (lf 548899)) (node (lf 125905692565667) (lf 131950321729582) (lf 738678306798600224) (lf 125905692565667)) (node (lf 69823216705583) (lf 8043735273822407524396) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967331868874) (lf 1035944469373550670) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 13624254603) (lf 3408175) (lf 846754801445732366) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1026922978682372154) (lf 7010609514903689986084) (lf 90673421238059478307651620)) (node (lf 56630687899719) (lf 1080980466318344238) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391796839) (lf 9372081028500401651824) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14161207443) (lf 3178841) (lf 7231979442191768993812) (lf 14161207443)) (node (lf 1482805) (lf 963886877550231636) (lf 8191210153817619808312) (lf 1482805)) (node (lf 1062963875027697860) (lf 8855464075059188760628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980517101) (lf 124805576458276) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094669) (lf 3506559) (lf 7969849206241004863510) (lf 10403094669)) (node (lf 11511025036863824265240) (lf 1135033558995271782) (lf 972885278631592004) (lf 11511025036863824265240)) (node (lf 972894631594852500) (lf 1135009369000886330) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859795) (lf 6936642381429482881036) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 1040497) (lf 7674539167076483022862) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 954862082686615557) (lf 8191183119025716002848) (lf 88859811084653856798556166)) (node (lf 4228325425) (lf 8855464070661142249516) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 1135033558256894030) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552835723) (lf 3522871) (lf 8191246159524894654478) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 954875276826345477) (lf 792724800862027814) (lf 6936768500368374268044)) (node (lf 5436416071) (lf 1144046255204073518) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 1022420479036063758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3375461) (lf 81370840530964) (lf 1237015)) (node (lf 101716973740181) (lf 1144030862645379156) (lf 7674701321951836094524) (lf 101716973740181)) (node (lf 1712209) (lf 7822338321638029361206) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 124806381666352) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375612443) (lf 94566925844524) (lf 8191327228716233981974) (lf 6375612443)) (node (lf 94905178115550791936065562) (lf 954857684640055340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215052822) (lf 9298140900131284402234) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549845) (lf 7010483400919983849484) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1368199) (lf 3326217) (lf 6493992582353198022670) (lf 1368199)) (node (lf 7046766629) (lf 1135006071070359604) (lf 7674728328156437577760) (lf 7046766629)) (node (lf 11806195463340117327904) (lf 1135006070465789998) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 14899937488) (lf 8855473099850629562452) (lf 14899937488) (lf 14899937488))) (node (node (lf 1187857) (lf 3490115) (lf 5903651739295679725588) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 1080976068271767559) (lf 7010591507102250238000) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 855766399216762902) (lf 909355) (lf 909355))) (node (node (lf 5972893719) (lf 3342697) (lf 7674566193072293806102) (lf 5972893719)) (node (lf 65425170178103) (lf 1026940568519524357) (lf 972880879779774524) (lf 65425170178103)) (node (lf 6107619411) (lf 9371900852629469298742) (lf 6107619411) (lf 6107619411)) (node (lf 111225344864161882050265136) (lf 1022424880303865918) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6375858191) (lf 1026915279751708677) (lf 6936768489915630878746) (lf 6375858191)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571222) (lf 1035940071326990412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7674638245168773726220) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646725) (lf 3424547) (lf 7674638246268285353998) (lf 1646725)) (node (lf 3959775267) (lf 1135007169977434117) (lf 87967910297632) (lf 3959775267)) (node (lf 97926681115941660810297348) (lf 1135009369000722478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971973) (lf 9298185953719744233562) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11879456909) (lf 3211601) (lf 738671708923527188) (lf 11879456909)) (node (lf 1080961228892078224) (lf 119855827861582) (lf 891809490222497840) (lf 1080961228892078224)) (node (lf 51132458688525) (lf 7896161325630509187124) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056395) (lf 1022420480244023328) (lf 2056395) (lf 2056395))) (node (node (lf 14564139161) (lf 3252619) (lf 6936804516513626652694) (lf 14564139161)) (node (lf 135802102669479) (lf 1035953267681312868) (lf 936853182272372798) (lf 135802102669479)) (node (lf 51133264076869) (lf 9372026953419035902006) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091))) (node (node (lf 11208532131) (lf 98964972404782) (lf 8191237158922709663770) (lf 11208532131)) (node (lf 1135011022429913260) (lf 9297996777246626889772) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564368585) (lf 9371909871923351961676) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 999876089399181324) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1335429) (lf 8523800639) (lf 7231799294908138962958) (lf 1335429)) (node (lf 125906229469349) (lf 138547525812270) (lf 747685506053357600) (lf 125906229469349)) (node (lf 8523341879) (lf 9298113870836938735660) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 981902372551442510) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476885643) (lf 3522863) (lf 7305766415188206534670) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1080966174076698682) (lf 846766896073637924) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 1080981565829988398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022420478901846028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3342681) (lf 855765299235373076) (lf 1220629)) (node (lf 33538930286613) (lf 1035944469373550597) (lf 882806689014251576) (lf 33538930286613)) (node (lf 1062962225558880396) (lf 9298194940028278063156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 1022425978204897318) (lf 15906676941) (lf 15906676941))) (node (node (lf 12684894357) (lf 94567060045829) (lf 7305793441184017317910) (lf 12684894357)) (node (lf 12416639145) (lf 1135039055815114757) (lf 936857581124190278) (lf 12416639145)) (node (lf 1098997070629994644) (lf 8486457139288823463994) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007157) (lf 666609717644263436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 3227907) (lf 6051252710184853962766) (lf 303109)) (node (lf 127005875298467) (lf 981883680853491717) (lf 7674692299359418548256) (lf 127005875298467)) (node (lf 516145) (lf 9371981911925203976236) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 8043744303011894837332) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 8191327224318187470862) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 963882479503720524) (lf 828753597881057318) (lf 8707709974640019669132)) (node (lf 5973286981) (lf 8412535051706494795828) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 124804099964942) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84023517546404981246148614) (lf 3506533) (lf 7231817313704694988822) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1026938371710943318) (lf 7305793462074738245692) (lf 101716973625493)) (node (lf 12396576851988690042896) (lf 9298077847537477845046) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 1022424879901212728) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228128783) (lf 837764092583575557) (lf 6493974574551758274586) (lf 4228128783)) (node (lf 103916399648923) (lf 1080958476085477420) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748119) (lf 9298185936127558189114) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 720652912367501324) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 598021) (lf 3326221) (lf 6494001589552452780046) (lf 598021)) (node (lf 11342766245) (lf 1144013270325116980) (lf 882793494874718240) (lf 11342766245)) (node (lf 13624713411) (lf 981884780365135918) (lf 13624713411) (lf 13624713411)) (node (lf 122060287901856) (lf 9372026969911710318676) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 5435957263) (lf 3227975) (lf 6936696429023057936404) (lf 5435957263)) (node (lf 3288719377) (lf 1135019265344110668) (lf 828759095439196208) (lf 3288719377)) (node (lf 6107521091) (lf 8043699249423435006004) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 137998776369174) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825475609) (lf 3457387) (lf 720658410730946582) (lf 3825475609)) (node (lf 65425170161703) (lf 1035947769988956250) (lf 103361073086524) (lf 65425170161703)) (node (lf 14698586323) (lf 9298122883533751631926) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 138001460723774) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10551960982613441822734) (lf 1035922481221517356) (lf 792718203792261146) (lf 10551960982613441822734)) (node (lf 8389107765) (lf 7896026213243641315372) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 7896161338824648720460) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 828739304229896204) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1384601) (lf 3260709) (lf 792711606722494478) (lf 1384601)) (node (lf 11611234443) (lf 1144014369836744758) (lf 7010510435711887654948) (lf 11611234443)) (node (lf 125908377182403) (lf 963882476215304238) (lf 125908377182403) (lf 125908377182403)) (node (lf 64328208785445) (lf 9371981937213971415130) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14027202705) (lf 3342673) (lf 792714904452071444) (lf 14027202705)) (node (lf 3959873587) (lf 126450682937349) (lf 972874282710007856) (lf 3959873587)) (node (lf 51132727140365) (lf 9298113875234985246772) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 1022425977802244128) (lf 1941613) (lf 1941613))) (node (node (lf 6107389979) (lf 3375485) (lf 8191183113528157863958) (lf 6107389979)) (node (lf 135802505322647) (lf 1135032458745249797) (lf 8191327250706466537534) (lf 135802505322647)) (node (lf 102762974726248130400632900) (lf 7896125300132025040954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 124809066119256) (lf 2023669) (lf 2023669))) (node (node (lf 8338730055520019054755) (lf 112159246352430) (lf 972862188082102298) (lf 8338730055520019054755)) (node (lf 516155) (lf 7896125292435443646508) (lf 516155) (lf 516155)) (node (lf 1777817) (lf 9298140910026889052236) (lf 1777817) (lf 1777817)) (node (lf 2056411) (lf 6051198666989325418510) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 8191029986742780477454) (lf 1335431)) (node (lf 8412526037914533249156) (lf 819754097153851444) (lf 7674638256163890004000) (lf 8412526037914533249156)) (node (lf 139650796044470) (lf 8855401020266358947884) (lf 139650796044470) (lf 139650796044470)) (node (lf 68725718556749) (lf 1026940568519524430) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887652990688889487364) (lf 3424565) (lf 8191210130727875624974) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 1135009369739460666) (lf 936838888621211684) (lf 103915460059277)) (node (lf 127008023044291) (lf 1080983764853276718) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 1022425976460066828) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10182981044251920580612) (lf 3473755) (lf 882786897804951572) (lf 10182981044251920580612)) (node (lf 93089501971846011145191444) (lf 1080980467862077524) (lf 936849883737489464) (lf 93089501971846011145191444)) (node (lf 61029271347279) (lf 9372080995515052818484) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906480301) (lf 1022418282294476848) (lf 15906480301) (lf 15906480301))) (node (node (lf 87971266199692) (lf 117656804573189) (lf 7969885235038023893014) (lf 87971266199692)) (node (lf 833265998702641304) (lf 1144046255673950320) (lf 999913472794525776) (lf 833265998702641304)) (node (lf 52232775721031) (lf 8043744288718243676218) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 7674521151578461880332) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1351813) (lf 3514795) (lf 7010483402019495477262) (lf 1351813)) (node (lf 1035927981128999046) (lf 1026919680013271092) (lf 7231979448788838760480) (lf 1035927981128999046)) (node (lf 499769) (lf 837768490630152238) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 8412697198885266473044) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863536651) (lf 3522875) (lf 5682272796012252938260) (lf 43433863536651)) (node (lf 34637904994319) (lf 1026932871938015237) (lf 7231979452087373643814) (lf 34637904994319)) (node (lf 7047159881) (lf 7527109350565335220276) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1022420479438716948) (lf 909421) (lf 909421))) (node (node (lf 963853893275631750) (lf 3424615) (lf 8191048005539336503318) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1080981567239487574) (lf 882808888037507132) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 1026920777310126134) (lf 16174948557) (lf 16174948557)) (node (lf 139654084813030) (lf 1022425979681292348) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 4228079639) (lf 918828890909671468) (lf 7305631313796454940698) (lf 4228079639)) (node (lf 9224227824150620029082) (lf 6862999537914772619308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415303) (lf 9371981919621785370682) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 6936714439023520940044) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1106053) (lf 3277077) (lf 7674593210272011567118) (lf 1106053)) (node (lf 12416524453) (lf 918834388467810358) (lf 8191246169420499304480) (lf 12416524453)) (node (lf 14161633475) (lf 1144014369366392878) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 8855419057754612645974) (lf 843875) (lf 843875))) (node (node (lf 3288604689) (lf 3457357) (lf 7969714097152671875092) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1144026464598868044) (lf 7674701315354766327856) (lf 91882494582086001678942224)) (node (lf 13758980235) (lf 9298077846437966217268) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1130507970409906202) (lf 1941707) (lf 1941707))) (node (node (lf 10805780631) (lf 3457393) (lf 747680007689912342) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 1080983766396960858) (lf 7969876249829001691198) (lf 93696104730988573316399126)) (node (lf 14430134467) (lf 9298140897932261146678) (lf 14430134467) (lf 14430134467)) (node (lf 132506990543024) (lf 1022431477776384068) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1319065) (lf 1080958477629521964) (lf 7674692296060883664922) (lf 1319065)) (node (lf 12685107381) (lf 9297978762848117375020) (lf 12685107381) (lf 12685107381)) (node (lf 12691760790363645214744) (lf 8855392030659290234956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16510779608) (lf 855760901188861964) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 1138699) (lf 3309863) (lf 828740402936217614) (lf 1138699)) (node (lf 1417261) (lf 102263641718842) (lf 7231916400593078714404) (lf 1417261)) (node (lf 125908377247941) (lf 1144026463994478638) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678058756990325784612) (lf 9298194966416557129828) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812111379) (lf 3490133) (lf 828743701471100948) (lf 1812111379)) (node (lf 12148170915) (lf 138546787237893) (lf 999895881279586352) (lf 12148170915)) (node (lf 100344827885064449117683724) (lf 8855401024664405458996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194605) (lf 1022408385884373028) (lf 7584194605) (lf 7584194605))) (node (node (lf 14698111123) (lf 3473789) (lf 7674692293861860409366) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 1144039658604183652) (lf 891820484533469252) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 8855355991966666555450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007219) (lf 5903597691702104670220) (lf 2007219) (lf 2007219))) (node (node (lf 55528357437477) (lf 117656804573230) (lf 6125057710773940551712) (lf 55528357437477)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 9371972922318135263308) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566525) (lf 7231790287708884205582) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 155659) (lf 139104664527037) (lf 5682272792713718054926) (lf 155659)) (node (lf 88255274414894044227608580) (lf 125353386082350) (lf 7231862355198526914592) (lf 88255274414894044227608580)) (node (lf 4228341815) (lf 1135001672419491884) (lf 4228341815) (lf 4228341815)) (node (lf 104576584816600607743361050) (lf 9372026965513663807564) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9597722763) (lf 3506477) (lf 7305757407988951777294) (lf 9597722763)) (node (lf 33538393350157) (lf 981886982274367546) (lf 7010591500505180471332) (lf 33538393350157)) (node (lf 8412670172896167501956) (lf 138546787237934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 9298240003512342544486) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161191059) (lf 3473751) (lf 7969840197942238478356) (lf 14161191059)) (node (lf 12550824099) (lf 139647037456462) (lf 846777891995222072) (lf 12550824099)) (node (lf 130306155323589) (lf 8855419039062914973748) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 1022425978070679588) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805797013) (lf 3408255) (lf 7231979443291280621590) (lf 10805797013)) (node (lf 3825655849) (lf 1135033558256893957) (lf 8191291225207982391364) (lf 3825655849)) (node (lf 119311307415701) (lf 981886979388588090) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 7674485122781442850828) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 7010456380421731205134) (lf 1335443)) (node (lf 56628003266595) (lf 918833288956182580) (lf 7010591498306157215776) (lf 56628003266595)) (node (lf 4228358201) (lf 9298140892434703007788) (lf 4228358201) (lf 4228358201)) (node (lf 52232909938767) (lf 1135032458745249870) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9731940491) (lf 3424567) (lf 7674737325460087685134) (lf 9731940491)) (node (lf 130304812916909) (lf 112155421147141) (lf 6936768496512700645414) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 1080990361923141678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108016365720846502) (lf 1022401787338113038) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117110136316053) (lf 3342685) (lf 972858889547218964) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 1144030862041055237) (lf 101162049830968) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 9297996782744185028662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1022425978875985968) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214813719) (lf 138547391594503) (lf 8191291199919214952470) (lf 2214813719)) (node (lf 94905178124558541550665770) (lf 1144052852273938439) (lf 122052770775132) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 8412697184591615311930) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 6125039685380314759180) (lf 2007253) (lf 2007253)))) (node (node (node (lf 581639) (lf 3227913) (lf 720654011879129102) (lf 581639)) (node (lf 3825541159) (lf 1080962875541815348) (lf 8191210140623480274976) (lf 3825541159)) (node (lf 466993) (lf 1026919677798285358) (lf 466993) (lf 466993)) (node (lf 14967054497) (lf 8855464092651374805076) (lf 14967054497) (lf 14967054497))) (node (node (lf 79174434898054) (lf 3522881) (lf 7969669061156398088212) (lf 79174434898054)) (node (lf 91277957943850287122169894) (lf 1035940073407561804) (lf 8191246172719034187814) (lf 91277957943850287122169894)) (node (lf 14564270277) (lf 8486340042399976734772) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 81372115697684) (lf 909411) (lf 909411))) (node (node (lf 1677910037) (lf 3211625) (lf 7010483406417541988374) (lf 1677910037)) (node (lf 1499191) (lf 1144031961552699397) (lf 7969930291925018607676) (lf 1499191)) (node (lf 1728595) (lf 8412670160794827784246) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 1022439173821022268) (lf 7584161841) (lf 7584161841))) (node (node (lf 4228046863) (lf 963864887317676076) (lf 720660609754202138) (lf 4228046863)) (node (lf 4094124085) (lf 8043591158634331406380) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 963882476215320652) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023655) (lf 7010510422517748121612) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1187973) (lf 3490079) (lf 7010555459613533536270) (lf 1187973)) (node (lf 3020251147) (lf 1080963975053443126) (lf 972865486616985632) (lf 3020251147)) (node (lf 55531042054213) (lf 1026922976333217838) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 9372026971011221946454) (lf 1859779) (lf 1859779))) (node (node (lf 11879456911) (lf 3457359) (lf 6936714443421567451156) (lf 11879456911)) (node (lf 1080961228892078224) (lf 117656804573262) (lf 8191237171017337569328) (lf 1080961228892078224)) (node (lf 44535388921925) (lf 1080962874132250676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958059) (lf 1022408385615937568) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 3473779) (lf 792716003963699222) (lf 14563877013)) (node (lf 105015777091735) (lf 1144034161046044762) (lf 8191246185913173721150) (lf 105015777091735)) (node (lf 1744981) (lf 9371972910223507357750) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 1022431477910601798) (lf 974947) (lf 974947))) (node (node (lf 2886000675) (lf 1144008872278605868) (lf 7969849208440028119066) (lf 2886000675)) (node (lf 12685058221) (lf 8412553061706957799468) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 8486466156383682871372) (lf 14564384969) (lf 14564384969)) (node (lf 16376332472) (lf 8191291194421656813580) (lf 16376332472) (lf 16376332472))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000063164) (lf 6789077437138304417806) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 131950455947310) (lf 6789149504627947126816) (lf 125906229436579)) (node (lf 8523341883) (lf 8412670155297269645356) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 1080980466318344270) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 10403045515) (lf 3440943) (lf 8191201123528620867598) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 1035930177802911802) (lf 7231970443788607258660) (lf 90673421184014633310388236)) (node (lf 47834057990211) (lf 1135023662652096558) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616103) (lf 1022399588180606988) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013756563) (lf 3211609) (lf 7305766418486741418004) (lf 12013756563)) (node (lf 31339638579221) (lf 981901273039798277) (lf 855785091249979448) (lf 31339638579221)) (node (lf 936861435992506508) (lf 9298185932829023305780) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177933) (lf 1022420480646676518) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684845205) (lf 3539327) (lf 855766398747000854) (lf 12684845205)) (node (lf 101717107974313) (lf 1144040757645852677) (lf 999906875724759108) (lf 101717107974313)) (node (lf 1098997070630109332) (lf 1144016568389845050) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1089541) (lf 1024113) (lf 7969687072256372719630) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 963869282075574277) (lf 7010609512704666730528) (lf 88859811120682653817520134)) (node (lf 4228325409) (lf 9298185928430976794668) (lf 4228325409) (lf 4228325409)) (node (lf 6376087631) (lf 1135039055815114830) (lf 6376087631) (lf 6376087631))) (node (node (lf 11611021453) (lf 3178809) (lf 936826793993306126) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 954875280114745420) (lf 6936804525309719674918) (lf 8707709976289488486564)) (node (lf 5973286983) (lf 1144052852273938478) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 855762001170251790) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5838675991) (lf 3391845) (lf 5903651740395191353366) (lf 5838675991)) (node (lf 103915996995733) (lf 981902372551442437) (lf 7969849227131725791292) (lf 103915996995733)) (node (lf 62127843434573) (lf 8043699250522946633782) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 999895880944042032) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214780943) (lf 94567060062252) (lf 999881586957320214) (lf 2214780943)) (node (lf 94905178124557991190806554) (lf 963864884029014060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 9371927876426256826426) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 7231844329804901122060) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1630343) (lf 3195149) (lf 7231862345302922264590) (lf 1630343)) (node (lf 3825606697) (lf 1135006070465789959) (lf 7969876233336327274528) (lf 3825606697)) (node (lf 4765294659) (lf 1144013269854748718) (lf 4765294659) (lf 4765294659)) (node (lf 122060287901856) (lf 9298194957620464107604) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 1140973581) (lf 3260741) (lf 693635712649740308) (lf 1140973581)) (node (lf 1450033) (lf 1080976069815566412) (lf 7674674293757002055728) (lf 1450033)) (node (lf 5302231115) (lf 918833285265195060) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1022424877619511318) (lf 811083) (lf 811083))) (node (node (lf 2214797333) (lf 3359083) (lf 7969714098252183502870) (lf 2214797333)) (node (lf 31339772698647) (lf 1026940570734198874) (lf 8191327249606954909756) (lf 31339772698647)) (node (lf 6107586627) (lf 8043744286519220420662) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 936853182742134846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613844508694) (lf 1026915281966759980) (lf 7010555466210603302938) (lf 10551960982613844508694)) (node (lf 68723570860085) (lf 9371756731943835041836) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076770979996205891734) (lf 1080976068271784012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 792710506405560332) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1253521) (lf 3457315) (lf 7969786151448175050766) (lf 1253521)) (node (lf 3959775243) (lf 1135007170581987382) (lf 999887085186564128) (lf 3959775243)) (node (lf 125907571876035) (lf 1144016568389681198) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430971941) (lf 9371972930014716657754) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14026940557) (lf 3244369) (lf 738671709728833556) (lf 14026940557)) (node (lf 1466419) (lf 125351037091845) (lf 936845485690978352) (lf 1466419)) (node (lf 51132727140421) (lf 8043735278220454035508) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 1130506871300915232) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 3449251) (lf 7010591492808599076886) (lf 1269787)) (node (lf 135802102669463) (lf 1080989262411497477) (lf 8191291221909447508030) (lf 135802102669463)) (node (lf 51133264076821) (lf 9372080996614564446262) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 1022439175163199568) (lf 811059) (lf 811059))) (node (node (lf 11476967587) (lf 102263507337262) (lf 8191246166121964421146) (lf 11476967587)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 1777877) (lf 8412697194487219961932) (lf 1777877) (lf 1777877)) (node (lf 1007675) (lf 5534689832924518449166) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1597573) (lf 8523604031) (lf 7305586271203111387150) (lf 1597573)) (node (lf 125906229502117) (lf 139646432821253) (lf 6789194540624220913696) (lf 125906229502117)) (node (lf 8523341871) (lf 9371900847131911159852) (lf 8523341871) (lf 8523341871)) (node (lf 51133398294605) (lf 1080981565829988430) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624369291) (lf 3309873) (lf 7674701296663068655630) (lf 13624369291)) (node (lf 97318390292645) (lf 1080966174210916410) (lf 7674701308757696561188) (lf 97318390292645)) (node (lf 98531217821735768226848774) (lf 1135024762163740718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 1130507969470382092) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 46732801122323) (lf 3359067) (lf 8191210134026410508308) (lf 46732801122323)) (node (lf 31339638464533) (lf 1035944471454072916) (lf 891813887463702584) (lf 31339638464533)) (node (lf 1062963875027648652) (lf 9371981916323250487348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676909) (lf 891803993939427366) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894349) (lf 98965106622469) (lf 7674728322658879438870) (lf 12684894349)) (node (lf 12416639129) (lf 1135039056419192944) (lf 972886377337913414) (lf 12416639129)) (node (lf 1761367) (lf 8855392020763685584954) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 7010438364923710062604) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 565253) (lf 3260675) (lf 6493974567954688507918) (lf 565253)) (node (lf 819747502366670982) (lf 981883683739484212) (lf 846764697050382368) (lf 819747502366670982)) (node (lf 516129) (lf 9298239971626505338924) (lf 516129) (lf 516129)) (node (lf 8523604055) (lf 8855401042256591503444) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171471) (lf 3440955) (lf 999877188910809102) (lf 1171471)) (node (lf 8707709976289488437388) (lf 981896874993221637) (lf 7010609516003201613862) (lf 8707709976289488437388)) (node (lf 7047028805) (lf 8855256909476329340980) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 1022439170734014478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782161559) (lf 3539301) (lf 7305604289999667413014) (lf 118209782161559)) (node (lf 134702591025317) (lf 1026938371845161046) (lf 7674728343549600366652) (lf 134702591025317)) (node (lf 12396716465226540187664) (lf 9371864823832450269238) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 1130507972691607612) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375612431) (lf 837764097616855084) (lf 6789122479731647971354) (lf 6375612431)) (node (lf 105015911276699) (lf 1135001672419229740) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 9371972912422530613306) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8191075021639542636556) (lf 2023543) (lf 2023543)))) (node (node (node (lf 598041) (lf 3211535) (lf 6789149494732342476814) (lf 598041)) (node (lf 11879653543) (lf 1144013269854748679) (lf 7674737335355692335136) (lf 11879653543)) (node (lf 14161584323) (lf 1026920777309929518) (lf 14161584323) (lf 14161584323)) (node (lf 14497218720) (lf 9372081013107238862932) (lf 14497218720) (lf 14497218720))) (node (node (lf 2214731789) (lf 3342663) (lf 7010483405318030360596) (lf 2214731789)) (node (lf 7583703087) (lf 1144026463994478597) (lf 7010609521500759752752) (lf 7583703087)) (node (lf 6107521035) (lf 8412634130898297126964) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 1022439171270885398) (lf 1958125) (lf 1958125))) (node (node (lf 5972959257) (lf 3506539) (lf 738672808435154966) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 1035947770123173978) (lf 999902478349353020) (lf 93696104730989123407855654)) (node (lf 14295916739) (lf 8412697182392592056374) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 1022439173955239998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1318945) (lf 1080958476085460997) (lf 828747000005984282) (lf 1318945)) (node (lf 8389107757) (lf 8043600165833586163756) (lf 8389107757) (lf 8389107757)) (node (lf 48934106603545) (lf 8043735291414593568844) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 7010609501709550452748) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1646745) (lf 3162407) (lf 6936804512115580141582) (lf 1646745)) (node (lf 12550758563) (lf 1144014369970962486) (lf 747687705076613156) (lf 12550758563)) (node (lf 117111747322053) (lf 981896874993221678) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 9298239996915272777818) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7674638256168252850316) (lf 3375445) (lf 7010591491709087449108) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 131948912164869) (lf 8191327243009885143088) (lf 3959840803)) (node (lf 51132458639373) (lf 9371900851529957670964) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 1022431475360464928) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707987) (lf 3391869) (lf 828744801788035094) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 1135032459349426276) (lf 999903577189875774) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 8043699252721969889338) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056437) (lf 124809468690524) (lf 2056437) (lf 2056437))) (node (node (lf 1351717) (lf 8926117934) (lf 8191327230915257237530) (lf 1351717)) (node (lf 8523341883) (lf 8043699245025388494892) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 9371927886321861476428) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 6493920524759159963662) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 675618016410648590) (lf 1597575)) (node (lf 8412526040113556504708) (lf 837768490630152197) (lf 792721501521838112) (lf 8412526040113556504708)) (node (lf 139650796044470) (lf 9298122878036193493036) (lf 139650796044470) (lf 139650796044470)) (node (lf 1567303803656110156) (lf 1080983764853276750) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 9887797105876965343236) (lf 3473717) (lf 7305793436785970806798) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 1144016568389681157) (lf 972867686445547556) (lf 103915728511141)) (node (lf 963880284776317062) (lf 1135026961187029038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147925139) (lf 3490139) (lf 8191246162823429537812) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 1135023662652096517) (lf 8191291218610912624696) (lf 93091568025198314593337380)) (node (lf 52232238784527) (lf 8043618185729653817398) (lf 52232238784527) (lf 52232238784527)) (node (lf 9298240007367613317292) (lf 1022420481317765168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103364831690900) (lf 119855827861509) (lf 891795195766030358) (lf 103364831690900)) (node (lf 1531963) (lf 1144046255204073479) (lf 114356189364304) (lf 1531963)) (node (lf 65427317923927) (lf 8486466146488078221370) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564533) (lf 675616916093714444) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1613957) (lf 3547567) (lf 7231844330904412749838) (lf 1613957)) (node (lf 1035927981061849222) (lf 1035926877187244037) (lf 7305766425083811184672) (lf 1035927981061849222)) (node (lf 4094042145) (lf 918833285130780718) (lf 4094042145) (lf 4094042145)) (node (lf 17114587351) (lf 8486484175180238897236) (lf 17114587351) (lf 17114587351))) (node (node (lf 5301985295) (lf 3350935) (lf 5903633724897170210836) (lf 5301985295)) (node (lf 25841409253391) (lf 1026932874152804428) (lf 7305766428382346068006) (lf 25841409253391)) (node (lf 13490512069) (lf 837768491972378676) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 1022424877485293588) (lf 893027) (lf 893027))) (node (node (lf 7896026202252887867526) (lf 3457383) (lf 6125039690877872898070) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 1080981567373705302) (lf 7969885255928744820796) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 1080963973643878454) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1130512370738184252) (lf 1974385) (lf 1974385))) (node (node (lf 6375563287) (lf 94563234840581) (lf 7674566195271317061658) (lf 6375563287)) (node (lf 9224227824150619963546) (lf 7527082324569524437036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 9298239979323086733370) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1187975) (lf 3326229) (lf 747675609643401230) (lf 1187975)) (node (lf 12416589993) (lf 954863185486839862) (lf 891800694129475616) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 918836583665713198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 9298140915524447191126) (lf 811075) (lf 811075))) (node (node (lf 5436088337) (lf 3490125) (lf 720657310414012436) (lf 5436088337)) (node (lf 132503030833321) (lf 116553870327813) (lf 855780692398161968) (lf 132503030833321)) (node (lf 14698504387) (lf 9371864822732938641460) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1022424877887946778) (lf 1941675) (lf 1941675))) (node (node (lf 12416393367) (lf 3482023) (lf 8191102048734865047574) (lf 12416393367)) (node (lf 105015777091763) (lf 1135026961187028997) (lf 882809986743828542) (lf 105015777091763)) (node (lf 14430134419) (lf 9371927874227233570870) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 1022435875822960708) (lf 974965) (lf 974965))) (node (node (lf 1319057) (lf 1135001672419213317) (lf 846761398515499034) (lf 1319057)) (node (lf 139100906021045) (lf 9371765739143089799212) (lf 139100906021045) (lf 139100906021045)) (node (lf 1549287205854838808) (lf 9298113888429124780108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16510779576) (lf 8191210129628363997196) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 1006739467) (lf 3375405) (lf 8191183109130111352846) (lf 1006739467)) (node (lf 24741897609229) (lf 954865384510095418) (lf 7305703376888051138596) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 116553870327854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5570207763) (lf 3539285) (lf 7010609506107596963860) (lf 5570207763)) (node (lf 12148170899) (lf 138547391594574) (lf 7010609525898806263864) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 9298122882434240004148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 1022413883442593828) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550627467) (lf 3506557) (lf 7969840199041750106134) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 1144039658738401380) (lf 8191246189211708604484) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 9298077849736501100602) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 6051171644292049518604) (lf 2056439) (lf 2056439))) (node (node (lf 55528894308389) (lf 119852807602181) (lf 6493992592248802672672) (lf 55528894308389)) (node (lf 516143) (lf 954857684640317484) (lf 516143) (lf 516143)) (node (lf 52232909905947) (lf 8855473095452583051340) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389501021) (lf 7305577264003856629774) (lf 8389501021) (lf 8389501021)))))))
set_option maxRecDepth 524288 in
private def p37867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c54687591e422ddc5bc94ec9d2f03cc03d4a8d9eaa328c3fb94e91dde0f5c1e58be7151a2a2c74b4eef8fe61fdc4158edd01e23bbc21b8f36a9d33d5465187f30fee3a146da8b7716f20fdc03d82e1185e0f2479bc4211e6d538e3bf87770fbd537e05782b2998b0f541e58cc49eab1dfc3bb87dd02da1f7a651c7770efe328c3ef4b5196a22d3c03d4f5190e22112790c7f31056150c76e4ef1a78a2292424c5e100b6212448848ef908e25b44774e9785c201ea651ce9719461fcc3bf86e30eee1d543a987dd04be03d4264816d10563b72439c96d10e53b765be8b7f00f53a5e3c386e30fee1ddca6f87550d060a7c1f64ca38efe1ddc3ef8edd0322062c3f98e850fee36d46518b7916ee53c47788e971eaa112c79094e329d237ec27a8f50a9e31fcc3fb8420a9df03a403d4edd8fe63a143fb8db519461fd4736817508423b72a76c54300f553ae30b8e48a9d3097c3bf87770a82150c3ee94e782da01ea651c40d194553963168e18a9c71b8ca70c53d0ea5537e3c3877f0f521f7c1988682a9bb09941e883aa90231fc440854db8756534430454d98ab6116c24f459587020de4084815f027916362c6877b0b29535e22d84530b154efe1f093bea9ab062c92254d386120c1ca3754d1917a232449054cf8fe61f3439d8820a9631f0ca5854478fea511aa66c7f1288d532e4b78904a993155430654a18e4e14bc36a94a10a49531e49588e8a98b05b412f80f500f5530e46488bca98322a4a5fc95f127d52f631e860ca8a31b54a2888b8a9771cd405f82d1059152e69f08974a89f1fbc1f8944ea7df1fbc1fa8175296e0ea436993eea96f0fd49db54598cba5162a5ac0e7018952ce374878d0c2552c6099835ca95f124434c54ad87ca1fdc40754ab8e1a202aa54c9851181529e1808422a94b136c2aa8612a8e71fdc9d883c127660c1c1849472a947212402d53b18fee1bc413b8279276152864a8897911c5527e2a685aa9083210443f549d8e1e1d4aa4dc9550da9526639c881ea92f124485654718fee1e44183830928e21852a49c7f72926183aa4ac7f70306184430786f129271e441e1483b907625daa48c7110a7a144aa43d4871209523638e948ca91f09cc1f0948d81660aca48bc985122d522e3d6880ca9130f943fb93d0904b1ce4412543d8212050a2e8c5570ab200b2174d43d11150b96174807105c9172e2e887830b95521e4b78988a90b197434f54838f9e207aa40c2550d0551fe33286690471253e420894f0da951f636a82c712a225e4446547b8daa25d44c2894ea8f314f4271491f84ae0b8a41ec83d123d51de05982b4a8eb25e448c547389c251c626f802ca8df137426c802ca7bf4f7c48c546d812e1174088802ca8d7517c4c454698cce19a4016546792fa23764af88dca8cb152c30b8600912b198c38b920c907f20fc44a54538fd6098ca29546388720d5aa30c69b111e517e4b7893ca8bb09a4163545b84c60b4c16353bda77a1b52a2cc4910d3d515e49f895f120d515607682eaa8a710041688819286e0b1aa28c95f12a9513e17a83a6a89b09a417a83aea897058409d54498a9216a2a23c7ad1011511648b898511b14bf63a5874525f9510e13482d7058d51062a684d30c1150fe48b943d930a25d2a1dc95f112150e63f58269081a0b3440c94379122257c4c5543581960324010806f027950ce080812aa863013411b484992b62122a17c453094150b601e825503da08721a2c36707390cee19d877d068950ae0268257046d50a62ad860e820b041c0828792a84f0bec1dd542582761f5c09e542385f20deaa10c4c10a89507632487588b03040c22d8581283916e62d885b90f25507e088857f283b182c2b2541b8076059403d54198cca1a84379541783da086aa0ac25704aa0aba9d6d3ad24aa12cc932524ba49612b4255924ca497495c259924aa827504c92f84ab24a9504e25884b724954eb625d84b7249948569d684a5097e1304286520d8fee09cc37951fda3fa4854121920ca3fb092412691fca82309141289214a81f0d9420d540d809a096403d50d5831a064486a540b89b61bcaa04c7470e964992a03c2a505d950160c3818b0685500e0c98197068521c64b98870a7ff01349ff540184aa01340f6823aa7ff08ec00a807aa7fb013412b823c91a725c446953fb8ca219340ee81df27f314ec03d53f7916a25e443253f58fd24fcc30283a9122e1d94420897510094fce3f488b31176210441e8975123e180c30287630d8620129f8c40b017e07429f7c7710c0d4fb63f887130f56202a9f5c7eb0f7a105440c53e9a7ce20144ba8841116625841d386d10ee54f9e35f86c50ee60e9c9f2c96512de22da9f1c5ef0ca14f864c288b2a7bf20ec4c353afa75e18529e0c65b0f3e1c0c9e053dd85f60d0a9edc9170a9611a442088f70ae94f663f8871b07d61e8c40553d78cc61a029eac7d70f254f4e3fa84db0c254f4638c880e918f20fc46353cf898e1f729e6c175075d4f2e09981cea793198c23e8688a78f261c9e2c97911694f0e17983a6a783080433f53bf84e60efa9dec97912a14eee3f6854b0c3218029dcc453097e1e943d38482a76f1fb40ba83aa930726144c148118f5a20429dac83d13194ece309879107814ec630993af8ac2158c01653ad88b2129a9d5c7d1104d4ea6037807505d9) (ReplayFast.packedGroup 6 0xfca838b770d3e4c543d48a4d0f4e2c843ca87750cb6269c01c802f007a1b8c7fa81192a3e546402d89e1108a4ffc4b982cf109e0b24447888d12de25e44b288b512a20214234856b014a3f147dd8e930d261dca042c03d007e481c22180848ce7089c051803f2a0e2ddc34f92b3262a2e243d48a4d0f4e2c843ba80390dc60804a8d89e127fe0b3c509872f2a3209ac7e082c9111622344c28979118222d44a88673062e0c642268e9b1f06037c06b84690ce254747f44e9b8f52293433983190f4e2c8408c83170402269c01c802f00b621144b9884f010a11a42b88671014a3f52042c9e1007200fc0428e9b1fb20e9c1d2c3e1153502164f0865b005e00fc0428081014a0e943808a9b0daa0f8479d46738cb600ec7ca80851d8219c43398ec70da93b0632d803b007e3b0488e866f0da93f0650980bd817a2bfa113d2b317121a7c3d48a4d0f4e2c8401f950716ee00ec02e8015007a01ac35881ff21de4a6c2b8929f0fb64a2c123823924ed028e01f950716ee1a7c95993150f5254440518fc12a365454113551b949a0bcc54d8039007a080481ac9e11fd709cc7d2c3e10569028e033801100ba028c7bfc0c71f4a00e401e8f7f01ae40d27d2c039007a3e92051c69f0f5229343d38b21007e541c5bb89a7007200bc10081fb2a26546c18b81171f0611a423285710ce2003c41a896d10a2028c7eacfd50fb63faa7c1c0670072004402e803f2a42035c7c1552180ce004402e803f018e40faa8dc03b007e3e5406b951aaa2700e401f80d1019e3ebc3388fb89f83544401f950716ee1a7c95993150f521e9c59087950eea1b8ca8a9513044f284c9598b890d3e1ea452687a7164200fca838b77134e00bca8f8ff50232045c02d8843108a25c44b98833109e027401c802f007a00fc7e08fbb08ca089c0074ff580ce00ec008805d007a031c7fa551f80ce004402e803d00d609f416882e3018e4132a89ca132a32284c52681fb0402269c0338039005e004402e803f2a26046408b805b108621144b889731066213c007809d08ca3e0e0618f82aa2b5454509551d8a7a2b4aa8dd0d90ce2438aa8cc3ef08022e94a8bc7391041545605f8afeaa2708044f089a7007600e4017803d007e3e5404e884f12e6211402d838b2a260ad41398a9b078e4404338910aaa270f141f08321153622643f78269130a22cc1d353ff807200f43aa86e705613e5601d8039007e3e543388f8ea62b2e243d48a4d0f4e2c8401d805d002e00fc03686af08ce4ffc88e8317262a1f6c9c684af09424e02a88d2b300ba005403582389f4b03440678fa4aa1f14f42348ad2a7ff00f401f86af08ce4a6a959d2b314de1a7c3ba950b0e6e1d4c35287a7164200fca838b7700ce004402e801700da2bfc06393ff093d5436a4c94cf0b6e0d943f253ff942600fc29e85e915a61f942348365299e2e9420080bf21254ace34f877500ba0054035834725662e2411b950aa567019c0358069068e01b434593ff0f52293401f950716ee0e741c292730452284a939c03d007e49cc95a86712565542e39b86a68d3f1b8c34f8ba50f8a526439c87dd0c8a1d4aa84d3e111811a7e34f8afe9687098c163469f8d3e18cc5a1893f8f9217a43ee469f8e621fac01f950716ee196ca8587371712284c3dc84011032262c4c4895f12de24fc482869f0fba17a4a84950e8d3f1f2ca868a6f04521a7aa85c7310fd61d4c296853d15a6133ca85852511ca23a44b7892b120a2634a8787dd0f6e1f2c40c83fd14dd543e2ea85e90bde2d0c59087bb2891542e244950d0fba1a942f4950aaa1b1f1c3e4950b971254262488b42aa0f198ca83493d927a25bc47255078f4a1a02a82c95f1265540e2f78590aa03190c32954ff8fe61fdc20e484792da211c02d48ef8a6e23bc02d4f5180b63d4410154fd926225bc4bd54fb82be01eaa7cc39700f553de2df865490c325c443054f58bea01ea3bbc1690eed258e4bc89630ee553ce4158b4aa9e300dc25ac571096a0474487885b92e6216a2f0cbcf079e2fba25ac4b50bc153a602d809d29cb2a3442254e38bea53b2a2bc3f707e632ba7aac2f305ea32e2453c96f114d3d2e3cf8f3792de25943b9489b92f2226a790c7b90e56173c2e6862509122064a3586989e2352fc45c4ca38f7e16a4a2b869896c3185c7044b4991da2a364b9884e937326e431494e49373397c3198e208eff05ac3bbc0f100f51b8e4dc8f210fea1fcc3bf86e30eee1d543a987dd0fbe3d5412f80f5151a2d8403d8b631752007c335853d0c8a17bc56a848116022d245924b618eee1dfc3ee87f50fe600fc5b08ba50a7a19142f78ad315fe2c845a4c4690c5a185c9c74a8d8eee1dfc3ee87f50fe6328c01f882b16ce14f432285e90bde2b645828b49151a2ca2651c0f50eee1dfc3ef825f1eaa01ec3bf87770fba1fd43f9801f0cd620ac5b4853d0c8a17a42f7848115ba2c1c5a58b2d151b11a430d8627271d26e679087870efe1b8c3bb8ca31eaa2a343aa87530d021f7c341825f01ea00fc03d940d1e6e1b8c3c3877f0d4e013c3f987f713723c4479fc82b172526e61eb83d5079626e410b8a229e6f1b8c3c3877f0d4e013c3fb8b8d153a3c441e483c713c6085c5284f119e963c4434a8f3e951b3c8437194e3151a097c3aa4f218efe1b8c3bb87531ddf13243ee4a8d9eaa)) (q (ReplayFast.packedGroup 6 0x1ea417d872f04520d0c1a083c507b60e0c4f3826305a20b1c22694a9111513ae2758b50943b00ec01e8a2914392d4601d803d14aa28a63d48eb894431f2c0638a5529323f044d387390f96017400b806d0d4e1a94a86849e934f0044033805d018627b45208a210026004402e801700da18f431f8a37030a128c5188a2902ea02fc248902a805f0214415805d00d60054017823704f600fca8380670072004400b86e3134e2cd43e294990e72545ca0e863d0c920b8c28b84e3241a106a59ac069061a01ac1ce805d002a08dc53a8a1916fa2e441c2822924e5269e02e806b002a00bc11b827b00d20c341ce86e3134e2a2c53a841d14322e441fc8f3a95171f1420d951693ab09a49e149a7810a00fca8386e31d82269c275c7c52a2e00ec01c8fc509d5269e7ea8b7c896b450c81c81bb236d09ee3e3950a805f00bc4158084805f1b8c3e5802f096a00fca83827b16f912d6033806b29321ce47e089d505c6507213dc02f0f960c340428067007a01ac371865b0dfe269c25a82e307da3fac13d83d9040249e410083d9086a3a4ca4c8739283912d6371802f134e1f2c25a89d5807600e40098011002e00fca4c87390c7a1924a0e81850a2e068c271889185321bca25ac08507aa1b8c4d387cb14322a841f98e93084212d444849a78f96019c02e8015002e00f4035806d1f82286476082e313ce3fac10082d1134e08e45c892710d2a128493f402f8f96021401f95070dc600bc50289b710562df24dbc3d50fd25264a8b8fc107de2a2c13482f3074e22f446489210c4a01a4033806b00da18f431f8b51166a2bc40ba9440805f1f2c042830d00ce01ac371802f05c63fac7fa83ed1056019c03582e30dfe196c01e827b07b20804901844b24f109ee00a801104f61fa44f389b7135a275439c83cb04d20bcc1f9872f0de60e9c26694509feb3f044158fd49fd71cdc3aa4fd580ce01ac171803b007200f450c89e707aa0b4410091ff24f210dc93d8fc5876606727e0c4192a2d00be042882b0dc602140178ec10f963f04a8b8a1915420f541f98e929f830fbc3718085005e3b043e583d51d262c16a4c803b00722c12749c6ff0cb61e6c3f48a19154209a417983a711662614496889912ea19fc18f8325100a0e0c2b987df0f4e2ca2017c0850dc600bc7494f958a9a18a43014e938f963e54749889187aa1fa441593ff059e545c50c8aa107e622427ddc95f11cd3e563e595171d2620ac25ad3ff07aa1bfc32d87e9007e286455083f3096a13a414c867126553a4e180827307c20eea582c19d0026004431e818489d31bfc32d879b0fd200e401f8aa112aa286413482f3074e13344598985125a25d433b880509d2145456c402f810a1b8c01793ff059e0fbc3e587e907aa3b04275829910563f04448caa11722286413482f3074e542c45c822312be2c144488735058d13ae01d8039034900be2758ec127fe0fbc04286ff0cb61f2c18687e90dc60f54017829910563f0425ac039007e255426686f30e9e2c142888fba805f1f2c034803b007200bc01e803f00d60ad491d933d22161b9c224814f0ea64c1c1a2918501f612d49a88e93084113ae3388ec100d6017400a868b04721f2c04286e307aa3e5427545b38b661e4a7cad3ff07de0a647ca8fc1a9321ce43a986f30022005c31e94789f2b0f5437f865b0fd200e401f8f950dca1d3c288882b12aa2c147ddc4cf15b13e561ea86ff0cb61fa437984cd105625565508a1904d20bcc1d3872f28a113ae345805d002e00fc03692b90d2a128499a44e78e021e7c32d87ef04d20bcc1d388b3117226144af892d12aa19dc36a84eb09ce3a7a063c7a9018d3e0e3f78269080a0e9a7bfc2b10de2145279dc229070a4ac2763d4c112a13b0601c803d1fd53ae617d83dd06853a6e18f89339266257c44f4e938c8a52625a1c2650792513a4d3c79f0cb61c0c168826307a619e41468973926225bc441496585a22d0a4a8c2f1070a0d5a460c6e70eb1213ea1d88b88d3f4f943b940c7807600f417c80c68ce71cbc3e0822928c20b2a063c3930681021604287790dc21e043a987dd0c96031a1d2c2011e01031e01e803f010a031c7828f0d0ef21e043ee86651712017400a801700d601b411c8efd0d2a3c1c25185e5074a2c82063c0850dc21d5401f9507018e2dda1d2c0850dc21d4c01f95072a1e2dda063c7790f1a00ec01f869f018e540c59040c78cca2e24035805d002a08e433989a7074a031a34fc06700d609f417146738d62119e1218f1a874b544c01d8039005e089c23384690ce23a8c77d8ec5029e09aa113c03b007200bc01f8e991de63afc7b2807f029e1abca7440c780ce004402e80bd0ce2031c75c40bd80ba019c008803f018e3aca042d515256600fca838b770d3e1e9c59086e30eea1ea404280bd007200fc113846915a614f428b426b80b65394052422780ce004402e803d007e030c82740bd9712293410089e127fe0b3c50995190e5e02f4a8a81d700ce00ec008805d0592222c4c288c10146089c33880c32009089e033803b0022017401f80c31ff902f601c803d04c209a41d282b481470c5c18c844c810b1a7c3d48a4d007200f43398a13014602141798a9b2a2a547c81a40a380ce004402e8f7e810b089c0518a13017a089c0518a1304d64acc5c4872f00d6017400a82390ce6) (q (ReplayFast.packedGroup 6 0x1b8e3f886e2a853013ca6c53bf8fee4efa412c7f31049509e3f894aaa84b1fcca4c541d8fe6520aa0bc04b28494ffe12a9430a7cb1fc4a4553d18cc652029e1c03b28654ee6027942ea76b012ca1e53ab8fe24f429b7c7f528514cf63fb9426a66b0954a0b4239809a08e211dc04d047508fe026823e8947013c25144a7809e129a250c04f0941127e027849e894b013c25248238fe6208a410c7f31041207e3f9881e904f1fcc41353158fe64eaa11ec04d0479086e01e821a8c231fd4308460f8fea183a1e1c7f7078518563fa86148c1b1fd430646138fea184a983c7f5299120363f8880c83eb19a40fa445f8cce117a065c04901951aae33286aa827b012c09e413f809604fa0a1c04b0285050602581408193012406440c58092031205ac039016904ae01d812a8277012c09d46838cc61a0a343c6630d0d1aa633286a88d4f199435346a58cca1a9210cc03d0431088601e8220843b00f410e421f807a087a240c03f090111fe01f847e890b00fc2424483807e120a243c03f090d0eee3fb83ba877b1fdc1de43bf8fee0efa1e0c7f707811a1633186848d13198c344480f8fe2203a405c7f1101520263f88808a1df1fa48774ff58fd23fd2965c7f5294927be01e89eea57b1c2ca8352b98fea52ca959c04d28fd4ac601f93b8a53f05d49f993b691cf1f146a987e50fbe17543bd87a71a9215242d4890712be239c29584d3297a356a94dc82b1ad920ce419800ea517124469f4905882e17543df87e90c6e3f144c4896f0bde2414a248d48a4ff213c1665279895a23ba93bd2770e8a487483681a923a149de8ea9223035241d2061c0c30122024c3795275a4ea0b5c16d8bb6a4eb32ac1688c36a4e7128c333845b0f2549c6375827904ee1e4c91dc55d0abe00b2905c6eb241548660a994f0a4171ba404c9468a40f481c91284472431481e224844b259547fe31e84e2a37700a401084e2a36f117427180210ac946160d2819f011202d2474c7eb0e62149c40c93b511d1452622c84a0a2231de43c087dca21f024c06250ef8fda1fbc6d6504f8f4a198c34187df04ba288281fc6390c6e386281ac7a50fb94016381820105193ff6908844925613fd63f687eb1cf51f9e3f38fd5809e172a7e2c72f0f72206279dc6690dd608741584f0f8cb6197473e4f038892487a760c447089648b250ec39714393a4e9d392a10ce24e3a340c7a5279e1a025bec7c90b9a1dec3f04b678f921e9c2f287e096a31ccc3958ca8966b4944338920a8fcf1f242e585cd08b612823f2c7e50eea1f9a582c657150f17cca7a4a4182c2057c3f04a298f0a1df4510c7dd0fbe05b41ce4a1d872a01ea4fbc7cb072a1f7a4f7c063003a08724f6cffb2222146c88749b7a13a4dbc28d9366935748fc81e851b2481269e025804d070125de81f9149037646ea4aad1c322a206ec82348c389224e62459c65d0e5e1f04114869a80bb00ec01f805c9083210445948b58ef616d43f0488b91320c7c1c187de910b1e5c37f865b0fd224b444c89750cfe0c942b9880484f7199413d42378f8a545a05ec89f010b257c442405d8bde1632017c085007e541c371802f00ba02f411b44e9914e25ea11bc7810cca08dc20d95171056222a11bc0c7105629544d39498817b01740178665010a00fca8386e3017a20ac51440bd810a017401787810f1a1de401f95070dc60f5405e8a0513de1bfc4158a192932545c1f78625007600fca81863d13f628044fb817509a618649fa40bd810a0f5402e802f0f02199401f9507007a1b8c05e951710562e4455083f31e063d345be867109d102f6042882b005e1bac01e803900ba0c34042823707da0ac416787810dd21e3432c86650ef200fca83803b0dc602f40c594b30a2a164c45a87050dfe2afa45ac1d707de0f543cd87e912aa526432387e107061134461897912ee22d440289d5150e186453f495597222d9c56c84d112a908de37086eb00ce00e401e806b056a0b8c3aa40bd810a0f54186805d005e1e0401f95070dc608dc1f6827d017a26dc5be40bd87aa0fbc3c08b050179089e26993ba817b1e043328039007e2e444d58e9309d207fc3388e991de602f406b8226846f1bac0338039007a01ac15a8eed05c6112c78f405d805e1e043758085007e541c371823716a2287402e8a8b13d9287601c803d078a0f5c5108b3480bb287402e806b28fe290476083dd1479290602e806b28fe199401e803f143a3b04787822907ba2902787cf131dfa19c478d4ec18cca3c3c510822914812d460638fc11056295259ac2b5136108de01780850dc608dc41587790f0201a4186806b073a1f8401f95070cca2cd4a4c95170c8e0f545a883b3007600e40ce4b51807600f475e8f01062e3cca11bc085005e1e0401f95070dc63f0441583d516fa08dc1f08a1900ce00f403582e313ce08041688efe846f1bac01c803d1e020ad410089e6805f0214371802f046d2a2e1ee8a21807600f4275c7a927b908de41584eb00ba01ac00a8a21046e09ec01f950714532a2c445c05d00d6005411b803d007e29d450c8b7d1722107455083f90cb61cbc3e08229257a49d41e582690ce2513c788869a89d701740358015144208dc13d80670072004400b803f09d6075c44587c529321ce4a0e86490c7a0b8c28b84e32419222e01d803d14ea286452a8b9107f2) (ReplayFast.packedGroup 6 0x4c42f9807900ee1f243f2953f8fba54f63d4839caa771734a32861488f31c5423c93d6aa731fac20782f31032258c4c3552f878a2012a2dc6252a5e516a4b6c46916f91f9e05f90ac82631f9c098896caa6b04248f7c15f02751f9e0988d53128235a469f84a518b2124405f90ad12ba03240729525234249740d391ee8263250409885e90f921f9c0af813b28a600a4250552b84e60f02534c3dd078125066b4952b1aa625046b6882b1ad61e8c40487191a6635b43128d530f7e1cac201881913163eec69f8491099e54d42954a6584be0e724a0c6250c7a356c69f81e98f7e12442a687c503d235ac3d187dd0baa17bc2d48d49120651d49d541e98f7e12442698a6514d254e40f487dd0f4e35222ebc4d30a9a24ec4a09475298e2424304852b037616ba0f4c4910e5a134c2a687ed0f7e19743cc93bb123a246c7dd94bf29963cdc29585251f2a52142d480bf017212ec12481e90bae211443e822aaa7315342ea85ef0b5235244819475277554de3ba87830b1d54d605f8c58aa6716a4a65891aaa630924423552b8c7e54ac6b6552f907a2634a96c819082e3162a95c5e90f9220ac6b595298f461f72a93d43f0c0922f620788bd28f1549604780caa79b1c049e64b7d8c2e2df42d85523842e0cf2a90c98728ea16c2a8fc6e50c1950fea1f8804aa3b1c1c4024131826217d43f2551b88c211a46b1871327ad54661f2841aaa2f1ea419f4861826a218441b5515aa2a05d469283e5101954562a6860909a252ac69953ab89a6152c2d886091a6605d4a7893aaaa27023ca1e5511811e0312a87c60d2a1b1b74404550b8c9a540e32880f30a8953d63e2881ea9e30f9469254e58bde1f92a71c5d50fc9537617983aea9b719dca6cc575299323f449a54bd8e2a1ec423e93d6a96b03a4064549b89a6526c9dd54b39f762472a57c719101552ae38c8808a953153430d94a589a21802a50c6e5103d526e48e8fbb0a4d526612d8220a7d31c4c9f4548f8a9650e6269860096fb15d447c891a826304c4a1c87cf0c7e17a4a298b7d0942522e014813aa8ef18e469f5465821204eaa1cd4390261516e31d8d3f044e356aa29c5cb0b92157c09d544d8c76156c30654398f9250d494d8d6aa86b1e8c3ef53cd88d219da414c6ff100904c64148d6b279a20a46b58d6918b204c46b6496d92da354a473c269075d20a66a9896d18b220a469f87c50fe635a46a987bf0e5e124405f87e50fbe239c2ea87a7099a35242958549283f2394a6585a8a517039c064482998b235b43f28d691aa64a2c414540784c625329f4c7ab10114f9e22984a2a79b1e8c9d9c7c50fbd25b631a8d3e82631e8c20b8d530c6e25b44c587eb0e5e197440486f50e321c6c6998bdb04c625342678d3e825f04bc0988905906620da2d8c4d10b6120a6414890491171e7c4454f218fd63c8293cc04724f109ae018826aa75f1fbca6d5215899e528286ac7e927d1030e02480c29e77198c79d4ca38cba328a7e2c54129c516564d385949f831fd49d746c18d824f9a340c6630d0119ce32e86729f2b1efca5749d58e66514a4c2c733287125e6027921492e31fdc9d9496f8fde4f324b6c7eb1f8922d63c188b492d71fcc7e049698fde27523bbc25f0eed259e3f58f9492c31fbca6e434582be0d124afc72928b52576025943492b71c74a3b4959880a51322d8c7ed28c916062d8858092af062486a49498b62507a49cc0ed280d1a7632e869c87571fbc1d546778cb619da08dc03302351a6632e8698840b00d41024203806a080a235c03708d511b601b846c814300c4050409d8062027204fc031013d029601880a4826b010c09a40c180820302116c045045908be022822e845701141154207806a081a118c04504610476019811c892b011c24a4493808e124a24bc047092d1a6e32e869a910325e4440492f92f224ba465c985119521ae4c2886a90972614425492b930a24e2480c9851201003e4ad800e919f256c467487592b621d2429c95b10a523c64ad88f0906b25b441a48d592da252243dc96d10f523264b688d4915b232445648a39192228a444c8c9111121a6464886888a324ac22849099256242247ec92b11f9237e49588de90cf24ac433494d92be526a0f5c95f03d524c64af895c909b25bc426489d92de227247cc96f11f1249e4b78930917f22fc49348d1917e23424a5c8bf1299245645f891491eb22fc47a48d7917e235a494c9291295225e494889690fb24a443e483392e220ca43bc97110ed1dce4b5877292a725a43b948cd92ce1dca465c9610ee51b564ac86d490df255c36a486d92a61b52228c8cd08a121ae465845083d721bc0f5484d90da07aa425c86b03d5016e426805a908b212c02d4843908a016a41bc84300b5003e41b800e907320e40074835906a003aa41c4690e021e74280809b056a52060fb867e917b22f4464947f931e2062a3cc631081e05d41d487710fd60eac369876b0d9a2064a30c987123325e448c8608874f1fbc1d343af8fde0eba1d4c7ef07510eb63f783ac900b1fa440248198fd62062302c7ed0c0918263f686088c031fb430046038fda180a303c7ed0c0d19e632d86788cfb196c33e467b8cb619ea33fc65b0cfd45260279148a21f0124887544b8096512a11bc7f3046d51063f99516a87b0124a5a54338cca542aa17c71d291d)))) (q (q (ReplayFast.packedGroup 6 0x43408587928a2f0394062450f8a2e1b74287564f860e09dc1e0446b8956113c08e964f08d5596eb188842acb31b7c3788512acaf0cd40955655808e010c8d048978e76209a16ec845112e0b72694c40107e60fe469448d188d6234442a553f899201e403b953eabdb01d4af6565385d6097c3f256518dae1b94289564f91a2217ab26c25b0569592e2588846ac9313042e5564780f20baab22c2f92c45590e3e888228a171b7437882ae86ff141428586f286ef0dfc3c283768b0b15fc2c28792ac83007c03d563fa97e2332b0fc0e32c3d58f60878792ac7703a4062563983e20872b1bc11b000e0272b1ac36f06c61e4ab19c87310a20272b18c85b023958be17f802c818301fc060562d810e038c062562b8f1e1e041be562984b60872b13c25d043558961788385063d588e3e58378979b332c1e48bccac430f4c1e38becac3f021c05a561d848a08bab0dc55b0b9958662a685491c85585e34f8968ac2b0da41b29432a1d700cc01b803521d5584e122823091e724a4479561186ce0502b07c84512521aeab06c1130059582e13482c8a7cf12fc9f3560983c6080ab03c2a104352ef61eb83cb07aa2ef2b02c3652ab54fde205826927e24fdc1d553d58fee0c049ea56038f860fec09981d30a3616bab00c15d028157fe07280c8abfb105cafdc733103157e60dd903cabef227419055f58dbe0f02af4c3fb2bd157ce1789576abe30934a5155898f325622a8ec7992a39574e18084192ba65752ad8c7012b6157be17983c7075157b603782eaabd7134428055e982661f0caf055e785de0f02af2c7c52a5156fe3e595bea7e705d49f955e3821204f2af0c38505e20d62aefc3ff2bbb098cab7559b87f605d4acd55db87265712aecc27307c20eeaaebc13306b152de13494b6a7e70f2c1fa93f2abab1f4420c8820aba71b9c1e1559b8796566aae8c3010f25573e2ea87dcab7f1ea4adf55cd8f6a1e4aae5c2010f3e19e2ae4c76b1031571e1e78968ab8b0be4a8b55c38f5e202aae0c40b04d225baadfc3930fc156f63628804ab770be41c9833cab73035c05255b782ea0eb2adac201063d55ee382957aab67152c3014cb78f8a32daad8c4690cfd56be10b8342aaeb108caba55ad87061f82ad5c3dd267955d61ee9574a4e30bec938933caaa704a4aa955a990762012ad3c25b05d5569626987350a55568e11494b0ab4322b43b9559f817e133c166959d907e1b52a91c7b32a45566e17a93f2ab3302fc2955597a4e20f02acac7b327ad552e3d2954aab271b3c30055798f361c1cabc55918f8a208aac7c0870059563605f8672ab171cc49f555898e0a2012ac3c705287d561609984910b5d560e3e087c31cc556060ad813aaaff085c341557d84520b1aabdc70717f15306a608356aaf30f6440255778cba1f0479b557585f60ef2ab9c4071b81501e39a9406aae3134c2688dceaadf02fc39a82c8aadb0bd4a58556b8de20acaab4c54d0a9638daa4fc1330f86527aab3c4d3017e1cd4293556585ea0ea29f9d3f30751558e0b08140aac310442038c6aaabf21a4490555d91461dcaaadc259047955663ba877d10421b9c1dd55578f6a04a42c755558b1e16343d88480aaa71ed419f447188e2162aaa8c21712b5553e17d833eaa570f84a95554d82ba04eaa96c2170e2e1a22a8dc7150905542e1f5880aa8ef0f2413283aaa75715242ba529b84e60eea6adc2fb0f25352604880ca9a7f09cc99e45e784f21742098c1312536179a699c4db0c19179e3d18d6a826304c42f395411ada51dc94d8d6b295634cc09885e72a8235b43e38d251a7e356c40688090dba1c4c9838d63090e352423483e5083e100c9b04d3f8f8e3494a5595411ada34fc9d58d490bde542a9d5c7310f8e52ac69993ab0a9620f44c687dd2a3617545be875f2a594a6e09885e72a824a6aaa5c7c727a1551e22b847eaa831f3439d881eaa771c740598512a9e31e8479b5487a90e16aa9e8c6a50d521b5c9e89540a8e715542c54d53830651ca2f3cd3f2a7635b439887eb0bce1894aa38d6b0f4652ac69984cf0c76354c40688090f761bd4389871b1ac62f6c32d84031032262c4a6826529e155260f88218aa8f54ec94d554591fa25faaa1c4db0306184aaa0d43103da1a0aa9dc63d0bcd3166229849e9283237447d45e79a7e18940988d5b0bce190c4a087950f4e1e8c3d28d491ad6358c37f8c58aa2b1ceca2dc7cd0d49250609885e70c861f3469289409ad3077c32b4d258be61f7265bc5ef0fb93166a6784d32776186448e883d12fe201462c8fbb28760fbc39d87cd0e6a02fc29584890d56088c22082ca92831cec3e687df0d4a1a9c12c8815893e00aca1845e79a7e18fc6b6873102621f4c6ad84d30fda18942f485e70ef61df43ca87a70f521e8c3d28d49196e35ac6b193bb0c321bfc32d891d124220f44a6945b1f7621a44bf8261102a20141e283cf1a4a0f040b78c59017e14ac0ea8489025a173a2f3c1310bd21f4c3ee41e98902162a098c1e9128204c403b8d3f1ad218d431c8d531ada156c2f3941d0f9e1b94a9d4d699ad234fcaa08d53092204c42f98d3f128201cc62c80c9017e42b4260864c83d3356c69f84d30c5e35a439695411aa61efc248854d03d235b4aa18d6b0f46545448e891b107a3eeca65898d0a5616bc0e38818aa8718bc0f4929aaa83) (q (ReplayFast.packedGroup 6 0x4ee625f93b8a66b00f499a57b3ac7a025c0c257b1835e06cc83f579188325a4a17fc2ff2f21534ea3794d302f60f02bd7c8bb107a181abd6c16f2a55559e3179566af570fac40757a98f8a5092b62c7b3042e256cb62827504e200b417f811f06855e9ea6883acaf4b4f7c40c57a38faa1aaabd0c187031a03daa73c25f29cd233e24080250169177612d82a105d911b60a6844f0b4611b446785dcaebb258c45283568bb70d94a1545d988fe5d7424140578bb2015c2ed579faa560b8a2c4c4c10949160e2c185890f255e763e986a8ab2b0864aca821aaf371e94341579981d25442bcbc5e90b95590629e85432c8211fabcac7110ead22fe36b86e7055d187e04f8855117e187abb1c0ef2ec5025604b80950de55e4e8c181b720215e4617e802caf1f03d4173578d8056086a778c70509a2186c27d4e9782ba3a5a1aec2f506ba3bc41d34d5b8fee356abc5c6d30d9a3eeca5f85250e8a1a62bc4d52b241a5e1e0bf817b28d15e1607380c2a75718749d55783899e13eaa55c7a3295559a63bd9668af0313042504e1baf02386c3178e60af0318d43158e22aeff1c34a6642c98e520b22bbec7a3101959ceb398869131e4faabbdc0bf20cd5dce0ae9773027a158c3065779841a07d2a8dd51b0a255ddea82867eaeeb199c3318482aedb5db40e8566b8dee59aabb9c15d2ee35c64af18612aedf156c320860caedb219c4c6576b8e6e1a92bb4c7830ef61f72651c4910d5a328abb3c15f06ce04eabb2d4a31222177abb1c509016958f6088963caec313d4bafc07f2ebd4f2638a93c8aebf033c04f575d8e2a1a0abadc0370966528abacc4c900f55d5e261807aaeab1f643ed8104856f008406242ad855a1b7c15b575384325b4c10e56318bba58c4487575188a612fc23f574f81b613c404f574d8102027aba5c5550c255d263e88820ae8f09641ce57458e161d52ba1d65d02790dc61b883750f255d06261849eae7f040409e573d86d20d7c3c9573b8aaa183ab25c0472c955ce6009801b00f55cde008801900f50cde19b832b0f255cd625685190a6958de5469636ae6713dc04f5731acba5c82b97c9631276521219cc32b04390cb6095832d06721e4a045c08b011a1bcab96c5bb2e4d5b3612a96ccae5701c403c80b5004a11fab2dc0332cb55ca615382e4814301fc27880a0addb1c44b76572782c2578ab92c3c707e625a2b91c45709092d865b08e7a88d715cc235450581de141404680b4852b03f418b811a85170a2c3628294ae4305842dd813c908b01142588695108a21f4117571f80ea01e42c48483005204aab8ec02b004e120c03b812aae3700ac10e57198b86043409e57178212512ab8ac0250189081612181e304095c4e12e868298b312fc62c550b8472008c0624f338f5e1eac10e4f1f8e361de4a85492f8cf224bc49d4f1d9e3a3c7c2228f329e3b10ec21f8f1cae23023ca34570d8dd65c32b87c3932dc55c3615a970305655c06b7f8f6509663dc2233d70108ce3c32b04c3192c115c2e42e811cae1300f401c82b4ae0f035cb82c08101395c0e33186692c515c0612682491df95bfe25d84b71eb93d460f18f50adfb211c42188512c6f216cb1b56fb866a5b8ab7cc08701890b763a482dc8b6f130c2db56f781fa4862b7ac94d11720eb2b71c6630cd25b8ab79d3e111315bc63388ef2addf1b4c30354db8e0211a4a6d56ed85c21d6279dc06700e203bc07a8f3aadd724a442245b78cca199c2db84a285bb0aec16e4ec78f820fe445982291d8d5ba616f8754adbb00ecb6e56e78cc619947258e550d5a3942b72cf710e963cc2777c7810ef23bbab71c25d04395b863cf8671063d5b7e12b8238adbb040c0449468adb71de440456d99242530c1d456d787d61eac40556d5830205f4016557f8f6655fab69c71727ad5b462298482919f233c48856cf84b208ea9e1c15b27855b360f68218ad971eb4a5556c98f361e5c62356c7860e09dc1dd56c58e2a11cc34456c38e3a0ad2b60c0ed01ea1442b5fc0e52a215af63a8874f0de55aee26d8610a8e31e44a384fc18de209dc13c8fc0ad731534304568788d25a1ab5bc25d04415ad6013821cad6709ec7f5968f04ae5a5ab58c3df2b8557362a995ccab0f1f2c1bd4cb7a952186cac3475d8f4e32da3adc75d0dae1d6aa70c70f29c13e5632e8f94a84f1e8ca1356af82ba04f2b56c7910c164ec41e156ab8e8a1492b54d21d248210b491456a782be0502b52c63d2b2151c630a84e128e15a8e2ad85c8aba31f2cae856a18e2e0acaae8c7f72ba158be13882752c5d4f263d893c8a6df18ec9b7569f84b60b8ab4ec13322f15a6e31d8d32ad330bfc0828342ad2f03d4171569585b60a32b49c30107755a4627d852d0ea55a3e39b8752ad1b1ce4a0e429189da0a42b45c94d11995576b1282f12ab95a26a82891cad0f19dc27d968591be24d29e7d3cf090d5a0e31e881ead031e0c3ee567f9f761492b3ec1752bdd59ee3b2875f0ec61e5445394cb06b216ac1c185d50fc159e63f987d12cef0be43c9567584ca0e9a2f3c7912c9e179c1e05673882a4f2ab38c2ff023e0cfab37c71527ad59b62aa9556acd71ab433b56698f061f8aaa8c2732aa1599e3e58393284552062309480accb11f42c9557f8e2e55fa938c7f724e1598e4598229128622b41ae5661858208aab2fc13f2cbb) (ReplayFast.packedGroup 6 0x633e5fe82d118f9633630e86191bed610628998410a2962b617a87993159548e1f39522b1971e643f498c98a92616ac63c6d10ede0e9ac56c5493159586e2f487c92c3563162cf8f36b187189c11358c1b0ea4b42c00c619300129a617d8a68b17f1dec3095237a48a0ecc91b578388d25e0aaebc7c32bad62f63e386a4b17702cc17258b98efa1e143f158b78e2a5e6ac5ac4cf129962ce0dd90b6b163124484a58af8e6a2532c56c7c321a962ae1c28320b1534f8448b83cb0c324fbac53c04d009e1aaac52c6f10561628e30c989eb14301e411c589f8c5e523abe1c3e12f8604c2c4ec4d109fd626e1ff956eb0eb61d496f4b49969214d2c4cc3e11aa5625e0f6837cb12b07b411c589387ba354ac48c7170d09623e0c1936eb11b10b42229244b11703f408d5889806600dc2bd58878e2a1a1298ac419262962162978cbeb10705d4c1557f18f7e1974269862709225fc4437585b8cba616a41cc87d107162060ba982330ff5344af7587d91fa2282c3dc52f2f0561e6a64867eb0ef1fbc17a8b430f861a7a3a0c4690f3a196c26886170df6541446e894d279a1d0427d55bb8f5256ea4a0c9410af561d6217921eb0e70fcc13483aab0e315c4933586fad0a57aa4a9c8fd12a561b62ad8792b0d718ecb5158698e5a253aaf5c6172bd5619e23993d6b0cb0c1401658638906143ac30c1150af55e9ebd39822b0bf22dc303985d8d9e3cdac2dc7bf1e6d616611186a6ae1302cc9889708afaf0bf4beb58578e761f34353426184c22532c2ac1030255614e08c8320b0a31fbc48d89211e6e530c36883aeb09f131c23f58238c2e608ac26c175275d612e24885d71f295dde2309776a627054cbb2531187ce077409192f8a1f34c4487c9312ae131c7437396512d865c2410893f8a4df49bc82581c922a95f5e13897d6b09305d426993aeb08f5fdc0c25845807a00e415657af8a9605d430b84d12f5e4edac21c63d2d75610629d8482b07f1bec37b8dfab07b00a40c2583bac7a0612ad7c3f507fe31b23d9c7b32b5d502e387940ab043185cc10583981da0b8ac1bc07500de0b8ac1ac4cf0a0160ce07680b4b06351d4446582f8e122532c16c25f05c55ec610582b4a28b40ec8a281c924715e4e0849766a6234c4c2b78573262145d68239151039249aa87dd793036606bc8475039a2ea40e287cd0f90ada43ea81cd22d2286072481c5175af6245d40db900ea5f302cc0d250e1a17e43840e48ff29a7f0f6c69f52e7a5f24bdc2b692e6b057152c31784d30c1160a631785b0b04f06cc0db900ca8e34b4c8399767035e45a27e0cfc128e20f02889c573222517ee97085fb239d5d7632e87c104525d72c10c79d08d26084c11c54b30456096a8288dd2905608e2688606b0435a2433f581faece04ec091833eb03b1b5c372850c88ab1154242581b898e120ac0cc7c70d4d605e0d280ed230960568469237035e4602c09c45508fd0ef621183bcb023016c47a8534b01f069c90f58038d061a1c25f84530e2a11fabffd8032ffe30e2c06cd6f07f232bac05c1670255602612c8238b00f1ab4745580582c204f2c01c2db05a232b2990c0970112144a989d32121fa15c498958018a96181aa49d4930de21842bffc2d717714c56b4986e726295ff61fd83ff18b55fee2878513007e51babfcc72d0922175ca4257f7804a1592bfac7ed0a96258abf9cfc128e20f0abf8c9090b5d5fbea5f9484a5eb4bd487a857125c95fb613482f504525fae1ab82c72fd350ec45457e782be04f2bf2d525019602441e057e38e6a0b44131959c8cf31bfc3cb8678afc35f7cb6a860f0c22158c270802cafbf158426f860cafbb136c059871d0a295f6e0279514afb3116ca8a57d7841607d2beac2fb2a55520629e80b32cb2143ca40895aa7f314fc9fc559d89a65674ab757d38e225f4613982aeadeb1fbcb7a57c7878e1bdcbe388412ce95f3e386871b18255f361e982d104c64012be5d5d50dce5e42be4c7c510415f1e10082652d295f16139871128295f0e1399692aedb1ccc31c80bf2eda2062b4dc55b2d355ece18083c0ac531c74b6196290565549e268861b2a4d24be37b86ad125e5ecabe0d00511122602bdfc7e52f7b192c3ad54ed8a8253b2bd9c6ad116559d617983cd2ce9580e31a9602ab3f1cd4acf412f808604babcfc3012f3d5cbe32e972eacdf1e94b3755978fee565a790c65d1e411bb637697b2ac8300fcb20563182a658c2422c24910890cb60b2832c8aff15fcb4057bb8992127a2ebc62f0bad49ce0279272a42b1bec90a56c587ce5b12236c4af08d94eae3cc93aaace718dcb3956638f82598a45ec63111792df62a58b7c92db1e744b657ab8e1a5eaa74bc04b1d2d0a560a8829481430354050560984865822a85c0e72a155ba638896e8af73053c08e555187ba5542692c7c71a4921ae32f886a909b198442641eb8cc207aa425c6611095114632f8450af6f1c54b6b45dd81da1772ae1c3e92b850ce612e8338ae7f056cb9f4f3b8db23ceab86c6d92e19595e0b29656ac8b0e4cb224f958e5a3e52bdac70b2d1d030606780c0ac0f096cb03561182be5842abdc6f92af5562e31c958a92b31fbc4ac494988ae252249cc25f127125ae3e8896aada312fcb6848978f9a225aa96c7b32a59452638c88108dc713048a446db8db61b8a9ffc1ed27fd))) (q (ReplayFast.packedGroup 6 0x1e844b1536184ae4c360f99430a5c33eec2954f5184863d42958c5f12eaa04aa02bd9b500ad3f7e0a0813b0f92597202bc43708864ccc224930d08964b8402b83e704be075cb4b865280af097ccdc839d00ae3f7c1529838a22f1c347acc7a31011015e88b99bb26ee015c8c881af2a26427202bc0d70f963d647ab836306d616542cb99bd26ea15bc02b890f151a216cbdc80072e664ac49b059bd8fb616d43c959bb8136075c0ce484583c62112958c7dd0ef64ac42e459b99eb23d5c0b2818f066647ac1ce87cb034e46441b1973f2786160c2a987a70bca162acdbc7cb073966d621b8449261a05b40eb8650b1eb4f34234986e92e363d44b859b388460f0aca1d57907b20804ca1897ab36305bc53447b587ba04a43da954ea87315343139438b35f189c65b59ad87d24f92b17c3e7025254b4cd687b308ea58bab2dc0fb2cb56616268894cadd30b7cb7458678e2a619aa05c7f52815658e3dd9962ab631e74ad859158f726452b0dc63b2c354f363ce93ccb07f1be4c1f55cb8e06572a19cc1f1067125c61f2818307821df4cc28970b35b1c5c1f381292a5a085c15a87b308ea02a417f4e9b8e06572c1008e9ab3571c3c3aa59a987d61c6c40859a7992e32a42488c86b2770bd4c9d8f82b27b18f4cd28809327a1dd43729682b34b18f436b86dd33475a0c3c1860ca8a309a4a288f82b343189c5be599faaee21b2ccec2692b3d666e30c861d1be5564e41f890a8917133c29787270a4e149405c80bb0915543e3ba87832a1d1b0e2a586192b26201435f86c31e6e246c9dd549181665242cccc53d2ca25382ccbc91b12423cdca6186d1075966560998ecd30ed664e31e8d32b323106c411598380ee660acc7d3ff3005663639c94e0b317152c2a48e60b1c31c4cc705989817e426acc3c841074d661636e880ab30701bc2a24893a98e224acc0d243035e4262cbfc83f05995bbe20396ee9f070bd47c1597d8c7e5a32cbdc269074d65ae1e3831e88a7114c240496fa78a51d44b74a3b947665ac59941278f6a162c2c78477024d65e62c785930bda1202c5ac705316965de3728514b2eb1fbc3998269129925be30486d312dd65ce2638592aa43548440c53dfb2ca18b49ef59718266307acb7c1331cbd049e093807ab2db11842c94905976e0f9c626448b89162412cb5c5530bc6555acb4d4c3131e22ec41e854d0c5220643658608b2cf14bc70859658e6218b440c550d8c1e18443bd950cb2c71cc43198818b2c30384421595b8e66656acafc7332ce5657636e86e50ea90a5e14b82a30de5656e3988c86b2b3040cc0559578a7a1d6a3e9c7d30e6e126c35246558baa1952aeec2d32bb902ae05584dd0a25654e38a946f32a600b2b50c2732d41056e0ad813eb2ab02fc31c909cb2a711cc2865951817e5692ca7c27305c56506134994a851f098c169828eb27b64f4404585f80366502b77c2f50fda05d4c9a985f2ddd65363888754b2970e9ca5cd4b91009652639b97448d9f18ac36759478ef6651636e8612b1b7050c9da98dab287227418f594180c204aac9bc4110cba64dac9fc25f283557de01f80390a294f5eafb897aa7a34f5cba893d0b27b1dec30656e984ba22fcb74593b845222dc4538356ab2725ec4ba8f37122e564abf7d65d02853c46bf7890692b3256478888b2b27305bc9e9591d84d26472c9bc2292b3d5bbeb7783aeb05f1fbc13284cf305d1b3e20382f50fde152c0ba99350c121a7e36986cf0d3e25bac9ac40705ea05d4c2859338e0621bac98d33506f964be4b99004b25b0bcc192592b92660c92c94c2f304ca08041d696f3ade60c92c4dc3e53135649e79b9925923618023d7c7af1019648e9f0892cb2431ebc1f4880cb0bb05d43f795c130a222dcc2e8608b23f24741678fbb0eb214b4ab3591d8e6a133c4a7590987a26424a8e498182ea18649db88bb298620f44c0991ab15f134cc57591b900a1b0cc0059198dce0acac8bc711056561a632e9868b22b1caca4255b7a7c256dac89c19f034a02240c2550b84ae542ac88c25705cd643e0c1952ab0cb0c0cc32590d83065f52c85c70d10116426a5c8960a943183c3088783294151ee32e872d28f555f613182d12af9626e406877b0efa6422bb7d43b31355076bb786e52839260e4c1887eb213060c1e099078de2184ac82c03d00760d0ac81d3e12ce9577e90d9163035e419aa41c2d12bbd51f632e872f045251f2130c8dd2a0a196c3808261290562061fa9880ad231c0423484d10e721c34a1286250b62247446e9690b203121c2628752b1e31fbc9e298f0a8671f54a1953dfa7be50e2c7fc7032d1515762e685cb0aba1282b23c0732c8d63f638c95c2b1f71de440558f9889655bac7bc26531d563d60c193b0a83b1904a0e58f381620b8ac78d8c712c559f61fa967cb1df0fd41d35831b06255bac76d09b231e06bc92258eb89a605d41fa862f275d63a61f382fb04e65e244ad820b29a5639e2628486b1cb05d4c1143e3860210641f1929a8b5704b42d5579184e65e421c8c2f902460e4419f58e3898e121abd7c26507920fd4bd758e1807e00f434458df837e0d624b6c54b12d9637602f802cb1b7158c9e952319f5648d42789230b1b3136c28958d783060f740d058d589b654eac69c8390455157e32e872d09a6253209cc1390abe044ac68c4232bb1) (q (ReplayFast.packedGroup 6 0x24e412f838317422e741d2807b0952198c741879f05e60e0cd148e9b18723c7c74686ff17362e7c374878d0db23a8c78681ff2f723bec2738ec527ae0c840c7889f0c26541473c86770c36118428a8e06af731ba43c6818b0c263b8c0ba8e7889cf1bfc0a780d7108e528c135885110ba36ec04e80072f710e963318e830f3e0bccd148e9b1872199474486e901ea32b439783f309ce54ec7034139874a198c74183932e1e346c09c8c3931d632b209cc6631d06346c3cf9a2917422e74374878d0dd61e3c36c86690cce3c7c1588e8d0166064405481990c26381c0168e790272399c3158cb6874b0e4c1d25a2987920f2cd1443a58cc63a0c37586d92dc6346c15783c7074a30e2d14cc391e3e3a32b88c1092e21689e3c087790fbd689618a83172529688e3eb8419104554a62f49528b44320bc72a59058dbe1b9c3aa52718f5264149385a1f81e260b2a77c4c929dd08d6015823509414f562a993d4a45f48bc90f843725bd687616882db14194f5e9eb8804b4370ccc1ce5a19a73a42dc28d9398b42f02fc4f845d38f9e156c2e95a158f8e1aa230fc56f0c3d68463de83fd12a1174e025804f0ba5683657d8af900596826d04988f34196826d049a0d3422684e31b86391c2d6846d07988f1ccd683e31a8e30b41b68246e086391b15663e3d2998eb417606438b93ff2f356826d048d8b0c6a50746d05a098c4a1f1440f86e5030618429eac7a727a95db620795fd278e239a26ac4d50c115d5e20b976ca45f112c2208435245d56060809580a8c7013cbab493b8e6a0bd41f887c3045267e449d8943278a20fc4568f8328c65172afbc6f10dbe57dabf4d4b12fd20b32d03c15f2bc5681699d91090ae24d32c75d72510825f32165c35b088a074a162c2cb0d9a0b12bb7c3f50c5e4fc4269826902ea63ac304843f2ede2472163c72f058d65a63dd9968b40718d43f348238c7e208aab6c4072ad9680631e97e0a967134ca1c94b30a550ebe314854d32d225bc1d789870d9a2062cffc2f30f36652acfec7bb0c6e2062cfdc13306b967e63df9458b3ef1ee440c59f5825a074ac9dc7c1327553c62a594f0b3e718bc30253b784d255bc42793b6a627036c98950d58eda1d843b3876f21a96276382861b313967c64be95052b9567bea678238b3db1c043cb861b100964ce32d87ef04ca64cacf5c65b0e02133c43742c7880a3e0c114884f058d09de1838277078545b6841922f035e45e283bd077035e45b2a3ec26305a251f2a2cc72d28b167a6044802cb0db1fd4c3659e7a97e6452cf2c40f0c722062b55c72d0922197443693bd28be238cb558f94b3c71ea4b38811f2c4e4f72cc7c7cd0e765454cc786a6a673441c2b99338a82b505411e4f51808a3d42cf0c7ef33b95f8e1ff97e2a93b1ce4a4e59df8a9a05d430459d9b3b21822ceec62f02ea134cc5788b9123a676eae087710c114fc60ba84d327e22194a3a93c50c121dc447359d9924221a40ea4d9f817e627c3178d9eb23b1fbcc8e59d7a8765172ceac62f1cf5567e205959eb3a71c443a95269a4d257fc85a59d1852603641465967b2ce377ace7c16f2ae9641e0c1990714d167369bb81b5216d672e39b8caab39318bc113427f8da609fac57c269315d089e1138619287d671e2349014b0a361443045999a9a2620ac74c53d0cad1b3e3e186ceb0df1ef440c55c98a9611a430b857a874f1fac39884cf129a22e44c595c9074d612e26886170a961c0423487eb0cb667142d8896d123a246ca8288dd129a23e49e6850109f61cac2bd824d0976036c0a996eab06311a4c3795b0916321d44584f119e2216babd2c6ad1f2954be3df984aa7131ab49c44cc7998e60a2a8fd647290303d42a24dbd8c5652a26ddc61d279a53f44024db988d24f343a28ef09b634f1441d95bd0755365638e8d949b5360c4c514d9f923a3eecad24d95ae1263a26c4c0b3333135ee39c96829a471dec3ba863d2a3e5a0a663d4b32acd259e31497a512cd31a62f787a70fc12a4639c8a8f8f8a5a0a130ccc71b2a348c6dd8799151e2a44415882f1b7a36e43e2873932fa5a0c6cf8da91b121864c61883d12fe2fa46d886ff2a5e09825f4c7a5338d09866918dbb105636f43e28d8918d21cd44178db90e725a0c6d4997d1b3e331c6ca98c3123a54142698619046e0fbc3cc87e90cb61bfcbf18be90e220984a408d7a9a47348c88b8db89a474fa46d88d23198e365441686f71b7a64f4a5587a31b5235ec40487ed0b62134430b8469338a1c6c48e8be911ba1d0413fc27f0a01671e39c87c5337d5baeb7586b8b38b16c4b4495b09a47348c6de86391b11348ec9e8d231b51670e29e98d4b383130c25159bf8e165d1481a86810ea65316a6287dea9bf1c44a6f4095812a60eacddc0f105d95dde45688ea998f331cce04d238c5e3622663ccc7105636ea663d4cd0dae331ca7a99bf1b79331e691876b0ebe533438d8be927d236c49f283c50dea1eb4cd68cc70402670c6cf85530bc666ec2c59777113d670e3dd99c18eba36f2691d3e91b62196ca66871b17d24f941e286f50dae66fc6de863f327a367c6d48d890a9a1fb4cd68cc70f3e0804aae8d230fa2208463483ef2fc566febbf882d1b7166f62f78656b3771eb42c781153352555c5f48cc704020c92cdcc7b10f9266d62f287dcb0730b3c3ac573385e2) (ReplayFast.packedGroup 6 0x2da43cc84693341164605381390dc21b643aa825f0ad6570c33281390cd21b6405386e10eaa097c11d8f1b0f021d4ca9f80f51eca1e343bc867528363b146dd85911eea15c4d238c909b771b64370875502721e043a9953f01ea00bca73467594ee2e4c1148a1a8ad71e043bc8a20814f19a433180a704ba086c78f96e3066a15ac7b28ec50cea69242b98f788ceb029cb7183350f1a1de42c9456b814e5b8c19a878d0ef2164c3348663014e097410d8f1f0ad6029c01e96e3066219a4331825d04363c7c33a96e7066a1ba437586d917423a0c74694f908d23704703839b0796523405985111d7a5b04bac46759e7215ac5d09a2929f237022b5c6630cca20bcbba40a984be5e3a053c6e90cc61b6405380a904be19d45ce8ba11cfe44442b58a870bde1fe4d1096c11b7539fe3318e8317422e743328e89027219a411d87810dd21e3c3c386d90ef23bbc34a9111150e17cc2f480f501da5b049398e9d1c0d19d63c0878f0ef202a488885f30f0e19942f4927302da04e4334825f0476198c417856b0e8a19d478c8f091ece3d7434a86711cfd19d633186d90cca1de407a9a2d1db915ae09c87790152097c3c08a21014e3c347a4893906663b142b580f507ce0bb22b5cea31eca44442f485ef02721ba432c86630db214447b884f11a6e38246fe8de11bda5ac4d1886750ad661dc6c040a98f021de43ee8ee90896029c374878d0cc61b640548e831db63cec746864b0c8e17bc286860d349236ecc6697b89dd3198c36c87791e623bf4741882f34553b6eb788efa8153112c3a587471ee2192c77d40a782721e04375878f0db21de41e2880b014e0d0c510806300d6097c15794f90151029e36c83c50dd6029c12f82af00c600ec3bc880b29f20e64054c3c5177a3c02053c16500761b641e281390dd21bac3348667073a3b6c02f811f31ba029c15a94f91dd203d407480f324161074b6a851502521de436c83c5101668f40549a3f245e185c73d4ee9878a00ec02f94f90db21bacc6e80a7056a3ba490597a185ca5e82774c6d90dd60f1415a87791016198c0739a3b1dd25ffc77e4edb827205941ce911100761de436c83c5101602a45d48a8681530f1437586d907ae0f2c76d8aa533e602a415a4edb8dd61e3c36c83c1031a3b6a7a1d7f11c0d3af67a18f390ae23af26ddce831d1a381c3ce8dbab493688472b4f459d063d1468d54f98dd61e3ca7c5a479ca208a46a65a4588963bcad21c15f2e725d9ad20c3fb18b9648eae599232ce968fe60b83c91b3568f65fe83c91b0168ee61883c91b6d68e6331866927ad68ded1a867109de3c22d1ace9909ea3d7209ccf3b027117862f083d907a23332d19c3c71b855b761ea83cb199902a601c86eb0f1e5b741e099f30152047ca345a2f9d2a3ce42788f40b3e70f2c1eb8bee9dd33a8c7868f49051230ec1e58bee9b771bfc6dd4ee59d223ba41428ee4b1bb19a4333806731b93b6e15a89eb13ce5e1a764c1751b353a9e7648ea7035e3b6ab06c78d0dd61e3c36c86690cce0ac40cc80a903225832c7dc25725655b6e035806705c53c063318c3b1a3a370c1e496db1e01601e61d83c91b8553e6bc383c09dff134ccf941398f021de409c87de9dfb3bfc3388f228947199433385bf09453bbe77e86711e2504e609c86e10db21d54a7c81390db20e4cc03802f1ddd601e09c86e10dd21e3436c8a5907aa1e6c3a9911129c217a43228b0715ba53cc30699af16d13bbe09c86e10db21d4c77780f5143953e609c87810dc21b643bc8ba9174a1d4c3aa89f70fbe3bbc07a94f8ac57199433496df2c555bc6b788ee4aeeb601c742570f8db263eab6dce85040230ea768c6690cce5dd274ecf671eb613c474e4e8f9d1e3b442788ece9e771b64b6d4139b44e04e433186d90ef20e541c9970f105e3cecd15c8091d093cee88885ef1e3a1ba436c9a2f1e1a3d9479d827d05b608047988cf705da5b042348cde9e7744442f78f1d1eca1ba436c9a3117522e9472b8c3b150e11a479d9a2b1c1168c678f94ab182e11a45fe5a2f8db219943bc9a2d8d5a20247455a2bad825b92cc3c2f3079e0c7abf8c82f1c115dd6b6a92b89e3b131cbba4eeb9e3a3bb477584391dd15e263318669053e4f5e12d821a874b1534bf84139b44e0e945ce81391b822e8437086e90f1e1b641869a272dc60e541cb91112f12198c7418ba1173a1ba436c8c39040217bc2f98e552eea3c142348e0727f214327a2c20118713a8613282f3088a10bccc390048273689c09c83a58726346a09cc6631d0668a41c18139059e19dc61c8f1f1d1a0c341d2970d2dc62e845ce86eb0cd2199c4ad80a91c0e00b47a2861b1cf205f495c43a582720b3c1c19a290cc63a0c1c9970f072e346c33b8c391e3e0e9233bc2f30f3e09941009005017a0c7a1d2c6631d06199474483a50d5e1ac468d893904be68a41cf8ba1173a1ba43c68e8d07da3a840ca818b0eee184c73c867727ae5ee678586711ec14f5e374878d0cc61b643338779098a131c289858f09093a8613e86631d061bfc179879f07062e6c5d08b9f173a1ba4334866727ae05bc0c796d51cf219dc75088051d863be406b8975029e4f8442383ad10a209bc04e467797422e7433b53d78cc63a0c37f879f17422e74374878d033a184c08a8e7927ae19de30d8e0709cf4fe4a9d43a59a36))))) (q (q (q (ReplayFast.packedGroup 6 0xcc36c818b1de6053cb0788af1e7600ba10dc21b1de616de09f83a18c96444210dcedf07423a6409f80c1151a5c1c13e821b1e46144612f969687433b7c28883a08ad701146dd856b1e2514462888f230b6e3c6c07e80c110b6046c18683192dc63c122dbc169027e03bc01c80c110e2054c0a38f5f1d9e1324a068e971e26097478281971e720a0cb044511827e00e407e80c110b6097c288811b02a6051c7af8ecf09923a5a288c6690cc6581c78283191e350e867798edf2c5a06a475941e3835a3d8a09fc1e31e4669140f18f23018221c409a8f1304862a341d08e99032e04fa1d0c09b043617ac052421b8cc619a413e82852c4e3c120f1c0c110e204d47898243151a078c759821b1d3201fc2888ef3013a09f4d1c83a11e0914460f18eb3036a3d3428881a91d9e5e4c76f421b84be03b410d82a505c5086e33486632c0e3c1409a8f13018221c442d8f390632582413e821b01123b7c07e811b029e687c779421b8dd21b64286983283c7030443881351e26090c42d804904363c140f18ef3029e16dc01c808728d203e440b8f390632046a40bc6e90db20a9478645b7826a3c4c06088710486086c0f18ef3151a3a642db827d2b7217aed1a8f608b6f039cc16421b8092097c0608a8d0cc619a401e96e30436581c186827d1d3258dcb8281471dbe5c4476741e3818221c409a8f131e0a078c74c83a187423ce4144960887433a640608871026a3c4c1218a8d03163b7c7b09a352e99078e0cb8f1903c63ce2121cf5d0cc619a407080d501b6037c7918eb31d323bcc0cb96071e323ce478281e384fa5822060c0c1026b096495940c19e260304767814724e601140198135019a210cb8080e901e65be209acf1301823b3c0a39273008a00cc09a8f2311623d8c0df81b31dbe3bcc0c5813f88823ce209ac0c10a223b3a060c13510ae057c09f88171e4603040f18e990bd63acc06280210275078e42b85b71e9a04fc40b8f2310c612a412f815f026a0e74789804510f200cc33186692c0e3c140f18243045a3d9434a8f5b098613047af8f5d02a60e8442145eb90ae16dc7a6813f102e3c8c43184a902be04d478980450066033c0a085eb1ebe054c76548638182097cd2140c18cca199c03980e701ea03b47598f5d1d32030428d8674902f205c06680d901a63d2240bcf13048a057c09a80450066218c42181531df63d7a09fc15f026a3c4c0228033027e3c8c12282bb1d6604ec01080c5019a03940748ef3029e5c04421413f8b6e3d3409a8423027e1e04370881e8b6f16dc21a8f228b6f0fbc3c086e10b6e208405345b7902e3d8c09fc25f02be04d47898045128e00cc1ce813f1eba0e842db8f5f02a612e4765d273108516de7ae85b71eb63d94b80869504921d1435c413f82be097c3c0953f01ea4444b9c85bb027d0e863c786630cd21de406f80db1de63a64b039402826b3c4c3c086e1026a0d9c7a68ecb0742053c0a98ef30c8e3d7a1d0c3671e9a0d1c43c80330cc619a490592731eca5ac47ba966103c63c1401e96e304ba086c1988d3f1e720e8475980d3019e584a1d0c04b0cca199cb888edf0742098434a8f5b0b8a129ab30d66101923acab09ce992c0e3c8a905d20b24e709247b2520b819a01144218863ad623d9209ac3471e26011443c886300661e043c787870cca1de4767814701f604d42cb85111e4609149058f63116201cc06696e724e6210c7598f5b05761234b0948b1ade222c4b7cceb3035e3bcab73c7810f1e1e1c332877900e6033407492732dce210ab78c8b11de6069ca888edea417165c33286670b42169c7af99c11eb522c632386491ebe3d7425c99608a2322c408a86e90f1a198c36c86670ef206bc0e481bb1de63d8c76f818b03123cec32386491e7214447b099791ebe15bcd1a88031bbd3dd60228249108536ee02280431e260dac76748b1a5163aca457ce7f2dfe12c407a94631eb50e361c68347069e0d249058ecf1e9a004c00d815d0836050421194f907c265f4172438d81e2091c33286672de23c140f18f651eea0e3445888af04fa21dc171822f00f236ea458c38d1162080ab78d789087a3ce2b73cf5d095a3d6ab58c4a91cfe12c4ae1c4a31eb548be3c787792f120cfcb814f75861a5c0c78283171ee9482e1a3834f2a9a3b3a7bac3131d7e065479c4f499d665be474c4f1b832e3ce278cc6e90db23c36286961e904f0fbc4134ecb9ec6209e4138817014d3a9676581a703523a92053c0a7344d3c2637486d90a1908ee332866904ae08ea765cecb03763aa2783c03b0cd2199c047810300593c06132994a91174f844454efb8bd20502777c7c10e5e1014bf64c5d98ba101c63740a7814e3ba677485ef22213ba63c087791e3a1f72773c07700f20e7275ecebd1de93b167b886951e313af677386951df539fe25b84bd1ebd16460b29a1a8ad7199433496ce8273199433384a0814f029c09c86e10db21d5412f856b2b861e043bc85910fb936ee34a867589423d6a2c8c665027219a436c80a70dc21d5412f823b0cea5e243a980f50f0254fc2c8866302da5ce4b9b8edd005e51a4777946317261a547ad86711e0d19d688880a702721e0437086e90f1a198c36c86690cce1de42ea816d0bde1d4c3aa880b29c254fc2a1864504be1834b9c97371dba00bc2f4802d17522cb45a58add160e) (ReplayFast.packedGroup 6 0x218c7d0965509821d4422991692366466c142867113a121e6020901d2caa21e48d380e9284121e68d9882710c63e8456684f5235d216e4318fa10122595438e8711236621e4260885b234e209c566487981221c5c388871d00824074b2a8453233621e48d380e90a8921e6048871123661c744318fa1104e13c45664863808258b480e485b898212fc8d384f123351a860b49746846b466c071c4bf08a50246020901d012203a48d380e31f42039c8b48071008a457cb2a8235286208f49ff81f30d42456415891b30eae0a1441389da846b010480e809100e201cc022915f2caa3b6411a80411a92407211ac2350472506404980ca8123010480e804522be595476c8090904f209c3a491688123031401280230122024ca0c98a10941209e020901d008a457cb2a8ed91dae209c39f804522be010480e825701ce0b9cb2a871d0e8a50848d34827aa161a84bc2481788060fd46374675aa8212922f5c7012d0d16de2db93870a364dfa2dbc5230a3e4dea2b5ccd50c32334210dc0390cd2199c10d45118dd21b6428a43af8f7a0bd41d74139809604e2251c1d70cad119eaba841e8743011c0228f14871b3dc427a8ea2867f0904959846685bb1d14b7240059dd2001214ac1472cb5090e0c3858e83c70f44402415d8a9215ea09fccbf19d20f445e040c19eee3da42d38ed280fb01f47b7851b1ed5021e0ae95e280fb147c2918f66800b001475f80871dbe01f40c38ef280fb03047b1807d036e3aca060c0871dbe01f475982430c8e5cb477981af1d9d021e03e8eb30486021c32381a91de5021e03e8eb303863d8a03ec07d1d9e01240028ebf1e0e04fa03ec1e31eba01240028ebf04863d8401d8101018251a47b1807d010e3a64d1a80db013e215447a97351eb6130c25141e38092001475f8f071dbe090c325864503c63bca09fcedf027e069c7794243827e3bcc1218edf071a0a52121c13f1de6001475f818f04850a5632b813f9ec2001475f86e90f1a1bac3c786d90326061c0ca86130a2a3b7c79c970f078204fcd1a88031bea05d46bf413f8f021b8409f86491e9a207c210424388863ce211dc04b009e173a10dc0492b1d04e6080946881830404b904009951a5c12002c00501823cd408a824f04963c8c9178f04800b086c7ae80c11e6a05440028ecf01f604e474c829502362174004887501c2090c7918f132c5608ea14ac0c11e6a198c334830d062e0c547828f390556087a09cc0051d9e03ec10d8f5d01823cd40a8811501b6002408d8317067e3c12004c04301823cd40a8803310ba5c04a51400584363d740608f3502a200cc0258511027221742b580051d6601044218a8d00123c1418b829502363b7c07c82dd0cd2199c01c99e88013086c7ae856b006614440608f3502a20014759804110862a3409c885d009619a4333803d00120c3408d80f901fa00b476f808905bb3a642f5975e8013030408a922f1e46010479a81510066198c334942d043e3c4c7b2827d05b9001610d8f5d0ad604e442e85110096030479a81510066198c33485b71e460014782803d2e223b7c07e811b061a0c54a16821f1e723c4c7b2827d05563dd474c8a8d0741001609c885d0b6e3c8c10d8f5d0ad6144402580c11e6a05440198317052a046c76f800500125c44421803910e23a6414282028b6f030479a8115245e3c1414a95131dbd15ae06680d501b63d2209cc21b1eba21d409c80e104863c8cc7d8f128273086c7ae851101823cd40a8803329460114789813900f24aca09cc03304363d7428880c11e6a0544a51804702723d6a288c4a9097212b4ae18f5e867f48bc2238f228437030408a878f0ef2086c1a0922f0b6e3c8a10dc33f1dbe086c779838d835252d4759421b81823cd40a886650cd2086c1c696df1e25086e2b58f05067e3b7c07e80c11e6a054410d811b10ba214c79185111d320a141d045119e46030479a81970a2116de2238f348ad70cfc76f80fd01823cd40a8821b0236217442981150cc619a4917821f1e4609f41d08e990556144621c8f388743020406c809c84370cfc76f80c11e6a0e840a881150066198c33286690cce0c5c18a8f051e7248bc10e821f05563c8c03c8f6504fa3a6406c97050436214219fc0c11e6a1444779833f062a062c79c433f81820454374878d0f1e1b6433486670ef215ac74c833f1e0a0d042db8f392e1a0a244d989b12daa3d842c98515178e2f0c30b8bbe867f1444779856b0182045437586630db219a4917833f043e062c159433f81821e3c08a8779067e16de28888168ad714440c48ef28a2303042248f348743094c7b2421bac9619d20a2c6450c1903062db8ef30182112c791413f8f021b8432488271ec5030610d80c110b6198c334813f1d3200e4044960703223c1479c831903123bcc0a7811b01f203eca34804b1d9d04fe2b580c1151a0514759807f013a09f4288813e828b15ac0a2813f0436030442d8049011e0e84779814f2c6e046c13e80f92db651a242bc64b0fb915ae09f80f50436033c2b5414584360c34b718f0506323ce40a280d7102f062c7794145827e03d410d80c1151a051404e807f0ad754447594145861a5b8c782813f1eca09342b5803304fa0804054873f102e05140b68e7f2c1d205e18696e31e0a0c6479c813f04be09f4054873f04023d94126821b0ad6)) (q (ReplayFast.packedGroup 6 0x5e276802e802713b450982d70e7e019c03582eb09da00440638b7709da29bc03580152862284c5908ba530ae2e243568229255900462768067002200f4035805d0d0a031403482eb0026284c5cb8aff15a63c542db82d716ee225c4f0401380ba01a4009882f1595004e02e85b7002620bc4ec401380ba01b44178f1500ce01ac02e82eb002203143428013002a005c01e9a0d16e2687444bc201017e41322dbc06700d601741758039007a1c74afb82b089f31b5c410431b8f360f3cca0406980ba01a457c84ed105e2bfa036c82f141901a6034805d141a13b44178a1280d30174276806900da276441789e080db0c6c033805d00d601a4173806d09ca15144d88011018a005c01f82632a8212842db84f9017e00e401e8f8720a20a1483644f98e12133c342805d09da14bc2778b9717061fa43cd83d928f6201218dc069063626c4342805d09da14bc5cb89d90f360f6431f863d167a66bc5ad431b8c4a02fc033805d00d601a41738735099e01b427285450022031434284ed007600e401e803f21423e1c8289001137a41b429384f9050a0c6418d88e32b522782034c735099e019c036805d09ca151400880c50d0a13b401d8039007a00fc0358897017e42847c39051200226f427c8319062e0c6c83d80690c4a149c471883b100a0bac83682d7172d01a64d880690fa226cc40f406980d201ac1ce49b38dae26ca44bc0bf112e0174276852f172e1c14342879b0fd21cd40088067018a00fc4e28a9505e60f3c13495c7329622e42778eb13169225e297805d09da2e5c39a89b107de02fca6788971706189431f863d167a2d6c248861b2965225e033806d00ba13942a289b10022031401c8017007e225c25085b709e23e2428c8f84938b019c02e806b05d60f84c2249bd807200fc85084f71f0d26c659084ed174a01744178b9c935b06d40e391408d0b017452384ed105e293202ecb2100ba295439c84ed149a1a1451e87972f5200bc312870f0e22289c4d883d732fa2a3c5188cb7146d01762768b21007e4af402e8ba514262ddc11b879f005e1c444f098eb2f9a08041e98a9b1106106444e962514dd01762768b2100ba26b45948a5d164201ac034806700da00fc95e8edd09da3bcc4f38711005d26b63cd803f257a13b411b802f07de1bd438889bd135a281458989cf07aa1874131880512fa50eca5d8af0935b26f4276802f0e2227144fd8ef313592716276802f0e225ea431282370e720f544f989c51e0a2a3c4e549f387aa1e6cc7597cd04023bcc53f888308322274b128a5e937b13b4017870f046e1e6c01f92bd137a27cc55f83d531d65f341008a791106106444e9625145129767808ad8945313b47808a5c911759d4100888a940309ec3e5823706ca1f7a4d9c067007200f403586e70e723c4a163c269058d216e3cf95b489db445c27646a5845267e22dbc5b72142429428c909e89db216ca55805d1642019c00b806d09da2ca45578b1b0f8a1a945708545162e128429786ad2a524e542488b0a89db2c844d98a19173a1ca442d94ab15b21c0402e8f350f46019c01c803f00d62024406871b078a279c173826305a64b947e58f2509da2b04c908a549367216ca55805d0f46004c00b806b327a1f143ee95290baa15945148625155226cc4f9896d14012aa6554896d15d526ce036993d0f8a1a9403394ab0a8a216c01f873515662ae45ad8b5508d226ca352c01700da1cecaa0863f093e1a92559c54b0f8a64f442d94ab00ba1e8c009801700d61f74a9485d50aca28a4312896d15962acc6518ac694531f14a1a87a30fe2207cac886d70dc2202cb9e8793065228a242dd4ab00ba216c590806900ce01ac0368edd140a2c4c55f993d169e2bc488b8b711e7314bc6634f3596422b642348b289e47185cb484b2196424f64c90885b105a5df47ac83e50e1a28345b88a47152a63ac4ec4ed98e062b02590c82b142620b45cb802f0e22278416896db0e1e2b4c76c8401102600f401f805d164211a493e92db0402293454580c708393c6e27a92e29e3315cc9414f15807a00fcc434f1385d60ac2786c73731791a16385803d007e1a124dec70f0e2226f2783c2f11d953c1630c87990e0a50fc2d84ef388d218747794f018e1e00ba77dc7a3078a2032779d57929fa4f02774c79d30953b7e3cb8cb69db300fc5bb92bd172d0a5602182949daf1f1c3ee4ed3862215ea430c04310c13b3eb7093c09d97196c7a54ebf8e0a549a759c1c30376454a751d049037e402274cd201063248922c9c7910b253a5e8dc95f9228d39fe90492650ce249326ddd6d90c0532fe928987121bd2f1e38e82b0966b2cd49364bbf892251225a4c7071e012b9e2f78acd8f4e1f72560c65b129e21fc80249db8f3a536a4e8d5cb079a64ba4d9c52f271121e617987a10c3a1c1443c49818fae1ea417c986c91631874c8448af88d24f0243cc3cf29720ea2431d8a9130225d4ade485b8f566382413c44d2a1257ba283c6370c722b9a229c6310c722bb211ad75f0a362d22048c0450082457c80e809110c63e8442d82350e1e1c5499a91592366114c8b4828513b627444138671234e141c8cd445381ce644211ac0912caa21e4385823508a6469c022915f10b6024443c870b266a45644318fa109e22b0433891b288a701148af885b012221e4385933522b2) (q (ReplayFast.packedGroup 6 0x4e262a59888a66b0c9405e8292a5b723e444e98890ee20c92939c3cb006a00cc3cd972505e65bca5c7d4fd19792bd657a882f17012bd657a89a125b62e3c1e2880324e64e0499a8ac4a70300c401b9834a4e74b6c46d892724e54cd61ea83d7079628fc4e98d9504c12e3e96d933510562e3c39c8a8f16a6186ccc68ac4a5b7268437f92daa66b4cd44be950524e732f45b589a124e54cd64d0882925b72dac939cbe910562e3a938c7990c32152cc4488fb11ba00c401b87052bd532f601a80370f2e19fa147c031006a0a3a537c3d5079632f21a2c15f068921d6b04831910ea217453741398f7e1244396862709a61534a0f85248023004409c523b802253ba917c0112f0d489600894f8a4170044b064ed180223b42900c0113401469e008946297d300445f45197802266fa8c2c011312536560088d9492e300444b85159802258ba093c011024d428600899529f8300447e0507b80226192828c0113131413600898169f9700449fc4fc580225f826a9c0111aa53e7e00894ec9f330044a694f8580225b1217fc01105fd3dde00894e69eeb0044b5645e78022179a7b8c0112b2d3dae008923a9ed300448c24f67802251b2582c011160928760088a1c950f0044543477f80221dfa3bbc0110eed3d960088fc49ec700449d84f61802251ba2e8c0110ba13d7e008940c9ebb00449fd402d802200b203dc01100f5259e39989669ea3061c7a84f1b9eba3c6c97784f125c93c6e27b8f1a9ebb3f3c7e684ef1f953d6e2788f9e9ea31ea47a897a90f8a191c3ee4f518316576c2114f4d9cf63a14ce28e569e9702fc5804f4984523c5279ac7390845025e04b84e29e631e34cb680049e4b0044a7c8ae090531e5c4144f15b3f23c4ea3599629e03556c3f24efd8cb61e7c17889629dbb22b41ad4eb98f1a1e0c3c4877b2fdd156600883db29f20bec3fb87a9025215643da858f0fb21e4a758c5610ab6129a750c73b04713a6e03c85092e56084c24346c38fd21b0a1d2c72d0749356e3f694f099471044ad1431b85e60c6a5d2c2fb24e12e761e48ea0972f189ca594b91879e67fa5c4c40b276d2e0e20593f096ef00d47a84b718e025e0a5adc799339109fe362827e96ab009ccf149678f76259a5a7c7ed315d2cf63cd9942844f1e6411349c58a5e27124e8c26513a119de1e6867696531e6ccc342dd8a5a0b720f1c70703c52c8639899e496371e74ae44b178e5a54ba589c70131e92c2e380983095ff18aca4f4405880a64ea550c3cd15412be638098208aff15fcb914af18f525012537c14714dd208e3e7882289ab153c26a43918f520e42575c7a92a9d2b863d48d5a95b31ea4b8f4ad38f5259c2320c7a92cf10cf63d4833c86871ea41a145e58aa61792048c0430121174e32085d2891718d42454acb8fda5672563c40b30b92b063d4981e957f1fb4bf14ab98f52500a559c2f332d52abe3f498b49553105ccaa4aa18f3e64a254dc6fd2d291d063f68740952b6234c3a4a8b87ce5c22376c6e90dd929fe2a0964094f31ea4b4c457f8ef615fa53ac6fb30f529be07d811a8ab30044bea83db0f5204a40bf93dd04161742056c01108fa15642e8946f015a1452533c54d0b5e569452fcfbb120d29761c08379021a5f9a52ac01103065ab4bf946d18da61b443f6854b29e26492526d1f5216606ec8d54a478352406a51ec1b5038e453251bc7750ef6173a518cfb524c213c492845e5809e012c2f287c90b9d14c626785310172149a514cf9909ea465a513c1b503624072506ca0d0cad2866975925d088a4c62509cd332d765a6c62c94290982130c28781890c9d28360c9858c8b8f16c4b4493cc86831ea41a0413b82be5c64b1a813b0282171cb2e4a0585f21f5cae6422d808a20e411649fb8dee1be46b2433584ba0cd4b5a965693e712cc01b80df02aa210a4f3c58702ce04ac3d49657098e1f642ec8457065927861ca9622927b2e5438d89d68d331a6449e852484871554121973a93b34d9484d851b26d9273e3d3858e939712cc25d9380938b133c3938524857b0af415d92c4937b41c482f82b9213526ce3e487a7336926c637e826305a60a3244bce4b31d63242342c79f079a09944e88e9b085a648a2dbc265079263ba2bec71d04ea02b4158457782be54f47ef434586ce0d143d48fde89db00d4af844e78f961642063c57d0ec615da036c91727c24fba035c01109cd019e008806680d30044a624067a9ce1f7a02ec70b2f3500feb6f837c807b004402594fa80734db47ee84f126bd00563cc8619287e6002009c6d70dce0ad2008c011002600fc0364011807e00440638013105e00543e28039083600f44ec88211366005201ec0150072004c00883d705a220bc01e803f018e299c1638b830836533a01fc011018e00e420d8237002900f6009882f002a00e40088a95018e00ee20d8236802b2c8450c803b13ce0b4400a403b8022005416783e73089005600880c7002600e45908aa10796286400a806b286229d4163882f172209ec5ce40399516004200bc3ff2ef5004e00887a9007600f475c84ed1536004c01c803d002e0f141e482ad13c1005e00b84ed153600fc537806b002a50c45098b21174a0b1cc2b8b88802f13b450982d705a22e5c00b89e0807f031c008401389da004401f96db2a5a004c5cb80178e22005a017cefd1e61) (ReplayFast.packedGroup 6 0x9941f28a928e3300dc9e08a450fba1f941999536851700c401a82db0516220c443892711be0c9c49743dfa95600c401a8ac91df60b6c14593e911062af449383268647445ca5583df15920b6c77d94ab006200d401b828b1106249c19193e915790f7e0188035006e1c2438c86172bd6236c47088f911124e243d0977d078a0a2c14982db04ca2a4c1ef8a448e335df40188035078a268438c95b1126e222414582db16b2268c4b88a928e333d649f48b4d16de669438c49a1878a1c24018803504ca0a4c4418887124e237cad893e916de24be27e8aee9257266481a8be90f6e1f2c5538ad714b624061fe93de851f17bc2f4828f1612240488b8b18920324049f48b1092030c9c496892b2f4a2b7a147c5e90baa52ac01a803700660a3c3ce87030cfe24d446f88fd0af215245589117167613f4572428fa7d217a42ea8b33222e2dbc1478719905a2dea147d4ab157a64f45a68aef0a5e04e2093c31d134a049c2ea85ef0bd22c7c5a087bf051e2e5438c89df12022dd45f48afd17461244319944912122634afe8a10920317bc58f8035006e1e74381867f299224ba38cc31d0bd22d043df85f3134a1c4457e84a50922284433e8a8705be1d543ad99570e7214b43228ad11746133c319840111d24bac15d8f148cfb150c170875a851f17bc2f485d5051e277c2f48b410bde2c7c2ea831d0e32236c57e831d0bd22d043df85ef163e175424884fd15a2268449788f7120219f24d0cb1f134a1e743d08b751f0a292a38cc549006e00cc49388f9064615e45ba87a12afe292a147cb1f16820c743df8afd09220a3c44194cb0cfb18d4a24428f8dfa0a3c50843278dee1c62191c79d2cd5049e18e8afd024e19f45a0832714da2d7c58f89a1113e262c1918a0514962e8c3d48a9893431efc4d04b5f8eba2e045d14a998f8a1f72502c3fd32c52686a5f945904522842191c03500660e1417887a106450c9e57e831d024e19f45a087cb206a56fc52587cb0f7e2694018803500662dd4356879f172a2b9c3f28b1f07060e5c1ca8f9f134228145688b0b2b622d7c49b8d7b11462e8c193842b32c52816a4e8ba3142218ccafe49a1963e2dd401a8037134119f618e8afd0e5a00d401b87c90cfa2e54cbe903515ce24fc5d18b75163e1ea43dc8a4b080618e440c89a193165414ad893c115a236244ef467d863a1ab45ba867b8f4a24fa27ec031006e133c37d852f09f9049e57e831d006a00dc0938b950cfa2dd437b867b125a24ac7ca8b41134229b454c93068cfb0c7457e87a5024e2e543ee87c5260d049e4d2812716ea1e945f49035127e2e8c3e58b4114da3e541fe8f12824f049c496892b1f2a28145a041278fca269401a80370cf619f438087030f2a1e7c3ce8ad113be1f745258b1f32ae1e0c1cc82e1024d28165028a6d170e262cac58ba332fa3d245ca4a058e5a00dc002803515322e8c3dc84030c7220644c595050cf619f437b879f0f3a2e545258b1f0db6281254cca9932fa2e5254cc72d2b7e284452582d7017e4524ac8841915325c9445c943b2b5e582a8a4c63f22913d267a48a10a60f20b45d15149968218f458b8b5e9e930fec16b958c947f18dc0999487147d2e1ea5f89a09703104c5084b6b8c7a2a3c5a9c6e5260d2c56082980a95eb124431a90ac86a3532c2a4835131952b161c187e486a30d442d7441388263d22531c7c930d528fe31b93ea93a700c401b84d10c3614024d0c8b3142124be01b80330baa17a42bc8549168120463ce892e8f5f18649c447ab806a00cc1e7992c8e3300d401b86ad0cf50c7638c8a3f10220c7238ccaf5170e1eac3d7431d95ea2e1c38c8b530f564fb45b589a112e2098401a803700660bcc1e3831d113e54149e093dd13a61bdcbd58b8090232bd45c38383070a298c3e594348e332bd45c3871910222c5430b94ab1589204657a8b8727ca1eae57a8b870f560fa451f47ab95ea2e1c3d5879f10211eae1e28af5170e00d401987ab064a0bcc1f282608f572bd45c3889f2a0a1eac408d3e916d51eae57a8b87006e4f041f589d28e332bd45c38035006e00cc3d58261272a28fc1798811158a4ec45b5879f0e322c54cd4914913a60f14c9593c08e334e5451f93b116d61e7c57a8b8710222b1438c87ab04c20bcc01a80330a96622447f88a3064a0f1440753b195ea2e1c4088ac50f5609849ca8a3f05e600d401993ed078a3f8423e8b150a961e84c44987d06493f86018803700663f840cc911a90231eac1309395147e0bcc57a8b87006200dc26893b10a02236c49388f9113a4edc9ee8b6b0e2620443d094cd1629204657a8b87006a00ccc448325162a0f1440853dd806a00dc3cf867ea76f00c401b84d12762140446d889d124e1eac1309395147e0bcc57a8b87006a00cc3b1867f064a2dac1e293eca7632bd45c386f50e021c245b596d713a54e5657a8b8707d24e523d5d3b115ea2e1c3d599a904e60f94018803700664edc56280b32f6e3e447f0971d2c514ede57a8b870f5666a458a83e5006200d458593ed16d51eae57a8b8707ca00c401b89d3276228fc9db8b150a961e84c4488fb2a0a23749e08b6b0f5652bc56284d10e1214029dbcaf5170e00c401b881122924fb437a8ac516d61344280968527814ec657a8b8707ca4e5657a8b8731fa2b14018803527da66b45b58b0b1629)))) (q (q (ReplayFast.packedGroup 6 0x9c4bbc492b88ae120a083d74b0c26041c095492984be097415649138e1a1ce43a9490d8cba124490a46cb8a5a1932363c6cb0d8e649a468d74f09e2234247fc6630f4a1e4a470d5cf12d9236e38b979a91470be419e48a1881a57ea443c25b067921f6b9989868fcf1f1c3d9c7a50fbd1ebe3d18feb2d1e629c3ee8069899201a22d4c7c71e1a12243ee85d50b511eae39599f68e331c343a9447b84aa6252045c08b016908ce119943287bf17bc191cae70f06555a10bc3db2faa09cc17d87b30e2e085c0c682b4863b1e7c1008b9d0cee2acc21999031131049e3f699848003049c000831d105e11ec1918b6f0dfe1e5c65e893511fa1ebc58c875d10562e6a191c31d105e11ec191853d32ae5384a4e86e52ca254ec058982d0fca17bc4158b2713ca0f5c1ef432386462af437f8797197a24d447e87af155a1d7438c447b864611ec1eb83d50f5601743f389bb2afe28923f3c53d32ae5384b28825b054263ca3d5c9a31592275c7c28a4488f70c8c23d471990562b5a23dc7a508f61c643f3887d0f5611e444347ab80622c643cc861907be4e244eb88ff1f0a02cc4518a451fb61eac1f08a92910f63a4cab87770fc921f6031806113360f7c81a89950fca1f2cabf839c8fcf17542f4887d0a7a01743f3949d135121f601b803316322cec30c80c711ee245cc618af68fcf17cc2fa853d32ae538412d9651016201ea38ccaad1592266430c854b07be017449589bb0cfa084c543447b8bde52f45648999257a017481a80510fca11eca9b825d28351a76506850e8af31e9c2f784938f8a1f82191c65d105e1c144e988db124e32f446c891724e2186c19183d707aa124c38c8579287252a431286290d391c665888a2d2afe270a2bcc5ef1476014495e903508f626cc3f29537133a28bc1cc941a89272c644d18b6f148a45644eb43238e0a274c46d8927197a23744be88d9122e49c4268861b100a1d8c3cd882b0c02189434e943909260c8c2bc87c5284a6474505449389262c6234ecb030f8a509457b4579806e001419187c5284a2cec5228a930aa62b82191cb4733722dea02ac0ef0a89014e26285448007660c327400180021e9c2f78127063a014ca3993b90bde59b4001863d00aa20ac52942438fca1f2c115c25d07390156001863d00aa49cc4158a1680071e9c2f7800280ab17bc2aa89cf14c65cfc3d38037000a00c44d4882b153e2d1c5818d532ba212440cc8a7302663e6a029c75d00a501462a18d688007090c9f14001824e24f418e81270fce000400183c507ae0f2c0288997105626fc6a9990d132901463cc899f150a28d44e48d95156e1c14028805390562d92028c037000a00cc3e28ae915c24e042a3894080071e6418e80370066000c028897b12ea23e49f080c7311205742ea8547139a20ac0298a352b7e29847c189fe80a7221c19193b914c62ac434e8ae480a3000c3cc88292a3a2014417882b0e0a01444d284db0af226d2028c99f146a2d344e48f85156d000e3cc87e90cba00dc019839f00061efc2a4815d11ee23e4465897b05de20a4a8e8805105e20ac382892f0e322ada001c799000625ec47c98890a8e01444cf8b2f146a1f241ee8f2480a3623cc838a2e80071e64402882f10561c141158183311e2694c218b4680031e64028805500a600d401b803307aa284445b897b1052201441786c512e20c9444f88a1297e23f4063988902ba177c3b48913121a21f449488d30d76000c00089cd13be08ae4708b2e80030f54000805324e6513c11549718f320f54508897b100a1c14415882f2af20bbc17982f1134225c44e64a11806a00cc96d48e1905e20ac47049df87aa1e640c1988f15ca1a74558984310562d1a4e6ca85150217a4531969b2ea20c8a4d0c3d50f321fa432e8035006e00cc3df854902ba557447b88f9119625ec1779579100a20bc415870512e22a145498a91153d25c64978a6116b225ac5b2492f934a060cc87984313c91f9e40187e7161e187455b882f10562d64cc68b648fcf0c744d089cd0fce20ac417892e8fcf20ac3fd8579ad36197441787e70a7a63545488b27168e27942a4826530ee29cc3e58707006200d401b80330526220c49388f9197a15e44b88b7a8fcf5a6c4d18b9b1676480431e802315ee284c06584910c6a1f9c50549cd905626fe54f87c51af620bc54949b58df21c1c5499491136926860c189a1133618744cc9843135320ac4d449a18306354c7b1882f10562684497c9a50c3a24ba4d2cad715222b224d0c183311e0c7401b80050066550cc218eb1168e2e6c581853d0e1e502c24880ab2ca2285c0658199017e3ffa4cbc9971aa6287a4b8c5d5206924f6587882f105624be58c8a91164d1a76382938128ce2012249c99b0e0a4e0446d8927197a2c444158be9164d000e00180550d361a74396849291c32d64cbe8b64910f5a6ccc98b468e3327245a68a352aa22a1227ec6ff171e20a21efc7990c324e24aa2951c864700dc7f0933a851f1244d01428b87aa2012093c31d024e0a2c19194ab006200d47ac871b0e1a1c4c49e89bb139a2c2c4e4993d051d0c9e340954686470a2c19193d913850c8ea55977f299a4fa438d893d139a26ec193893511be13f44df428f905a2792145cefb222e0c8c1ef8709051e1e8c018803527d20a2c58c8b6f27ca1c6449b88890526) (q (ReplayFast.packedGroup 6 0x3cc68259155038e49224e5c4ad1395092e7e8824b04a64a8a235d25721b649348a6846b24c12b263bc8f3086970d2c1a9920e94e72b2453945938efa164a807c027030930ae6159042a00305240aa917092af06440c689569fff40a40d791349fc306dc8034a3da03228f48c54e9780863f82539ce9714e640840e3912e9d330d2489f49579d32255a7fdc1a7036206cc8f54bd9829e2f627f8d14d21b648d4904887524253b2e7f88eca9fe719a43c94ff1896612ec974430b861606127f7c17f00593fa607d84f708d53f86023804522b53f46944824d264d3c960218f2493af275c9024fcd809a095c03d4e999d320c5418b920292af255c869831321a10a7e14f82e49f5341e40d8900e9f43010480d4f9b854a0b927c3c54d2ddd3df690e91d1034e45927a4cf49239e071c8984f49838206ec8b14eb38ce211b25baceb316e93c9602090089e2705440a78147228527ce0d781b513e645ba516c04914593b3eb9b80b49d974bcc25b92e29d733ecc3a28fb89d673acc0d481a71fdd3ace85f81bb1fe52b265398ac9036a06c48034c8381b6320a758c74522d53a8e0dd91648677096c12f833a9ad341b43a29074997b3f443a28fcc9907033c8004c319862035c06f8fcc98633ea406d921c983730c465e8c82981f306c6074c239846410a65ec0db01aa3df2641cfb3019e410a618c0d701be03447c34c2fa59e10bc96e4c2da0861d1482549a98f9626a2615d14d0392498a611ca3d2481306e0d781b320e5303e80681b722d1300e39f82e497cf436c3a290e297b305540a490c0961f48743a2922296072c3c5818fee9793096c12f83408a1314240294bb3a06e45040e49220973b609ca384b9581e2594a5c7c82f105a2ea25c3c1dd03be01ea5c0c2db05ae2ec25bdc441240d2cbe0a78b2e96eb3fc486681af21791c7e38f808a96df40b45b2c1af22712d1e0268b4696bf010480b4b59a38e45540dd904a969b06dc0d791b2968f0bfc01681ed06852cee0db81af21952cce0d78fa0965f054c0a3914e962305240ab90c6961f06bc0da90c4852b412c069829496130b6c16b89ae960706c47fd4afd8e963fa214ad0e3052a455257bc7172a0d2bbea7f8344849f093c5778251048a4ad2577c24f254a092496a424f848e094c12792ac95d30c5418c928693e701047cb91872326462c03f82532e9e2a344f945c38b863ae2572d2d3263e1d249944a3f8f7628fa56fc417082a314a568c4d130992b2689991b9035e409a539ca73038206ac0de900894e73a5c0d481a7202523460058a73034e06b480e400b801629cc751400ba04244bc0e491c4800f48642b880070016234255ec4f509e2428a55bd5e50f8a1e8c40486d70c8e207a558c26507922d0c420c84115352656134899491af08a431a849111ad2ab62a6953328712a9e3d291968f5f1f1c3d743af82ea0eba54cc54d0c56180a495c6f10dce18f4cd148d7817e1cd4a5897e911521b4c9704855809248ea255c4c70fb21f6c19c87930b0a24aa0f7c1ef0431125601996fc88d7051c235444f8b460534023803101b65d92050c4ab089e146c050849511ae2152549d65d2d5d2a162d180fb2c612a063d39681139d29ce0d48eb294db408c8da81af226125ce100900512e656c2530d29926160c5c88a4a5b8a921f0cac249038922258c4819448948b5e2cb55430b80460c2a51dc12d12aa069c0d79030946b493427b8fb2945f511c36e974a945b039c03d430b80420c2a512c4892a95254e2da837c82bb15244a9815c943f1e749ed982291170bcc1e6888a942f1ca439387231905284e3ce87a11a21284605f88e893bf0f344ef493390b624cc9e04a0d941a1d2c3a391f2941b47443a291d494171d1c97849ff89222e5a44bccf7182e225c6cd43578f7a0d5a4efc2f3324659d445c88b70fca541444e83831d9d114e2298e1a93af4924338923c93a7489c902831721ad273689e81af2065031e234893511fa031a4e4c671096e583a4e1d28d25fe0c5c87f49bf83063d8c1e142cb859630c4415882d185e445c61649bb844649fa4dac0cb0192008c0389430933f1534bb742cb933e18fc31e8c1b0596308a4d4c7a907261f7a4d0c4192c85267eaa08c2b10265ea4ac88c2d17660fbc60189a105ae26a45f3841917b202fc3e08229058a223c3ae945f181e51644cf8c1a93530b5c5c48c23327a20bc61742cb98062ecc05f87350a9a134c31789a9123a246c490943b1f76229c434852b0912124461587cd0e761aac11189b517b2104409987c305960b124dac73b2ede57545f349a98a9a300c269862f0c1205bc0ba8be72ba6300c3178bb3017e2f6409987c314ce12242489515185526963cc991a934326845f383cb078e30bcc908bc893430f1498a8bb317b220bc617993d184655044d08c2b18361f0411497f91805267e6188bb31806267c61189a117ce268e2a5976e934318fcaa08c2b18062ecccbe8c2d34462f64172862f04520b5c95585e91e01267ea0e8c308bcf179caab499dacfe24724cdc06f073926661fd82f10fda15340998963132f2294af0468585e61a12117c16f045d25164a29430932b1ca44a7494584b21f7a469c46929b256c2117c80d101e1df4afa400d8d2a1ae44a288d310ee1254006822e8bcf0f742f3497185e63b2a4a0c4891e1924f6cb9858e925f) (ReplayFast.packedGroup 6 0x3dc14f82a70cb25c0419f80a103b2016c4a5882f16b23a3c74e81af1d6a5c041c68437346e3b1435b426b8d0e2bdc19883ec80735454000863d0f8a1fccbe486d70dc23d64a83963d2a4a60fc47a8c1b0f260ce4194830b068e0d844178f0f2b5e2d6401c826b03b210dc9b19297258221149b8443789de13d43a28fe4876b029432381a50c8e19140aa952518361f6c3e287f30e7e0ecc1da94cf2f92130c370879312920f841728b0f15fa3a9c21b844b22ee4b72135cf310e8a308a052c64716de069405286d71eb21f1413583ed13a71ea43ef426b8bde1914052965102aa18f45b78fd1309e191c0d295250e76130c40e86d70f8a5cb413e8c1b1eb2052c39f87df0efa0dec135829f27fa41b47fe89d3089227cc7d449d3a75a274c5bb920484d7306c1354b6f8c8e06940aa87c50c8e191405295250e76130cb28881d0be617bc60d873f0fbe1e9424383e105ca09ae5878afd185e3a9c8bb40e185ca3c6a052c647034a055431e97c907663f4432285ef27661e94c0d850f012e3e3cba087a30f521de4323972d02961fcc1f6827d054e2dbc0708b0f15fa02944288ea71d2e0134a928b5f01ee09ac1208a869d4f112c7654b6fa27e3c6a5acd0ef1ba231ec6fa99dd1afd23d6305984691af5f642b245358822235a173d63d1dc60b7214cc443240d055614c863d0c8e1914753909f10361fcc2f785f302aa58b478e91a9216105568df800109865cfc5b78a3b16be17bc3f98f1d0be6139439f91a92162066405980b123660b9c3ef824115b2272c5ac80df02aa1d1402d88f50886453c29a4b598e8a2d628dfc5ef1e3a17cc0b390018fe6545424f802908b604ac3d4919e82ab05543a29000a163143c0d08483216200a4c0551bb88ae15928d9c5ef0fb65d541968b150aca0e6400f8a86a3531e9438a979b020a595c3ef509f9d4e5cfc84f8298a32f30b492f851b24c9458eb9f8a72a13f191432397c9213e5942753c5f50be60a64a5585ef0f8a191432387f322c65c84ab197190052042c47f84831e12190475351638532465c39f80b305ca191c3229163232f191c0ce51398e8a4a02361c7990d853a9eb9f95632ba63a8a752cea51d4d3a8e751819e9efb1c741594ea3833a02cc1f64cbd8e3a09c41584b658dae65da51dca3b197a06a45b24cbda05a069c80c49bd937a44e481681c723c926f665e89bd203132f60e081bb23151c7e8cb8ea285330a643238645033e0684b9f962d1efa1cfc31e8647053206842f786452efa067cb9f962d16de03b42fa85f30f8a1fcc3a28a73197a2074a2a80631dc61ea43d2812b0e3e46ec14d519f8fbe041419651778e8a1d2c97492ed22ee41d2832d065239a06ec8b04f7d9476110c7be51978e8e06ec8d45195888610f490b519381da51540318066a2e3019c03182ea9efb45f484481bb23b92b1e2a68ac69dc703b40334eb18e963ac265ecea51dc52bf665e874715f93b863a391a885331cfc7be829907ce0b9214cd1710fe6059c7be85ef2e7e1914323863d025600848dd943d2326207439f972905ca0a643798ea51dc21d14771519382ce17bc0958021287a29ca836c82f2ff93df632291712e7e17bc323906d1efa44fe2258b0ea0db1f14858973f02ce04ac01080cb20d942c63d483330fbd3ffe858913e92ef25dc7ff81a9034e40528b8c6470e7e45c47cd819ca2ef13c411a51718c8a191c0ce962d22e22c3c50681a9208545c632286470e9649da8b1d62d16df41b45b7514da5524ffc94150b18e964532750c2d705912dbe51d8ea116dd41b63a58a6ca08741b43a390b09d43410c750514d8e8a4bea89fd2ef0e8e4e7a862d29d218a448a821c1a9034e1d2c80c4a6d94da3a8675081a9034e4032750d03703764502073c0e700cd291e8b3980f23a528ee8a69043037646fa4aacea11476291c4aa49bd837a425a15ec2bd137a44fc96f42ddadca0b743a38f28a2b310dc22492cc961f50245875155a3f2069c8d750bba2a2071c8234b4d969a42ec80f50d1811202d278ecf1d1e111376287802509ba546a617d6a921a230ba848d35723c2070c848514fa122146c9a251498086467a89fc2c1255144c617f951682b704040ad4cc18796330284fd62d14e53c4e2568f132eb606bc84f4b5f80862d7a85dc1b321753a5e1278e97108d3a8651d913a91235f7c7e8442f885e4e7a219c433261507b60f68ea0854f0a9c448442982c244c215ec2bd1379109e21492292482109c91a5135a5e241b40e4916485531b6437582b485370a6c15486f2a2631fcc09e95630fa2597286dc6dd2ad52f6636b991882972f640a544c389861292869c4c7090102860028ebd1d523bdc77a80a11d214346222843326114336b9c973703093a8e8e88ea320d9432e36e98a4a18f45f49a581c9211110be25b84b126f510a6217930908524c02862c317263943060ce82a5033d42f653783cb3109412e6748d151a1204e467f5029990e325c6548139193d40861308da31b1a04e46d6500f8046403a7c7c033006e00c47c74ff3aea658e47f94c3186c24acc3c940e198620382217c42f08764cb27d9c1b1035e425a0aac14902aa45da5afc04716bd3c4e25684b32329052e78990bf0296434a618c0dd1861038661880e101b23eca7c5c033006a00c47c54fd1804a60f21dbc3b70f253b9676d8ee50595))) (q (ReplayFast.packedGroup 6 0x17cc02a86531ffe283407580b52a560b9c159411b8e7e046c07498bb02d5046e0b5811b00721cfc17f86528c2b17d407682e505d60a9412f85dc82d700e4074811b2c5a0d8208dc0e901d61cfc0b5811b04be0baa0b5c0e901d605ac0c4819700721cfc08d85dd8f8a53d42f981550dce3f343be837d0782664208dc0e90c96062401c95ff023514ce1068688852b2dec14a443781de194a1b0c3b50e8e2d3493742ff89925202173c7450e964bf40e1907485670b9c1b042998fa2106a08dca0d05fe1c7c82140e980721fcc3e294f50dce1b842f780e90f5210dcaed999115c20bec1e0963d02362d9422b82b282371f1407487a9007253d437087f3086e576c14c99910dce0bec1e0963d09d62b841cc86d70bde196408d959500560ace0c1856482370a6401c94f50dae1fcc3e286e10bde03a432c87a9086e576ccc886e705f60f04bf284eb03ee14ccaa084c30e7e0accb239481084e046c2ee844318551776a7a86d72a0e55042ee86870e8a110c30a46879b9634ac6388dc51022373232cc4c72a8e638c19b979a8c2b3ae427892548bbb1d142219196823743ec08d458188365642299c7f302c25d0a21bc0e900720f74ac882990726106a14cc0e90f524eca074c43700721cfca7a80e908520b9497c80e90bde1cfc01c94f516ca131c21b95ed29560b941679591053210a43729541142e0fbc3e285d5078a0f84a9d852d01ea06741758fcd02aa05bc12f877d0f4a348c1be882f209640848148f552bde22e4a1d893128ba14cc3a686f713f63b1c73e453384d23c3c3a196f508d61ab41148d6488d738b42698e72886f00e4a7a843701d210a40d24437807253d40748b65086e52d4b284437807253d42f780e908521b9437386d72b220a647ac85f5033a0ecc1f682b111226104109806b086e0b5c1da4437905e285214cc7c50fe6058409e8029021a042c14c44298c96594209fc4d10029046e863924b183648c408d40e9807204fc07494f50dce1b5c39f83b7084f03c417582e5031659321dbd6472902194a1dacc0f17650a568ca920681d300e4a7a86d71eb20ed401c9591027e5c9c2f794f50dce1b5caa084c30f8a1cfc0d283b307da0ac42f986530a8a01c407481ed08362244c2795072c7208741be802707060a545ce874716990a56a098bb328221d1c14a925524da15cc87143b5807204fcb5f864b156e5c9ca7a86e70dae062c1598fff0e7e0bfc89a90c7100649d217fc7450e964bf48b581c920e904fe0ce803929ea1b94aa082ff0ef617bc3d298e30f4618543ed959107de175439f864b2bfe0a7c16780f105ca0bac12d801307c204fc1c6c36123e24e740e190ae86c320bc814904b20425c9413488b9287655bc7108e110c2e374209fc745027e4e9c85c81c323f504fe3a28437027d0cfe29190ae853f00e4aff864b2a8228347ff829f2086070c572844725e10bfe0ce803929ea1b8437295410f8a175439f8ab70c9657fc0ef84290c2205547ff829f226a0b9e41782d720510a7e57e84f50e8a04fe417813e82ab17cc8b840a1909e582a01cc1550072063405081550072040c0b385ef02561f1431e86450be6143c26e8f1d12922b840c2414ba36206bc85c40a182aa00e40c681552a4a052c050873f0c8a0b9416e414b8142055401c87c50fe61cfc31e864502965e848d9414b807205542f7814a84d713d42778fae827f37446f58df5162e380208dd03b1f5608d491940a1807205540c780a105525becd1340a184fa055409f80390206059c2f7812b0f520c340c781870fe61f1408d972d0c8a17cc0a5832d2cae279cb6990010b02581413580a1088603e2050ceb9014239fc926923509ee200c6fd426b9836272c3a2826b05ce06bc14f843723610b9e80f906320a605245bb429f835e3e8c11a91a284d71d144e58c1b1d720284616925f086e08d20a5c7c50206059c4e9812a827f00e40aa810302ce17bc09587a9031e1fcc3e288210dce1b8499e88f5233d046e0c7977c81f342240d7917c81ef0bfc1a140a59dc24592050d26d0e8a498201fc81b076d00e60aa972d0fe61f1431e86470c8a17bc2f985f500720224b16826b1fa206140c89741004e03e4088810f2efa23fcc0d80a115a600fc27280b125f2433410f8241014a0644b1680f6814b43ac0a58b5f03224eb45f3895708d6046c42e94a30a66035409f903a807f1fcc3e285f30112061401f80a180361f6c173403f8f8a0644bbe85f50be602240c2819115a658b408780270e7e545405080ed0bba413401f8fcd04fa106c21380a5089241b43a2930e84d709ac3ed80392c5a05542f986450c8e1f14b9681910e7e464c587844b088635a40d7916084d70554322803904d60644323873f25f20b94050429991fe606a135c1550c8a00e40c88aeb2efa191cb96962d0bea17cc39f80a10bba03b4826827d1f9a615c26180a501ef11242219076814b255c7f88745105e465c67440a185322c3a01cc5f30bde191431e87c502aa1fcc05287db076a00e478e84dd307500e60aa863d076a3f44ba08647034a02943ed85ef0c8a1f14b9687f3309e00e40508f3b083658f447a973c814317d40aa972d0c8e19142f785f3014a1f6c1da863d034a3f44ba0984f00721f14376951500022074135983f034a1fcc39f95250836306c5af839306ca0e541f690cd04fa) (q (ReplayFast.packedGroup 6 0xbcc3d09616a1232abc45c45a1a6864cfc2d0917aa1134f841f998c7323902b638e80aca10315244b850778cb62bf283ac459012d41b63e1822907f25304cfc5045a08a1822831c79b1d7d11c62ab8470a0a760241c0498393065f32825c54912cd1a662488698a08b1fbcccb5043880a111c16350418a9258fa3f1c7c70f4a1f8a4b4c4d328c1259e3d08d9491e71f0c17a8f36914312ec35d88f30a71103620688a112d110ee2008966829f053c4e4438d88760e32781c4471e051bc637881f49f7b3ef4278928ea05f00acba0502b8dba1b943a950298f0a1f7a810c77b0f061f7a7c7c51b24f13b867708f8f248d10ee21d9305088a4b6280fcf992372072c897501daf52594a80bc9ad165e4372006c2490019400615382e29ffb1ea475897ee9eeb0494094839c98a30ffc1fa83fb18a123d67ba86128223044447a4031806600c47c64ff184ba08627dccfb91f6a06f480e4fe58d0e3ed27c4cf891fca490a7f3c4c530253f967c491c1038241127f0c04b02be28740a04fcf8ea21d3cbc24fb983823ed27dbc1b50382470a770cf8f1dc13ed684e91eb037646427d8c58d098a55527d7d1f9235e06f440b4fa98f963ac27d3c4bd09724e7a7d1c4af097a4da221dc43f08764b4a7cdd2d9211e0aec95d4041808a01048304f8f9f1e3fec89e81b922653e660df81c5228d3e3e0d581a723213e267c491e7035242627c4c1ab036a40ba59dcb3b20052cce7db8b331f113dfe84e9191035e491a7aacf553409036606c90bb31d914ce38b85329eab4ce42b6856f22013d26243848500f25c6a79dd11326b93cc625e84b1272d3b868e281bd22a53a9e7d38ea71f713b2e3c1858a9d8b3b047624ec78aaa273a762d57302613b0620a81309d730c0c3e588fe9d6b65c45ee4eb18f5259da753c6951f613a7e07790d099e31e643cb879b19e13a760d7907c8297052c9364e979c223a5c6474ad98e0e2b6274bce391a96104c7274e8fa35606bc8594e7f84b24c326e6d15124b6168c9334dcb905a38da6cac2f3078e63c24b8c7ef12e135a620f8c7185f20e4cadd87cb326130be0958f68985b1e9ca394af787362bda615c3990fc90e361c69220939309344e44c0f84e200b25f3d5ed14c92ece077808a975f134ca309964973b1f2c81a4a95a092071c8a94433952a10cc9154b83800a13dc2778e9e96f7001423080b30a212dde39c9794939746bcc5991f888672a5421998c0836312c425b937c81b303640d881af213503668c781b52035035e06b921f01b23ed206bc0dd01ae3f3a127c24b2d9a093a217c9cb085d015e02b924696df42dc0d491f896b30b7c170807a896b29b4223844b09692d5676092d3089248825a6c3ff3481218e3cc861907ea218a480c7bd12012c461f88d5e961f0fcccbd4afd90521bfc5a7897c95ef0e6403d4aef8dfe089a572c40b063522869e388a095b31bfc1654acb8e621c241329675074e530c3b3947e89b3136428940e78092039a26cc4d930c51bb68ba86ed235e06bc85b48119e9220424e6c4092082452c0dd91bc8813102481581af226d10260d481a7202d002e204800b139a06cc7f040a59d620292531c2d7058d29763c88a5c846b12b411a4a3587ce3652518d0fb22890e963f683a48427556c10948d184ae0baa204c16f11a10ebe20483ae8abf1fb42af4a1f86ce2bba50bc617143d282e31799508f5f1c343d749fb81e25a7a4f9c7bf2ff1279e3178b8293a70f745aa49ad829e2c424abc5e914c509563e4952883db09540f6494980ee4ac246dc73515951a663968698846b036c11a4827878e209a427c3f928f921163788f98902f463c8f481bf26ed2046833900d037a408a3d8c1b70372426a3a1c2610d5a36d238fd5df135a40340d890368ddb06cc0db901a8d6f67349354689835a06dc818468787fe205a32cc3eb2c3d185602391488bbb1c747bf4439a21e184221bd2fd14164e82068c0d101ba41c2213c7b12cc90cfe19f939d1fda13c49c743b788020fdc62f438da45a10e491c426b84d628c219fc33f1fc613bc7f3433f89ea13dc9c3426b84d628d2173d7b308450ace16b82db175d0a7e06a80cf1fcd084e9ff823f05fa0cf208dd10921fa0c4c876410d8426236a074c0e922aa06b40d9913a81d3470c8a881bf24d500e601c873f01d25cfc086811b031a18520b5c33f272505561e882c682371cfc01c80e9021a046ca7a86e50dae1f141db851316ca14fc17581550f4a2b6208dd73f29ea1b8437286e70dae1f140b387f301e20654213861123661772086c7f301d21f1401c94f50dc204340cc81930dca063421b861123660a52086c10d007203a4b9f8653296a0d82086c0e9030e00e4a7a86d71eb203a437086e50f8a1fcc308842903be46cc14f40eb9b1a0f1c67440e9821a03a407582cf0236058401c95410fe6175439f87c52b2253d4b1683ef027a5c9c7cd84c305fe1b5c37386e50dc2042cb2e8611101e0f043d487a70fb60e343a29091087a05ac98d851b210105ae0b583d5217905aecb38d8d1c423744c408ce881d703ac086c11b02c200e43f987c529ea04f4b9386d70dc200a4086810b2cba3d6447f87a90f4e606cc0e864b2ac6268475140eb8236058407480392a821fcc2ea873f0f8a5644a7a962d07de04f4b9386d70dca1b84010810b1eb21844b2e87a90f4e) (ReplayFast.packedGroup 6 0x44e1e88b48805f0044888864b344e1b8436c8011222217cc0ef87810ef2019c3ac864729ea029c2f48ed1005e489450e82dd083e3b043168f5681cf33d466e805588d2343a017c0112222192c3c087790fbe44442f480110f021de40cb8ed1005e03c412f909e805f1b64370875300220b7432386d91eb200142308f090dc253d4053862d10560cfc87d40118f021de43ef911100aa5bec0b680e7026a1de4017825f01ea469c00886d910163adc37086e90f1a17a4322860d29ea029c415844313723d1a073d1110dc21b643a9800508c23c2402a96fb00221de4405802f0f02199433486670bd217bc2f999c101ce044c1c996cf1d6e053c1988ee2829f110c74a4113a22217cc2f78055005e00443c087793016617c0818ee303410156008802f0f1e198c33480550686581c0d2405580221b643bc9111101600bc12f816d000a1184374970300aa5b0478491a7022501560178011209a00bcb8180110db21de4888880b04be05b415480ed234e0154089c4c9026a215401e8eb70c8a110c5184055805e0044b818055055102660768ece80ab00bc36c825f0dc21d4ca2a402f80223bac02a802f16f63ab2017d11100aa00142308f09026a004436c880f0dc2199433385e90c8a6704017405580aa1e043bc87df2df61b6437091110022202c33286670bd2670404c8645026a00bea7a8eb7014e1b6437087550ef2202c0174099a22200442f786d90dc21d5416e87871da21b643bc880b000a2b3c10d84ef01323bda02ad1110db21b843aa81130992004402a81a48227004437086d90eb20b7456481a50f0e1e043bc87df222217a4089825d1d5a02bc58241138cca199cce086e10db21d6416e8ac90f0e3b44002877910161bac33482af1ed201c411c8eb7159e086c27780999e8210fc7944011800a11840a78757029e44440c787810ef2044c2f980e70dd60a94374809900223a920a7c1132222001423087810ef22b240a78f1d0a221f7c29e8938829f444408987810dc21ba43c686d90ef217d42f982a5033a053c3a987df01ea191412f8ea92e6e5ce43068184829f444408982ff022644442f98665054a1e043bc80e70db23d6456486670bd267041d097890ca63a4460d814f06631e1c01c8b8e829f2b24768864300720cc400280371e163b0c0a78f78854b17cc3c08779054a3b8c00c98328eaf06642884113a222001423087810dc21bac33186d90ef2044c3ab86451eb253d405387550fbe0664b7d82b11dca00be00284610cc620ac225882d005e3a023abc6d90dc21d5c00284611e1244442f78113031e4ae47ac82dd159e0664198cb8304373774ccd8e04822744442f786670bd21ba433186d9163a1914198853f308206443c087790fbe44442f98fe10f1a1e3c089821b00150cc688887810ef21f7c58e8acf0db21b843aa83310c8a53d40538f590bde001423086eb0cc63bb41588ee5089620ac4168ebb0ae6394a776d111163a17cc36c86e10eaa015258ec6d9222217bc33286670bd2670400284610f021b8433187790eb23c243ef833105ba1e1c58e97c92c22482c5678eed03223b945c1844b1b9e37a46ff84911e4d3bb68b5819c963b44442f786e10db21d6400284611e120b743c38ed10ca617a43214acf9df2112c7964787800a198c58e8acf08d22dca1d0d8fb07410cc600284610f021e343c386630ef209741988ff29db717140a04ead800a118436c866904ba5652754cedb1dd92c360028663156a2c342348b369d2300142308ef71d2209ac77a82351d513a560028461345e3d0474a8ead046a3cf25e6cbbd2c422f328b8c42325353bb61ee922f00c601841ce4edb8f021e3c91783b3134d001e2598006964b20ac5924ebd9c8638447278b171c713ade00284610cc6199477c8eed1d7a3b6c4018e7c80fb01f431c8eb6a2d758b4752516585425a7a1dbc3b718fa0fcc6c0437788f60dda8a1d5610261414e2e8858e86d30da420f437ba0a60dea896d227069e484251dc95512ee13bc51d41e9ad9607a2891d8bf101143de3ba8783328a20220f4c7ad27d207a2408c8110e9626f285fc7c9217e5a042e6446d8ae211b2874c82b1c85436e3e496690b9d230636f88c0847f3fac11f4f718b9a42fc3c88f70965f154c2e749ad935a2cba85fc7750ef6173280bd39b224615c49c245bda25a4e942b893908b6716f42d9416b82d6146428f90aa965f2cbc80b814d217d3a661688c2495d33a648a1431395d243a418990f69e3f3c7c86d51558972177a86dc2730e362f6486d86f2a29f15542c7514ba69e168c8c1499b80e2266a2ccc59931894526178838520d92efe3df8bbea28b09943f798688f5f1cdc3d750fd898643f27c8c3171f21169e385875288f31e9423c459d8b3a169c8bf513fa57a0b2a316d13f0c5a18a470b513f9c3e18cc72e49698a9a25a289bc8f9163544d61688c1ca25f2be4688511397023272884c5f31eed44063e18f06a1fb535c2534a458922291287dc82d1c0943b61fc872f2af9438e1688263051943465b8852d2d1d144e29e870f0a25431e06d9810a17b09941348bb48b5756fcb3385d50b55412e3dd83f732c6412c4c350bb905a36fa85cc82d1ca542ce17c8340a16332bc4168caa9d4309a41f98ea0a15f057cb2f509f950e1f7268fc3fd1a3d0b0616095a4a13b5b24cd750998fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445c6f444ad87c620b46f643e3956a37ac25685851aea2ad46f5993d1bc61fb41f1896b083257545fa8de9299e1c8463a8dc729061bf46f3826309a620fc32e86d48b0b2ad46f585853242334a2c2c3f5156a37acc9e8de302ea57bc45d883d1b8e620c2c24ab58aae1fe41224557905637b455a882f1bd21ce43e28a9117d2371c63a8de31bca196c37f8abf17ea1c44533855719a60f545ad85858eba37522abd7d515c2025c2ab91b688af1f2c95e88ff206a115c2c2984e9883050c0858c4090c31e9c54244ad8f8a3d64bbe86d72a322082122cd7518ea37ac1228de5095a0f2c415882f1bda37a45488dc71712378a256cc750dfe196c16b8de9105637b45488dc733c2378a122cdeb156a20ac4178ded17d237a2049cd490126032a0a4c62f09a61cd405f94b704d2102c0ba8b8913ce22e445d93af01ba50ec7dd88670aa20b34505956703aa0914256814910c13d5e3e487a70aa61e4a449c20b1dc91b0644995dc8583124432e87ef0a9a134c4b1972f2d16238c16086c09e2719743df90411f2934a613487bf045267ea607c2fd1e25140e6948c0e886b140c77e8431086a485a77ec503244e111c90d4ef7905a3442774d0b1105620bc6564c5d8c563252607c40318b909d613a8c0e90ab39546e080151a3518b631688549dc320ac7334e1b8c5618d470f45a187e216826c8c7cb0f5230c4b334cfbaa8e23fa363cc7d19be37f4be68bfc835b3b8436381ac99cb10c481c42af89220aba3bcce1b0ef233863188e1a977b674c5de4c439e0a310c36286ff253e35e25decbbd15b2310a660c3d5198133668978cde99633c9cc678bfd19be31f46fe83d704c65f04a8e4c49905637dc6858daf19421c14343831a98871e6478288051dee25d2620d5812d4e545a527c71114cd26661ea8cb092a332dc75f81751b210b1616286c3199e334c61f899919b11b0e17883d50d850b163e187c11bcd074ea6588a707aa074c6708cfb1886110411480bf0589074e3e1813303a60a946208229087a0d6a0e9cc4919ca02fc22181d289d313a44a84a4b9dfa2292366c65b0f3e0e82185c7bd2a420c2c3668a4f14963ba46874f47ab4257a21abc2f107fa1ef44c488a712a20d5c111827b1ce53d0e5ad8dd295fb3d0c6c08dd318fa37f486a8afc9e871c14ac4897d11ba3bc42348db7194a38a486a8b4e9e831c1437f8dee9a3f0fdc68f4f3d87ae089a796ce991b36566c6a6455d8f92157477a815f0fc93ca64158e449e4f3c141ea83d7179e0b2c3d488e09e3b1974ccf4f1384160cf2565c3cd15950c9e19388fe9e231e9438b93d09e1735fc6e8976f18f53c261ee8aea9df30f2c1ea8cc89def245cc5198a91ae13bd6a2984c12f02522c2ae42c9817e50ec7dd95670e960b22776c0bf193d3bae0bd8fee802b05d43cc82f3079e201400a89750da656da772c7c91ed62b82768c52d198d3a663178e1297032e0474c91128127024c379430b8f420ff4178854b06165482761c65d0e5e21ba760c16f2bcd3aee13495c10ede049a2d0c3cb315916762d0859d2295296e07a901c8b9b327c16b8e76894338bc16b8c8680ab015467a41378ab615043eb96a30b9a128409b8a5a9423105c5084eb7b29e2b223bcc6390ef116ce0ba93f4800b00142d94eb1800a42ba756c00520010dc600283709d5300147e74ea5800a3ea274ac0051ff90a6e002829a976700145d94e91800a3ac2618c0052e850a9e00282a6970700148cf4a1f800a287a549c005152512ae00284aa868b00141a2408b800a022a58ac005162915de00285768277001409d4297800a0a5a4c0c00513012dee00293d496930014c364949800a25225a3c0051fbd025600280948b0700142c14ae1800a2b8259dc0052e612c76002963c866f001419b4b0d800a5cf2196c00506592b3e002975495930014b5e4aad800a597253cc00514f119060028640950b0014ae84585800a16121bfc00506fd030e00280c2820b001408245b9800a16e2533c00524191bce00286f28f2700143c94a5d88061eaa52dc2331f3d2916383870517f9272613494dc9373122450549a58922282a4ccc4911b3d0d5e1148ac506ad01b60368d9a92731c943958e8691eb1b7c373875291a7229caf4478193721e0242ace790c56399a405c77105b91e3e2a699d8869f41e482c834f202500fe00287f3007d1e36bab8c8e8f0f4b844be42e9aa3a0ba4a4147819cd218ac73d47798c6e38523abc2f906f91bae3df8a4512391a6e3df8a44844b089434d46e9996608a468246e1968e5f5a36ccb3b21c11b261fd93ca835b3b840d6901f1ff644ca363c1b9203d001e7eb90ff26564cbc003932c8cd320ac85c46679e86199641590fa847f50ac11f466382de3ee2288c8f5292506b60d68f988a07112c8ac414f8e52053a258c78314b9114e2818fe680b30164789444f84b230c221fc4ad089d0d463e1835087431f0c4cc4331806a2722185c6c90d8d0bfe3138a6685bb1efc788410f821e0c2a157c62715590aa630c89a4854b18d452d4239895e2a120a7c3f3288504d63ce88d2801b12c400640c1833a430401740a789de14e203ec42101b100be0109832802303d42648f76800b4444008864b000a1184784802f00924444027804b00221b84374878d0bd217bc3238b0d0c1a53d40608453014e3dbc03e84ef1555) (ReplayFast.packedGroup 6 0x12249e695b1146e1a54051836b27860d9c87941e78f5205a43ad8a65068e1dec11d87770fa60b3c31281d707061df40f3861719ea384472784030f721eac4c788c7089a0f1c1e98d99182a54ac0b7878c83cf1344380877b04761d6c3bb87d3095218943f587950b2e0c2c708840303ce121425f8025005228dc28b976713b10c2e23484ed008e0c2a0afc5e902be195a276c46906ae0fc42d8830b123a0114cf38b8a87e3297473943579316261c7dd94750b62388426787311dda14aa185c4d10a9616c45be891d123620f446e88f9131a15ec0a985df12220c2c38085c7338a13ec28080db09d90c2e52e8e7c83cf1cc432d8b23163e18943e984cb1c9e0efc24485c50f723c84358898b27be3eeca5f894d0a9e15442958a0b322a02ec0f398d282bf12741f8882b0bd21f943e4893f0ef608ec2a08543143a12741f8863b0f5209540af8d5d1c423424ac58357193d057e2f487e50f9224fc3bd823b0a82150c50e849d07e2189411387a91366095433d873f0806057c724830b1ac9057e24e8543054217a43e4867b04aa26cc3f2893f0ef61ea4113862507e214b4c73823b0a822874064997d0846100c2cb86db0e7e1764289804709125dac51b800102be15dca9a822b04823e244eb8fa302ae076cbb245d99c223504185c6170615144e26887310a4a238c7dd9475131616c4ac58d4a893b17a432843f18bd212741f885430cad12762f485410cad0fc631d8625044e17a43e4893f0ef608ec3f283830f521e543be89b304aa19eccbe8a1d0cae14b41f88e7b1cae3a1471986171ae90fc61f88e4519ee3534725861b07aa0bc47968ebf167a05bca958c1687e318741f88e231cde342c5b888dd12fa0f5428643f19e4e3c141e291712db9089e2f4893f0f5226cc12a867b32fa0a8424e8dfd1bc2382466f83f10dfe19446e986250c7637dc1ea8226893b17a43e4893f0ef608ec3d487950efa1f944d982550cf665f41508513093a65743ad99050a82150cc738a1d0ca251342ec84030846032438f80d91056112c6ef92430ada48f22edc82b1bbd17660af8edb2a6a5daccd985d8893b144c2f487c9127e1dec11d87e504be12740af8f9f0cad15762a587b908064f7a24ec93f0ef617a43e485cf2c36144c11d87e505421b6c371827b0fa612742ae940f1572150c7548a1d26c22b2483a8a728abb24fc3bd87c90bd2173cb0d877d0fca0a8436d865704be150c2ae994f20ea138c1e180230bb51b8e49f877b0bd21f242e7961b0fca097c28987a90f2a26cc12a867b05421b6c2ec8ab90dc6157255cc5e90cad15762a18eb68a2717a43e4893f0ef608ec3f289b304aa19ec150855d01e21ea40b48a6504be075c3ca997d1f3e01ec81587d3289a1764bcf816f1056144a387c3c303165a4a2ecc82b1e1e37d47008ddf0c6233746bf854b0f721caca9c455d8bd21f940b4875b0a82150c3248f5f161e09ec2ae43f184aa65f41508e09127e1ea466f8add07aa26cc6f085e90fca19ec2ec8d810e1e65743ad852d0a82150c50e944d1a6e37dcc6683f115f91c3e12a997d0542382449f87a919be2b741ea89b31bc219ec6fe85e90fca1ddc2a0902b289a31f46e98df7319a41da2ecc25532fa0a84704893f0f52337c1ea867b1bfa1bfc4d98de1311e3d0c6fb455d943a1572289ce091c02374463d87b92ead14363828cf110090efe72b87ab1c9d0cee22592f4854314f438799572056144c28683bf0f962b9c19d8065003e120c15087a50bb10cee29e902b0a26655c19d83bf032e1f2c076870f0ea61b9ca4e8fa90efa36241718189123e27841e08420877f0ceccab853d2056144c076870f0ea65274a558f991f722ae41df82df150e1f947e7c16914c90efe0cb80ed0dce60b47bc8189204217a432386130ef2108c1df8503179a4cca7dcc0ed22c92ae6cab853d2056144c0768f990f523ea43c28ab906753ea63ee91090fbd3e6619d99570a7a40ac289870f0a1a019400f82a12f36120c57385ef032654da150c06301da0a8219dd9570a7a40ac28980ed0e1e143432b85ef0676018c00f981b00ba0a8615082e29f272d1450a8ba916022e342098a708677655c29e902b0a2603b432b85f50be63f342f785e90e1e14345438f7704b65e6c241802906761f2c4fb877d027a0df219dd9570a7a195c2fa85f316b240ac289870f0a1a17bc0768a8704b65e6c24180291eee40842f48653293a52aca25962d0c86108caa193d30a0606340c8833b179a45b27c3d11f1f26449411a90029ef31f94d0f865692a73a4417c89529edf18fc3284f6b8f863e1a563c62b158d37ae556944a923355bc2698919111937a60ba862f09a6676a339c2290ce61d1482e4de78bd200e2520ca4118612c3e0258fd490b725ec47c897d11ba54142a5861d0e0a1e6423495b1279a2c6c77895eb0aea093425d931287e72ab40a140a187e6028458740bd87a65f3405e885a9bcb54aca5393be9bc71f245704dc7842a0172160c7bf05812d263e48b489aeb523ca228b7099a70f1c3f7826505b63b6263ac7ef28a10b9e17383be8dab1b545fac3e52ef91b5636a992117ea20b488b8cda97eb100c256882d17ea4f6463a88b72cea445c5fc4c758f764fa488b8ddd210237e25fad9a92efe2fe49f48df90bde277a36ac82d222e35f22c2c3e5284d12b655a8deb095a)) (q (ReplayFast.packedGroup 6 0x256eb6e9a32919f2f34ce1863b0c4a1cc41ea83c718da35fc6d180bf099e658c3dd909b11d2262c2778fbb212614ac62c84911e1a0982279c6870c76233c279893dadba3472488c0cb155113ce41584f291a7458c0cf44f38c72133c6658cff189a658c3dd80bf1316426c4748eaf09e665d2467cbcd118e670c66e48c790565b7244aca6f19b9211652883cb1445209631e8d7b05330a6441247d39df23462261c4c30fb90b0613482c08f1b1c2c827478785ea1ef4bb6477582ea153417a84071ed61ff46dd46e99e56049a278c4f1218d1b8e6118fb314791ac61fa95ee8d2b486c83381a9239d13e627c88088c071f3c55645c19bd61704ab145f189220b7209fc705027d17663d385f12ed224f22e2c1092a99161e3ba8eca8ad70a2443a455d8e9e3ab22abc0452a6104060b3973f2b0204049e194170b6a3a422a9c32f0f25144e2a98fb089db13b471e861d1cd913b630d94ea8933022c38588ce88e73a748b94125a63e3f4c83f8235263101ae035827307c20b14a17895b041a02cc092847325f204acb8e850f0a7a57b2239cd8903be0f84139895b2b4e50ba092c3e104e6256ca17825b016604940ee8b871f9611dc287412587c209cc4ad942f04b602cc97c81251f96143c2c3865680d70f84059827300d658a2162c30902f654aa035c3e1108a2254139895b285e096c059806b03ba2d940d084731dd508fe11482d104c65faa0f3c7071e79074e8a3844922dd038e30e9588812f159c05182a101c618640f380970f96115c0e98cdf1a023444268862b1b7a3c9c782891d0e220f14b6e82733049074e2b387cb08ae152c30c82a10e725104bd4896b07de18946218a6f294a247446e81d30a5a3bc42348cc483a718645de41cf8a865bb204bc1e701c6028c15081cf0f8a5104bd483450c4a025c7828ccf15de335a04bd7a90c4a186420d8097199e30fc4cc8d9f12820b1204bc54b0c325ea431294a5124221a448d94cb123a23741f78739012e0f5c221823f1789025e1e2871114ce074c01580972c9d08fe1658bbb1782580c5b841d38a961864a52892110d22474a1d891b09a20f143888273047e609413d81d31969073e30c8cdf1a0232ec3158dbd07f616843e181331e0a246c4908ccd078a0f5c21e8443114e21a45e781cf06b209cc76044578e16017495e87a505421b6c81a904f309e115c4fb801f150e19f4aa441e781c6079cbd4862509320f5478244e98b62246c47c99c506322c6a24cc3452f5218943e2944107de18643cc80a305422ad41ea8c4312d612645ad8d2b097f1f0c36144998d7e1bfc1d08d3087c725541d99814868b5ea439c87c5206a19142d341e781c6079c30c856701460a841a28ab51b020c2c1f192bd2ea2374c7868e030922367c63e43e387aa2ad42a586190f3237f432d8829074225d469b89170f960c04301816f2a5632c21a2c0e307aa028c6708f0483cf028c15082f303ce6204185c62b1569079e30c93f281c7028c15080e30f8a51041f781e7068a0c2c1f18cf91b3a1c1418d8c9286170c2c6618ce319aa0f2c382958912ea4224622430b87de0f54bd486250f8a1264ac4897d12f625d446e8fbb27c20c2c6c38c65099e1cd405f852b09121244bb5826086171c142a487990ace1fa4179831b2cea616c5018c811762326c5f4871121a20c2a24ccabb1aee31dc5f48f4106350d162b3861d0ad60f5455a8abb1b9235dc2a48be905e637bc32d8c7731d61cd405f909917ee02843df8711059e3fac6f8423b8f863d1a0f3c5670fd2028c150896b03ce18742b58557157634bc2a48be90f8657a45258dee83cf25ac3e294412f5218941f787990ace028c15081e71e1a663c244823b0a920d146228ce3196633542678735017e1f0c099852b14be16ba1a2cf4107aa20144be897b1f76229caf48d2f18aa57a469d84cf0e6a566211dc3e319f238546498e5907aa133c39a80bf0f0e20a20f3c79903ce0f8c72d8cf91926353c38283d50f8208a4274880483cf5ea4312854903ce31143748ce31a0a32cc39a849102660b720f3d7a90c4a0f540f388d312f656244148abb17d237ba0f3cd2f1a76356462a9589099e124439680bf0f0d038e3cc87e901460a8436d8e61319a662c6fb8d0b0e0a0f54402897d12f625d4a8288f927c2079c6d780e31cea57ccc2d8d5f05de115c73784691da656c2071c799319a37dc382880512f623e45b48d0b0e6e1f1c7868aa701c639bc2348ef3275615ec61485d5022a0f847aa41e7ae4a3282051c2a10db617a43e4867b04aa26cc49f87e50ef61df43ca87a9044e057c051823b03cd01b60368e44847765f4312863b0c921d6c11d83452dba12647228ec907e1126630e8f0518910d1673d8d1d1cae62046e1423b82d2299411d877704be03c4ca7870f068a5e7c1b285cf02de061c1d9817b02fe038c24c802d03ea07dc7a683f11eaa12fc1ea8d0a897f0f5466c43f19c8a33dc1ea8ebe86af3ef4948430b988e322c64c801518cd028e41585e9127e1f24150867b04aa26cc3f2822702be028c0f3c64d0bd21f940af81690f9224fc3bd823b0a82150c50e8f5f04f63bd2051c77b047665f431d86490eb61ddc3e980a31c92389c7368e7d0c2e1572051c77b04761d6c3bb87d30f5205a453282cf0c4a075c0f38e431a1239cc1f884031316263c1ab9505118e) (q (ReplayFast.packedGroup 6 0x18cc9093d927d20bb44168b7f003a018c10c882d14b227ac16d820117ea44e44e843eb88122e645fa977d1eb2648454b83eb0e2629244ee8b7331d6283a204c82b17410afe15f8a14871302fc50a4245800e091215fcb8d045229c2122c01b0032007400f8913048a683401c88cf105e2c02122c913048a5f6c1c4863d08122cfc59c8a831662197415f99e10dea1be47ac8b4488130064122801b071218f40c2891300be013c024804b00c627f415f8491017e10243a190a7156e0bac339906b13ce1d2c54b49fdafb609845ab854d2ede28221c4c9132fb6017c03194f50dae3d644d3863505d60e244fe8b8505ae28224fec91329ea1b5c7ac89a7057e02fc4fcc04f00922bd24d3cb3f105e2d12489c04f009618fcbcb42bf857e27f2467cab70cad19ce5ae882f16c50afe3e28a0f00720afc58b8a030c7a1932122c8cf2fb609145c28a0f04525f6c5c2804f009a012457d80bf20b641742488519167e18fc8304245848a20bc5fa8a14848b233c12297db17ea013402482d7105e2e3458080bf0ce5233e1ab8a6b105e2fd453843578fa210644d3424587fe0fbcac882450c7e27f2122c3ef048a1f1450789f92fb6282402f80490096165c01c82bf162e280c0c1965310210afe35687dd0f4a281a122c3f507fe27c2003c245000e28f2122c0071602244c5258b06800f091400382bf222e285215fc2bf06ae233c114911713c7013c7868b8c919f445c53888cf13c627d60518b4493c70afc0278049139b124405f909486af013c026804913990afe4f18913057e10042c2835693c70ffc50a49d1954a29644f589d116fd26be1fb8a9c86af286c1fb89f0800f091411b8007014653ca003c245046e013c00f8049009601942cb86351e1a3cfc2488357136e462484a8643035e06ec1508a371356478c4ec847f0c8e061c0c581891006001a1abc82b057f0ffc50d424586ae0afc52d82a10032007c54884e301461ce42d3824513fa278c5038797135e0f5c50199af13e926be39c89f1149e26ba4f1c7390b4e0a840518a91048a27f43e283cb13c61d5c4fa909d1405278e1cf841a8b67186c2d94245afb61ce42d38a5d2f5218943e287f907de1cd44f184190eae288c51c824516621c14cf04a5d8cb619745b64a3994722b0c55d86ff33c128e61348735155e22e448e95c7295228e2511c26114f6685c5418a890922186c5cb49e38032007c271805f00c6106c527875985c61d6a1abc2bf10560afc52d8a1b06ae09a41318aa513d6108c3e5875706022b9cc87809716590d5e1508add0e0a133c0518b4b009e3c345c9872d0cba1fa4557886d12fa517c3528a770f961d5c5738a59165a0f5407142bf86ae013c7868a5b07de445c5c68ba90e5a0a840518ad5168a133c24886331e2a658c4c58fbb0a560a8456a80a317521fac0278f0d171a197450a8f93057e1f2c4d4894d15ce115c3808b7886af1ce42d383570eb22de21abc7c50e72013c7868a5b009a012402583570eb22e343ab8a71142a08a405f900b026665f45a24757809a012c3ab43578e721d64528804f1e1a2e34030804d0092018c1ab896b142a0e7453880bf070a08a482b47598e1a29743ac43578e72169c4f7806100be007c0318065122652743a98a9d09022b543888a231d9e278c1f6820106ad297602f80632f560b8a52dca4b160e28f44898b00947b28f45258b0705422aac3ae87390b4e2bcc3e28ae315222bb44708f0509d21ea45154a4ba22e20ac5804a3d8c4a5ea458380a30a0d233e4678b8c946f018400f80650bde3b1cb368c2d0cae061c08384810dca169a4d3c301134d273682c92bf0a364b024cccb3f0ba62d721c4c04f00920e24975475787261d5a467c04f009a1cdcbd14743809e012402589cc8c070d9cb5391ef0c06107a289c64d0ca2061c289416b82d6686231cc1a132b20692246c63933a90e26839851b25e10e1e3978c7485ab44d464a40ef81de02d2163c54904521cbc32e82f50fde3e0c20282c7117222dc1c3838905aa52fc79b88b3290a1e74246960e8d031e84c6444f38fa605bc31e95412fbe507425380550d022a445478b6b2b221b941f7860d09e6151c45b87431cca00e4bb447438fde55043a180391a323a1c72982f30f42616a3a1c7430ca11f4e31e94a08e87021c0c5859c8d031a045488dbe8d0350746d18d8d0c7a550413084912fbe129c01c864d14b631b416b863525d513ceaf79873189901563e98681078e28dc67f8999119e1d0c01c84f319ba18f4bef8a2324022f3407586351a461944326954103be014c68a84a728e614cc248805526fd28dea0e8998919f20944cc44f38fa61a045118bcd078a670c46784f294470f1c52849d78e6667f23a1c3c71a311a660b4839c8d031f4c54e8bcd078a266441288cf1b1a35fc2678dbf0a5e18f4a0e99a52a8200e46d182610ca2193431a87bf03be1a642a287430f8a1a024ccc7d309e7108427947d3918e0f54412882f0fa5233e46782712401244639384cf0a5e149a467c0b331aa14fca4695a72d8513ce4cc8ce913323134528893d119e515c05f89110c7613cc67f87d332c650dc7504999878e233a4c7c64931a924467e280231221233e6658dc3153a233c7e2802318da244407548cf878e0f546c6863d12b642ec279c3c509e658b4a9295ff034113ce34384f3119e) (ReplayFast.packedGroup 6 0x7a60038f768367001c5d2415f800e3d9a0a2c007160902e60038a1c816b001c543407d800e1dfa03dc0070eed01960038f6480c7001c7b14061800e3d82027c0070ba10136003941a8097001c7ae402d800e00b2024c00700f5007e00f834b2259007e5749146803b071c89e401b836640f200cd0210289001e00c80b5000e20ac38989f50171006600d801d000e007c3248743092202d4415801913c602e200cc0070c9252ac00c401f803a0124025800b016a006c31980070c96007c00e80610092012c03189cb009a2c9405c8a7f009e15b48d690b5037647da027c049009647b485281bb2335006e05a800710561c4c5804019803e0074003806100360064c9093d9025603bc0ce401f800e01f429e806100c6007c2f78129009d007e00f80650bde54dc2c69035090101f603e80b9848602d203ec5ef0489017e0c7914e809f2b9ccdb87e4803b0074026c713000d007600e804f0096013414d97971689013602f818302de02d4415859710261de45b18b010806013202fc0b50b2e007400380490096141c14d89af00fa3dfc325805e80fb02d4409842080bf013c02593672322168c9ba404d92d2658a00ec0070c8a02d4201815f030618ec14c992127b24fa400e8a831466271c4ef8b36803b02d4003864500fa100c0af818302de18ec14c992127b24fa4305801f00ca07a415d8483003a018c10c801b00c204ac875804b0c9226b43fc85f70c4a204c02f804f009a658c05c898708420b8c9e28efd054e0e74bd182bf8dae3d6215dca7d145627044ef8af2817302d4cb1898b297e3eec39880070a5a3c547ca849107d614a429284bd0172133c2ab89230c410a9e13095ef14850a660038625016a0a64153853d04850a9e05a87bb0806001c296829b16022b54267838911d10a6e41580b4853320ac5a2415f816a204c030805f00c60194866815f0c85090e416882b1731057e0038649048602d42cb882d1056057a121c06100be006c1f2992127b252249f28c2e80fb090c0038649016a204c14c81830092012c03e42998486018402f80490096018c03290cd01b20ecc024804b01b20f8c05a8007009e012c3228443105a20ac6e6977d02bf2d140af8b988487012402586ed016a001c027804b031606240c3864b0b96090c28380b51026013400e804b00c64b248d793531fda44ac2b594f325422d14799880c8487013c0258637235e4e642d193a2847f0634c8b40b580be013403182432fb60bb405a829906ae0bac11f83dd05360a9c5cc8b8514d6283c4ee822907ae0b44953429b816a0a6402f806305d6001c032829a854f017c03182eb2fb601340248b09105e0afc50a8f4b20a908fe05a829906ae0bb4bed823e853750bc2a2423f80c601841ce805f05d6013414d882f170a29ac5248a0f0f8210441ea838505e21cbc114823f255e0f844ee429b809a2e645388a51070a285415f82d725490a6617680b505320f1415380070a5a0a6c41797db0036006400e801f170a2a5c5248a0f341a0fd4ae380bf11723eecab38673133218f44fc42a7878a0f9c15397db05762e345cc8a71153a298c50a42bbafb620bc5c28a6b152e27745a188b9287643b4507429985760bb405a82990f522e643e28de70fb90aee05a8299054e5f6c4178b8514d6283c54b83cb20850a9e3e88756853302d41768007054e211414c83c715390a9e14d805f00c60bac00d80190092012c15d8185054e419454b82d713e10aee02780490096174c31e8a310c9616744d342a780be018c175801b00320124025818520ca0a9c0ba8672854f013402491cb204a20bc15d8a0e853713cc5cc8b63153a285458082d717110a661ea8844816b02d414d863d1af6060c14c429b816a001c29e801b0032007c27181850e72293c003853d0fe6017c00d87c5046e5ea41d986490c8a3da457387e52ed20cb205ac739000e14f402f8019003e018c14d896b0fa6138c52780b52f5219240d0819d07ba617c2c8857885370a6c14c9424853765f439c80070a7a0bb43f98019003e192431e91ff05360cbc1f68711054e1d52197c7f300be006c00c801f0092012c3d483e7016a0674094832f0aca1e4c40d8a728537001c29e8019034203bc14d994c8abb1ea43ee42ed85da001c02f80650bc90bb6c9e87f3000e017c00c801f00c614f439c870d284e138c379855d3209090e030801b003e01941218b2d0df264849f493d914b204ac2418b7f13de27ac100911713d6017c0318ba105da0b6c93e8f1921c91be6003874b0a7a1be23a5c0071752090c596801f00ca11fc3a58add0c3a2b7402f804f00ca2c1c2a28f0d257a2e4c5bf849108d24df23a5c243165a2b74003874b0a5a2d2c31d8b69160e331c50d474b84862cb43a58ba9000e01240258b8f174214f456e861d0dd91d2e1218b2d000e013c324864b161e2d2c3898ba9171e2e8429e8f0d160e2b745c986350c3a230a389c05f00ca445c2f2d4ab0a89090e00385e50c96090a2f2d3e3000e191412143eb809e01240259259233a06bc8544243800e17945a5824316d209145d483eb0df32e3c5d044098c8619421f5c54d0a5a013c29e8f0d160e2b745c9862709a6186c248872d133a1802122c01f00ca5da40f44243800e018400f80650aaa59b461681e9171e2e8429e848100ba090c81a4007800e09141f58b8f00be)))) (q (q (ReplayFast.packedGroup 6 0x62475f9237036e423225cc27f0cd60b665fa93d9112d09fe0938e0700b609fc70485f7012d09fe703870d2f5652b45fe86851b010796cf89578824f016c30b854b0f3e171c4ed84d10bd614b42ea86250c99016e3358cdf14ae294c67b84d10c2e284c2a5805b0c4a049c58993cd13b617ac06d892d126a175425c852d122e23f4c118b1b04060204c45885d11e2214ca51809d048209f40fe822103ca60a429b41e584fa090439f82d90c9e66ec942412799be33ac67b8127123a608c47d8b1b0cd6284c101988b10be2454234854b0c2e15d425e94390bbd049e67b87010c2e11a4268950511ba56c427d95eb049a036c25d8127010609fcb1981e4824f33dc234870111ba57ac268861709f6036c29695052b62016c3358a1314a6295c32d81270e821c8428e8d1b0a6e23bc38c88ed1a3a2a3410188f711f2245c4bd9801100a0a24b8242038a96185c2348b1b02a615d202dc70119ee185c23484d114a6295c2d885c712da671448e891b049a12f446e88f909f657ac58d80db02a6210c02d8871129607943a088ef0abe1ae20f2c1e504fe080a3bfc26505e611a44578973126624b421699028eef152c13282f315420eb445c88bb2a0a20f49e085730c0d1dce1f995632b0254da3b2c5471bc655a23abc65d07411d5605f90728e9736fc3a582a11afd1d2e2748d8d1b7e0d146da865b0e721c045478dad157e2fb43ae87111b323b443a9458fb2262c740cf457f8b1e15fc2c644e98e9613a463791170ea91d2e274874b18dd1d564168c6a8e9720ac63644e998c21d2c63287c50eaa5ea41a282a10c4a319c62f875d18c660a44708f230c2e20f43d48c6d12fe30f4274850c8eab31ac6f3882f2bca31b23a5c63d2f5231acc9e882f18d91c6e2a4865d0f7e240a138c2712f611c4e3ce98790ae91b461b288a28bb756cc30284d102bd0e3e17887a10a96134437d87ed0cba1c8c3e095771e3a1dcc48d86d1115a637cc1140098012243a1b7c2f90f525cfc618836f2a2d08461c7821111450fe63eb8e9087b7041409542158f8e3c420afc15f042a20b46f042bfb306195a10ac2bf02be00e410a95e51bbd0afe10a8ddf044f18fc3e782bf103d0856417815f9bba089c63982151bb665f46ea815f1ae60f6c696893b1b890f6ecbe8dd50fa237146bd899f0125057e1138ddd32fa375410a8ddb18e61cbc4b58d2d04520fe40af8bf312ca223ca2f86a51b89057e10a8ddb18e63774113896b1a5a08a4cbe8dd50e72293c2ed8cd10f520f6c69f97d5321a084c9da80932fae18ac0af8133007e457a2edc2271bba65f46ea8c73042a376c178838520da3712113cde10bb637746f08713044e12b2389c5970da90fa639b85410ea508566ee87c70f5e09ec7868ddf2ea24af46ec865b0f2e08546f097a91af6089c0498dd51b8a134c1f48cd10f5226a476b86f98c8a5d043ad802b28550fa611b83ef2f5218941ec8d7312d60e8469643d982ea0bcc1e796d92d710a4678687370e22293cb4784590a82127a10ac7af0bb503de33e81e93299030e10a979a8127024c7208291105e390a049c093181a0a4407b8e428127024c1ec8e450542375c70583e7068a38f432d82911c86030c6c98cef191209a4b92873521210f668748291a9561e8c04980c31b26375c70593e91eb2642c2678e3d0e363904606872719a60fa467741e3899e02fc39a82690fde0b443849483014222343b793bc8127024cbbe8e4281271d2c0498c0d01ef1c1c0618d9304ca0f2c3f78c891c160b4439a80bf2906028444682a10eca1dbc41d8881277a375c14881e281271d2c38880c31b260f2c3f7882b1c8a0a84bd483450db61ce47058dd73202189471e8f410126322439a84cf2112196c3cb80bf04d221bc4ba8805210a531c27785268187030c3aa977c81871d5472183d901861d5c6a240c387b20d1c06182fb31a25f540bf82c504e6390c3aa87c515c21c4c46b97d90df203dc0c682b50e221d2a389c0c305f60f641a398d10f8a2b8416287551a7e2b04bea817f191238fc10982292fae1c4c0168e3508b604cc8ad84911c15030e1ec8cef0eee35141628e430eaa32243fb83d5105e20ac7208e450e221ce4cbe81cf1c6a050c0618133202202fc705477787b2390c3aa8757af223ca21eccc0d1c861d5c3bf8cef0eee0f643cd87071912098c168882b051a3914441896b113a58946a2477f8542375c0518c0d0e0e322413187e9105639143e2834512d62b8470589d31a8a235cc9b8e3e8eef07dc100805d1c791d5e3a58e428eab1d5472283e521d11d5664483e507ba0f847218cef181a1d2c4b58d4505e20e1405e83451c790d5e1ab80068e9720bc7204743848a1d6a23ac7c715cd01ae23a802c800f001c0354275800e09d2389c0071dc904de00381368df3001c4494011800e0042339c00720a5179e0038f708bcb001c84f4511800e14422e9c007327d17460038af68b97001c5ac459d800e5fea2c8c007226115ae0038ee281ef001c07b4559800e2e1a2abc007154d14a600389be8a0f001c2f340ad800e02b2271c0070ab10fae0038a5480cf001c0334069800e01a21cec00724010e26003918486af001c51a434b800e4282197c0071f810bb6003907a85d7001c82842bb800e3f2a153c00715150a6e0038fc48533001c6a94245800e3e7a121c0071f09) (q (ReplayFast.packedGroup 6 0xc043cf8e990bee2fd472b97ad07e100d6007815f0012366c04f806d00b635341788bf51cae186c38084d10f3e0f541c299ed12fa25ec46e889d063e5b840fb85013492026c13987111f49003e04f805b0a96003c268861727b2020c13983e10102627c234891d006a2374c128a750e223a32040c09f27b238cc04f8083001e016c2a58617006a608c0b7952b0f0a1df43cf846900da0204ae7857481030f8413993d90c2e11a438084d10a9609f43cf865b0fda23ec47b950511ba609448b95b12bd613ec36b8711304607dc0ff809b0102036c0b782ad013a54acb27885105de1e1418088d5119650ac35380fd0d5a1f046b640fd8e02134430b846909f612ec7458db90d71020e04f93d9001e002413e806d00b62a7c551813f1b8500d6234879f0cd6247448d883d2a0a23e44bf95b10af60c64286400f813e01b402d8035001e19b401a879f27b23824041883d12fe0a2a041c27f006b18640f5400f8012360404f805b001e0f9447b400f8f3e4f6470486ff001e19fc1f2892c801f4f6470486ff0a961e7c2bd85750cb60c64188880512f6356c3db855f27b2382437f880512ea245c4bd82c507c217542a5865b0fda6004300816f0c4a1664a9593bf1bda62e4bb385e68013027c036805b0f3e17dc004866f001e25d401a8de127b23824c6683cf100900d6007897511ee236403680090ce2016c0ff866f006a0bcc04f827d0f3e19ac268822f026a152c30b95eb1636080c2ba84fb01b60c6425e80fd10862a34b82809d01065e9a07ed3d9174d003e03680090ce2016c0fd866f006a027c13e866b122e003c26880fd165603fc09a861b079e08bc83194a512fa05dc0bc854f023903fe07e8b2b00b601b404f8009001e4f8433881fb0cde00d4179827d0f3e19ac32d87ed023203fc465854f0aa217fc2fc813509a20bcc1e7822f075a25f4137811d91ba20d427d850110a2036c04e40ff9656134448b8769026a186c117860712fa05dc0bc88dd09f6140425d80db01fe5c1208cc0fd1656016c036809f0012003c26889170ce207ec337803505e609f43cf866b0cb61fb42a681351196186c11785a50c0e25f4435817702f2237441a84fb0a02214406d970481ff2144464883510d61464348849681fb016c0368009013e003c48b98e4801f4f646f0866f0971002608c826918fa049c48b811904da09bc36986c500b60bcc04f827d0f3e19ac0048b2b164e04d430d83cf045e25f44bd9505113a19fc192831f08c6054400780ff01fa181a007c00f2e15002632d87ed0a9611a430b8af92b622c2cce288cb0e2624d42cf88df11fa13ec10180db0012455208cc05b0cd604642a5815f023a25d415c411d8232152c0af870109a22c9c59585510a9e016c179806d0f3e19ac32d87ed27c2253c09a861b079e2e4440283ad12f605e444e8b29064a094c0a8811d10b221dc419884b0d1e0d2416182308233016c179879f0cb61fb409381191195049e04f805b0cd624b44ba81272b620ae609a822f8c360f3c28641279bc2049c0f5d3d91c11049e17983cf1109046602d809f0232245c3db806d0cd6196c3f684d10e02253c346812731ca04d616c8e56824f1c043f6865b09a2253c390805b122e0bcc3cf866b0c360f3c286860709fa25f44bd817702f2541444e95b10cfe0c9418f8b2b1ca2118c0a8811d0d4e216411181eb106504662fb8de127b2382437f98cd0029027e036805b0f3e19ac32d87ed024e225c2a5813515b62b5c5fe8d810e06080417983cd04ca135c29b900533a20a4c128834d045e027c08c8851064a2a8443d889f113205dca8293e1119619fcb3a8465106a212c1aa82b90b8d14de1e682f304021c0c2a5879f11060214493889d12e225f433f8325063e1edc2b983832af250d4704434d84ca0f3417982010e06152c3cf8847106e214443b8537022e1614149888310fe249c44e897127c20c7c1d6967502f20d34c7585c70cfe213423288328b8f1a4c1184585845e027a29bc265079a0bcc10087030f3e2a8499a8179013d135e2a584bd096e1abc35a87131c06381c30c87af1c1108be1e6808109ae1dda09ac66b024e225c2a5805b09a21c042348617045e080445799c5026a24d431285d511be1b2c27d422f824e2fbc02d866b3102225a093c127045d0f9648b827fb13e374a117c53717fa016c6f0866b0c3255e44be80850d8d049e02d8127182e2fd472b861b2af225f404297cd1921049e036805b024e27944f4813f18760f9411789e913ca185c234870109a21e7c335982315f2285c48e891b03fe12f446e88f90a0213ec10180db10862a3404e80830b0a1d047a2413f8c2e11a438084d10f3e0f54402813f12fa25eca8288dd11f256c42808ef1040607fc04084bb01b653a2093c05b1de608044578af9161624d449b816f013623f44448b1b2f9a045465783e5034501b6093806d00b609fc49695cb17fa4f64bf8427f824e01b413f855f89a6374a25cce090c32005213fcde104fe360425c853797ea382225cc917277618bc6e9427f8dee196c3f6899518f9079631599de824f049c036866b05b21cfcd24406d80b61e7c13f815f0e0212e472b861b03ca0f54402897d2a0a19e40fb815f0c360f5440289751caa01b460b451d87c25f4a036c71102be186c2fb806d04e60f84be982b5251632446f283ff02de) (ReplayFast.packedGroup 6 0x20ac7014125876a17cc2fa85ef0542028c32981970eb6172c078807d123e07a412d8195048209ec02e8f8b2bfe1294c718041067e057c7c3812502a208d42b98fed273a05ac21784f0846b3f8c9c3937f046a42921dac5f30bea17bc15080a30a86091432297a909ae13cc3bc83b489e717d4c82995d0be618343c8902104ba3d7c0fa829a876b028c15085ef0bea17cc122864509ae192c279818f2e4e5e640c886ed076a2ccc36c844b22a641240e3924707663f44c27974124a63fa492e44f3814617cc32285430c9613cc0ce962d09fa3f8400544fd8c8a028c15085ef0bea17cc12284d70c962d5227dc7d90ba21f6c58a44f38db617bc08086450c9652d400544d7af52192c88b86db0b9600443a8874f1d522ecc145902109761de426b819d0202002a26bc18f2e4e2f241f683b319ca015a25dc60f031e2f240c183ec8973657430944b38b96653224bc5f50be6172c5bb86452f5111967398e7d12da38021b7c36f1881118e23186310c6e3062231cc290c563082097c6572056061c30940bb817604ba22fd243228e168c91f443189821d6a1a6c7c520690a8e3e8863f0c7a1fcc312843109a20d3422f873928820fbc2318c9709d207940ba8921298657bca3b8c4d176e241417c82110e22073c1c882450b4e01245bb83e9054610b2231c4630fa2117ca2083ef0e7e189431f834d08621344232874a85471ea409495530b1e0d0cd0f82a31f7202540d144658e720d1c2328b4102925dbc1e385470c8233fa232c0830dea09a40ba854d03ca647c48c44638fa2117ca2083ef0e72189431f834d086238646438d8d0a9a09a456883c501d60f241c88c070e220844122875288bf189431f834d0862134422f84631c5e321c6c686fb0e52079448e892129863aea231c63f086218941a6845f09a2118c65584e903ca24747dd89c509125454cd344638c7e10c4312834d08be1534231976f1b7d118e37d8f3901061d746cc445f9cca386464b8da30df6020a1a6c43109a21f44be595d312d6575420c830107c205bc2ca873b0446117c48e86090c0a5ae42a388610699117ea1d8fbb08ca118c732845f192d11967178c87180e0ffc4af4463a97e3eeccfc8e871952117e05f8910886337442568c7b017e15341ff8f0b2f96574c4b5841907c25494172927520cd10b6877842d1bea397c7108c9f1b5a39cc73684cf017e124439a82690a56531ccf5442d885a38440af8d99191e39243808082885b3c3c39c873f0a961d4c37a87111e1616c448e883d0e9613442168269169e3b0c716442daf5e2eda0cdd73f2bc6066a207c7390ea61c447bc440d8e2260b21f8c73929ea1f1405184c304f63b5c50086f887cb20b4be78f58879b639c3ad43ad80ca1d6a1b6c7bf21310d7617a82690e5e08a445989592cc6250c0dd997e86ab158422f434d895a185c71c43498e0a13442d9432586b20e0c634431f91ea0a2c1e0431384325264015847f257905567288d9b182e35340aa8c90818f031cad842d58fde23ca0f1c3c903c50ace15982d4862364f4279430f8fae254a182c4111a51029e25980a685b319a4d2441778dbe05da112c7c1044904263fb8f1e81bf0c14013810906f5016606f805885870db422742b99d0a003c73d429d99ba35fc2068c7a84734d949b9918f222a4d7c2b88238851b349c2058c5a85171df4814427f8626270a133c5f30fc9095e0e581cd2021014e029858c84a71f0c1ae424f95922342118c5e9217d081e8c091b122ae09348d284bb04fa3b54118807b129243243a286bb0632251c438820684634604c489157234a46c48b382ad117e1d24bca8d0d0632064c864422f88864602110cacf2cad080e0ad95bf278507feb6f93fd08f6009c368980a83f73a2c30e8e5083d707ac049861d1ce507ae30b861b1c9d078612d807c82f31cfc02941778dce0a74045413f84ae01f2093d33322f20724841411d9606435a08ccfb50227044c0e181bf2025044e81381c9226503fe39287271c6503f629a81330c6a1244405409f8bde024a04ec40f1595020e20584d30c5e05d4cf0876d0ec21d9c3b79850810318ec9b797df0a25016e6db93e91b85003e00782a1001100564ad893c801f003c00a800900b602040038dc08103001c036c82f1b85016e9ec800f801252ac02d806d001e152c3f682e52ffe020430c8e8d195e1ca413183d31db2134c7194081a95608043358a13250650b410f96b704424aa4015802703c2093c968807900ea4bec241812b25ca4bd487a803708ca17a408b8315061e020474697751ffe1f1cbdd86a88103080432d9579110a25f446580850d2640141318267045901b600a8bef18720024a44882f1875016e00a8ccd0012522401a4015802a003c004805b00da020416d80828103003c00a805b01023474a55800881030024007801500b60204041d4ab18750206004800f002a01b4be384310ced01b602d94ab1d19016e1cf866b14261bfc30c85e1100a25f4042882f1a3630e47a282f304ca2cf4089842d051900569ec839f001e00540078e8d0dfe186442a4015a7b2196c37b8015195e678471940158dee196c30c8015189e678467540359a3620bc68e400f8cd604d40078d9b0dfe196c64899e11c25003e0078c1717ea395c37f865b1c262afc648400f800e0026007815f0012366c02d809f006a))) (q (ReplayFast.packedGroup 6 0xa843ad854309f63da2017c07f001a17d42f985cb06260a842b398e30db6028c14b802f0c8e192c09f807b01e25ea413d80c90ef2129402c833f046a15cc7c38101030e0c7c2108fe480b35ea40c49833063e0084210813d1fc900be14b807f001a17d42f985cb0626159c36d82a10146413408083af013201640538639005e602a053d11718e2108cad586df0a025accbfe81eb088645b202cc099054200342f985f50b9601fc1d786db0ace41340808297059e0c4c88b80a30e7e204c3e294412f5225ac09783ef0c4a19143d48ae1023e0fc4033856b0a8e235c06681a1042605bc02c861d0c32104c2568d2f1b9204cc217917a80b3159cc7185d508ca0164221826b1d4e31ec5fd8dd11bea0a0448c405996be20c44c88993151a23c41d681d901f20164053853909ea3f621d6d2351f565d8481d40998db600342b382a100fe17cc2fa85cb209a040414b8313222e028c1d687c528825ea420d86250c8a31c42168639046602621d6c3af08421a1c1d643afac3e544c0d043ada09a159c469916d0a02403cc2a818d08864f5c63891471f5a48141448eb4852f01fc00685f50be6172c1898567222e1b6c15080a315224a2c14c814708421a1c82688d3020261540c68c7122da10f44018443228e3eb49138eb505120cd490241478be6191c32581e1027e01ec145829b11ea07d2092cb150339041e30981070ef61e0c2b5819c80ff4a2c00683b50bea17cc2e591170542028c03f83ed025e051cb9f95e3300a0084c19902b033a5dcc32387790249051e00685f50be601fc88b85cb07da04bc1da80a3052e0c040a383b3075a194c092807d00f61de481084ba875b0c4c150856731c617d405186470c8625dc2b98b752056041a14bc00d0bea17cc03f91170b960fb40978423028f028c0a38125292a1de20a3c6470c86060c539412f86260a842b3800d31c6028cbd4896b2ac60a5a03fc00d06260a842b398e30db6028c1ee807f0f8a510408ec9a9083501fe1ee85f508421a1c6c8956300fe191c0c5811880ff29cc237818f0ae60472018c2952dd20eb2006c2a1222e159c03f87e5072a0e5c12286572b7e0d1c18980a30e7e5da43ad902b006258441b2961500020ebc0978613251606240c5818300aa114c7aa97511e92051c88591051ff2440c878851b00190ebe03f83af014610fc4b58642887f445c03f87e5072a0e5c12280312c2a0ebc31295bf06261084216c5670542028c4098097085900c603f87cb075e028ca20864300fe1f941ca8397048a23d43e587dd0efa195c15091170ace0ebc387902b2ed256fc18980a30e7e04bcbb8861300aa0e04b5f8189031650b40188f552ea2114c0a3910b220a430c88190e71f1a441c126843e828f15bc8bf908b25264cfc9a89347028e09347c7445388a615bc6418f8c88a7422c06a9346875f01fc32685430a8202e43f241eb8ace3c3c5b083af0c2e13b40f58e5f1aba309c3ce872b0a9261dcb3999cf1b590ebe2568df51a6a38041d7872b1afe673cb3944138c3a18641eb8bf6848305942e998550971039e1f6904c80ff01fc2a085430fca174412086510c4a0c4c150856731ce028cb5394b5052e190c21180e708262b7c5a6441388de15b427e40e7a22e1874211856714e6114c209995b08de15b42b480e708d23d4c6b287eb0f7a21f49f5446fa30e424c0d7923c882735bc7348e331d0a32bc09980bf338d0a5e1898567222e0a8405188130c7a025c14b861709da357464f8e2108d265bc05f9014852f12b469a8dfb19ba1b346fa42418fca01fc32497a90a861504bb491170542028c0b48f5f00f609eccae860d09e101fe32b807f0fca3f3c3ad407f8fca195c03f81fb8eb61d4c3889a1e80ff028c32687390542445c32b86430bee3cd439086e507061ea476b8f010c4a075cbb4875b0fba0b3cd0f80f10f6e0324c86861302de07ec0c4818700fd07ee2b3861d048207ec6579673192d07ee14b81fb1dde370a14bd7572ce61e1c6c242419ade3504bab8c5a80ff140c14b807f048234ac69b975718a5090620982290481104e4158c7c80ff4b047e390f32586416406a807f0c3d0c4e02e8313173a1f9420986570eb605a4d0f957f0455104e2a1856706261f940f782a1257a150423f8025018a028c3729769173a11bc1a286431e6a184c20984538306140a14bc50d095907be02e825d257a1b6cba285a701ea15042298ac90ba20a5c0f744138f4a1b6c23783130fca04ec02e92bd0ace0a8423f80292cae104c0b4811d0ade13f6cc0918c882701743f2825d00a20122189c46f0542159c95e97511e1a0d1402e9117014617d42f9984f09fa191401485a70eb6172c12d8fb9062628b44d4944b0a263cd420985370dc613d47c08f97035e3eb2209c4ad082637444158dd28827104c29a85378712140a29ac9ab1056200c2248e031a6e31f420283891b01144e02e846f0c8a1d6c2f9825b0542159c2fa85cb062626a495e97511e1a0d1488b80a309e313c425685010a1b104c6e8450190566332209ce091a6a31ec2098e0089e3159c280446f8542159c95e805d09ae11bc27884fd0ca601946e38e9b076a18e2280c6170c3a07ac72f8e7b193e38842098d5c89fb017432581e10eb513c632887e504ba156226bd84f08fe1314326442f8542028c25684911c0218646f88a910483) (q (ReplayFast.packedGroup 6 0x1960178043135a195c15080a30e7e0194068807d0132162434596eb097a12dc9c5404380863e8204cc0d1135a18540d88e8f0676212203ec73f2ea20f3430a866b1e62583a032c9ad24ce3c9490f9047097a034cbb288491b9a5d4465f4051805e028c0b2807d0cae150c2a085d10172056c032812b30aa0084028895480cb0a8403e86570a86150405c8165048a097402e80a30ca2445c2e997690ba21e9c3ae80650b1501f604c81870542064c051820302ca00bc36d873f222e0654bb4807d0fba40d4196855d0efa0cd40148021090a01440738107179a033c8c04107add2004c12281fa81cf0f041399a1f3209033e021929526aa4d347ed933b211a0534067833080a30144062407d80a25da40ca91170132061c05187c501ce1934815807c820347c40de936c81cf1e140c387c50f960ef40b2802f0146150432482450ba209043bc96e901cd026601780a32efe1e9c04c83df032a064c0c387dd0eba5da43ad995d320a1e143248613322e0f043bc80e7979a4d4a04cc7a704be02643ee40318e220ad2017c019005e039ccde402f806200bc00c85ef0a8615042e98a8081cf00bc018825f003217bc3d3807b0fba176404cc7cb1ee900c6018802f013200642f780a315ce1d74bb4875b32ba64143c287cb2a6e19240ad860d030e06541e0877906d23f92018c02f013200642f787a7054203943ee875b0b0e150401897150901026601780190bde1e9c88b82a10146195c32885430a82174405c80310afe01343ee875d2ed2161c032c481004a056ccae80c500ca063c03ec6130c850196b749763034201940c1864280cb2f34281841d22d900c63d3870b206a5c4c0269536805f539400cc00d0542028c0af803104f63c34032861b01262a4403e87e500325d0422c8099005d01f6018800d0542057c032861b01263c3413d87c70db6028c03e80cd01ce01cc07894290cae00bc3ed844e81cf0334206968e819b3c3413d86db0146150c2a080b9093e4d8422c8ac880fb00c413d82591e1a028c3ad84310a8602e440a406580623c34244800d222e039c72b812f00ca1d6c708873101990196018827b025e096400681070126445c0738e571e1a12243e380650fba1ea47088cf50e62033432b80f102010196018827b025e096488b800d014638e40738e570f76088c39b85f301ee019403e8c150ca6323c31289d4825f445c0068031014638e40738e570f7609ec11187370fca17d42f98e11096618cc60a89d5191d041e006911701ce395c0518e390c5215343dd80310f8e1cdc2ab8e490cb609ec1118403020e33d43cf8c8f0e662754a9c8c1505223662083c27b04461f1c3d489a90fbe16a46a58383121604cc76e40e7801a445c01887c70e6e155c724865b014638e478682a115225ea41f8809305461e543d48d4b074233d2018c00d222e0a8405180311c72039c0838e570f8a2a44bd4834501260a8c7248d4b0d9a1f7c3d48cf4820f445c00680311c22445c051800d006238e431982a102be133c3f5810701ce393c3df865d0eb61f942fa85f30b96323c60a95fd0e12501c4c5410781ce445c051800d006238e472787bf0542057c2968e11099e124439681071cae18cc29288e51f761f9414594cb28be262c2ea99f9077e16b411183ef06a6588c6a5410781ce5ea432287e481cf445c00680311c9e028c71c82a102be039c04996190fda1344083852d0a86150405c85d11c22352c67a862709221cb409c8525019a17544728e57069a44047244107801a039c04991170062028c71c8e4f0f7e041c6a58e1109221cb42eb86a5191d041e00680e701260a8488b803101460e5408380b50c9a0a8c3214107801a445c01883930f96115c7248cf50542057c073809309a21fb40ef86530eb619f415182cf182a395c6478b5107a6098c76c40e7a22e003401880a31c72393c5488e571c221cac24880cd01ce0e4c1cb83952056029c3ad4101801a445c5488e570706051405a81d72ed240ac3ad8613059e05bc2018183104e3662073c031001a445c5488e5701463a5a066c2a1001a057c2679117014638e4319852d0a86150429280b91f76352c4c58a04813340843f2828b0c2617d40c195e30842561a03fc421086900c600682a102be186c049803120561d6c03f825f013226a41cb80a7814e184cbb485f3028e041a053c7cb1352115c3ad902b1522445c15080a30306578cc2a8421014e033424281010be6051c2e580e68203195c2658558819b1f2c015835506f61df49e740a78f96129c261802b0efa0dea04cc0310eb601fc1c182cf20560034150815f0c36024c54880990c22184cbb485c32516108c0a38a728133186c0498705030602642678803105639446cd8c911a9a19741c340999c1a34e46c18eef18fd01fe018875b059e40ac00682a102be186c0498a91014640843f2828b0c2617d42f997270306172c210958710560552018c00d0542057c30d80930a86150401885f50c8a02d414d807f20420a2c00c860d1f9a096c378407f8a8602d4322801109e500c600682a102be186c04980a30a82150c2968a910fca02e42e8882b1c76384c7288d4d19ee133c3968635092257a4bbb8524805f4ff4a15902f1e190036006802f2f7a00bc0068031076a1d6a00cc75b32ba0062018c02f001a00c40178567001a0a5402cc5f30db6) (ReplayFast.packedGroup 6 0xa2e208872305ea328c1ae822911521d1cceb42819302000a128d525207a0ecc81d424982de4dba120c141028601d401394310d4d08fe20589cc8423102c108423d8f06664a11cc3f52f8d08d634d822b920e16ba110c62b0f861fa43ba87fb03dd084610888b9123a37a2108c2690591081e17a83fb0a9a18ac0ba896f10ca1b22009d5a7002500a601481210905080e65f856d0ae643720ffc5bd03fe4e342b9912883ff15bc0ff4003ac36028c00141ff8ada4472001c63b2d364dbc2e29717000651920fdc0b3178d07be17a84070a9a1a7c0f2854d326907ae1f3821126221c7405982bb03b309c42ce41bd990a329c0dac4d30922189c4ce96b8803b198c08c801d206506ae0da81ab204506ce64682d1182506c61728f1b067e2e0431582b2833706fc0e1901a831f0dfc0d24169ae7e06720adc5b507f105663d4855282ab1ea4194879282a7040c196414b817e362a0a3c1471aa2052c0518d62828f052c6b181471ace054c6b2993d1aae5dfc6a38549284e0f143868d3d27b252b416598f71a41054e0a58d63028e359c2cb82a1046e5ea45488d3107de189469e8d571b7a2474a1d8fbb029a348462b948314160b2c24882911ac105361e58348829720b46b3882f1aca379caf24147a22e20ac6b24123aa7602cc865400580b21d6c0a5812905f6016400288f507810016002803f80b223d44d48146800b052c091818d000a066c0c1810305f604e402c873f0f520a8439c896b29ea08dc1a287c5279e544c01f8c1b0aca117446b802b149e08f49eb802f029a110c1f1414d84d6498493691fd166a2282002c2fb0f521fdc3e480052d1a16e43ee40058f9206cc3d482fb0fee3d5c0a680051e1a108c0ff8393061d0536adf842282970bec1a18fb90349051e211933c827f061c578825d2a2d016602c813d8736048c575405980b230ac122405985f60164a8b834302da0974122405980b21f2c3e28423027901663d4806905f60164a958273047d016609487a9027a04fc534818700b21f7a09fc2790772192c29e80ef034104f626482fb0f5234fc99e813d0a86019cc82413d8fb20cf408999048273097c443412f8ba2545a089c0f52d3d04260008578820f147c28c909481f739e40078e8281e732bc05f8e3281cf044c0e581cd038a401a06ec1cd0396406a06bd031039244ea06ac71d09b1034e0ac8151224d034667d8486819f033c717882d1c65033e417882b1c61033670c882f1c2d029e9bb81c9213502666e0882b1b7d014e61c882b186d0146d12928906324c0a024c27300a20f043be80492faa1e140c9830906020cbcaa693d9285e014cbe8851d0e2e02640b497470fba22fc32585ef0bd2207cc7180a70c5a28340df80a4814f09f421b80a71d26081c9509353225621d496440a78cce0b6428086171ced026602988bf0a3a014413983c127b20cbc3c2881f317217a404c80a7088e10f496c40998132029e032878081334b4c220930480a709cc02883c106025f54029828a80fb186430d815e80a705a41154051831201260248183065d01260248273055a5a840848f7d322e01440294065905e18b2029c0530bd21de2029c05300ca17bc33398e3067d0196325838c80a71fdc25580530c9617bc11081a480a710dc19f8e051056381a024c64d0fca0ab4b5082731efa645c328807d01e601440848929067205a41e08049098a060c0bf818700a65da428b877900ca3ba416c8f9b08824b9a03ec0f304e61f94494833902d20eec0248a1f2c910196a168ae12b7e1f1ca00403380660c2c6fb40518f8a2f6440f403d895a18d46e94009801237f201bc0010fc900ce31b84ac800300dc01980012f521924207875a806f01445404033806600040b48037072a091401e873703f500f60198037072a00040b4824520561d6c053800102d20e5401e4037800205a4bb48051005e0a840518ee714ca5d1c11596010eb6657413d805d0c921294c73860d0ef24e3c9cc91af22564e8c749846c806700040b497690db6028c3d489a907323b5cb0082450eb640ac03286132bfe3c0401b8189006501960008169073200f612280a30c86193201bcb0d084500ce0178043000205a412f824500f612a40289a1f04fa00cc773830d1a7e140c88a909b26da4de496293731fba054c06a8249092900ce3e587dd0efa0e02000c6570a86150405c85d100a25da44e7800104be0334532874f007a07bc01986570ea25da44e782a10e9e64040518541094a00bcc1b803708365f242818238806f05bcbb489cf0cae028c2a084a50ea20a843a799010ca2189488b85430a5a00bc36d818307c23adc0d284cd01363ee401b806502be024c2ed891d11ba13fcc4e87011c9101960178443197d00de94a9355269a460499d93411eaa3aca019c0510cae00043a787510db60a848608bb30339000632b85430a8202e402880a300665e64b53802f2ed2273c00082a1135a00dc0329267243e49b48a8825101f64864928807d2c5a035a032c02f00ca46ac0d391f480cb00bc15080650896474a032d6f700ca069c8d84065948e094406e807d034e466201bd0df2192069c867403380a2195c2a1854101725da44e7800101320192000c02f054200cc01b800122365d4478640998cae150c2a080b901465a9a032d769139e00bc0a5802f00ca094412682492299))))) (q (q (q (ReplayFast.packedGroup 6 0x39ea1c3c0091ced0dfe0048e8686e300241f64369801232e21afc0091a390d760048cfe86ab00246844353801237421a6c0091c090d260048c7a867700246fa4339801234d2197c00919b90cb60048d7e86530024700431f80122fea18ec009176d0c660048c1e86270024603430f801230da185c0091bf50c260048d0e85ab00246da42c98012352a161c0091c910afe0048e52855f002471c42a9801233d214bc0091b310a260048e1084ef09dc144935f0ade4432144c5710ada445213bcf3b26e5018e03182770a220f0c26f84e1061200b204cc00900da0262143c7d52b8a5cfc2109422850b0c0cc4b426b8c7e09ac2f4841b217e0d9c3f2426b8bd218fcaa087cf13420774135428385ca03c4009426b9dea193208dc6350be10146028811a84ab22ec4ba883d0551054e0d081a50222054a113c3e301b1080ea5a95ff0cad074648e89211f7621a4ab381d10a5a128a09fc009027e2f7c4158bdc827f080c004813f17a22f741e5997d17aa2a44bd48bd70c4a09aa09fc00917ba08ec5eb822717aa18ac101828304aa09ac1ea8bbb000a0bec02c813f03be1d62141c009040608ec5eb822717aa18ac5ee825504d60f545dd8a6900b223d2135c00917ba0a841a28bd31dbe051a12ac009040608ec5eb822717aa18ac5ee83c507ba2eec3cd8cb705422f4a11dc1830fa5089ecbe820380122f6c4178bdc8103178c04041378bd218ec00197df0ab61f5cb4d85c90c9a04dc260950283c7078c1018fc905063efa101c289050e49ea0f1d28d25ae0a147eb4135955a6012087c009026635ba083c009195e35bc3528e8a820b0e2cc2940e18a921e7416a40a99872222c741409f936e041c84b852326c5027668f8b111b5d016e39b84b280130024113809f007200243e28f590dae207c3d1809d09f22fd41139921327a1fc402d81110f2650d41af810e80b74f64c90800927d21e8ca5587c5222e2fd427c83ef00b61fc404e809f162a3d6436b881f0c8a4f3c1138a412efa2adc0ce86591475027eaf28008813b1d74004405b99b635f46fc888b17f1015e2ea8296801f05842dd816880134fa43d194ab001217bc9f2977f0afe003c32b805715ce01fc2734057a9ca0022007c19527c9002602b94ab001e4fa4c9080092956095436a400fb242015c9f487f9013a027c0078d1117ea620402d409f813a015c9f484030c6216c4490883d2986263441687ab17ea027c77d9478813f1e8c13087c70f5e23846d9409d80ae64849f487f9026a3bec20194ab013e05d4a3c809d32d2006441683e51b9633cc72385e913bd027ec9093e90ff204d45fa9117105a365a04ec63128f253442ed4057a7b2445cc90805727d22fd404f809d1a1630a46d782391cf10276201809c813f0abc681409daefa0f14a558bf527b2445cc90805727d220b46128d071cd636ac18582c9013d015e88b805680d348ac22592d080bf3e447e1405780ae017c0c5977c80bf543432387a310121b74bb4861280af078c02f93e929561fc4082805726de43dca86819d0daa58b4034865731c628ec3d18b3a80d304140ce83192a1a43dc9ec85050c8a448c40387dc80af4fa40f194ab27b208ecc4d805f020a015c31d882d00d101fe03c80710a8901a636a862500d2639c322840332423d6403f82031b2e391c4ef97ce80ff112c224807f1b2e2fac6d9846921f20804b5b80a924f901fe03f97cf183a412c602407f813a0c7471240698cae638cbbe819104d6112c0704057b1364f643288057275205b403f405780d21944c4d84210806015c2f49a1280d3194c328950f0fe21e8c2f4806918625e641b0410580be6484a5587f1057e615409590f70f46041215fc167057d08eec4d9921222e4fa411d8ef71a1908eec909117047620b4664423b8cb664849ec91172efa0f147ac86f50dba5134a5586d50476100c132882d19fa18dc1d38ce6847720b45e541e39eb208ec18c83c521ee4dbc187992127d24f64c4d805f112e284c36b86f50e1a0c4c32d831f03c62f3c5f78c0918420bcc1fa87ef058630d43538bb904466672161c6ad1e25078e16d81e305863332189cdb706260b2a18fcc391b821dfc68d4319901a651c407423b84765df20f1c77f19d6078c627423ba22e0c3c1e2831927b26484c4d93e900be225c11d8bef1b82333416d82c392e6098c274423ba22e0c640b7830f27b26484c4d93e900be225c1fa823b0efe0994a3b831f1082346a11dc3f50fde3d6436e944d0dae1e8c32d816f32424fa49ec989b00be225c50987f1179e308417995ef0a9222dc4b8823b0d021edc5ef82c318690c7e88b93d932424fa47a28f590dba513436b87a3061e626c02f889708d2196c0b78a130fe20804a3b8d0111721524a8298772cd632ec68b87cb058750d4c5e86a71a4a50a41614319861e4f64c4d93e905964fa46db83139c52078c652430fa7d20c3ca558dfc861f648418794ab19bd017e2f793e50f5a017c517430fb1360c3c88b94ab1c0e0edcbe38d80861f4f64a558bfc86170fdc4168e6b13be341a164c77f2f8e37ca0b4d5e302d1080e1018cbf249e15bc86c42b58f96180c52088b506e10abe6d383f5055e59d445c943b1932520c70e42afa7b20b2a156c48d1c4218c471942a3854620b44178e7a854739e44158e7680db20b403642978f7e0aba148c2210261) (ReplayFast.packedGroup 6 0x38dc7078c8d01fa39320c7ce5d193a387c07e8e70828b04c402680a5047655a40a284ff190a325465398a313e612441a8891a828b1864098818f1c2e38ac3158133045205141ee8c41042645720c7c6190262560c27e98a30e6a02fc48d89212936532c43486c3031e0bec1ee8c4104265f940d98e630452417a0d9c1332c06110c808418f9a2603f467e404d814a1f1411d87f30e76533caa095d5048208d43ae804d0d4d051670b84bf19cd013609889b5036601341ab814500fa666c0494145828a339c67e8133203602fc625414587aa0e14c0a86a1260501361728409052a266c7738e7f04b201347b4818f028906ce1e283b307c20b9420483e314da2e0430c81b28813191c0ee97470fc908d639d95d50f8a08ec3f983dd15c21a9c9ff8a7909d604a446b41d1905e029626e80a501f317a420440a589ba0fbc21487c5047608d40b783b3276a549423280f905ca12ac281850d026640348b080a50c6a02fc23f844309a61b24aaf96b8814b45841c684430c564504052916881f311943e284dd046a549421493b5076605bc11d835701f20ee4207838d06a600e4315854d09a2182448d88a72bd2157422940f98c6a07441db847f08220d242a684d3026614bc304892110d21b2422180f90896547c8b041d18c6a0fbc05f81d102620e1c09995710f1d074605f83ef0072074424184b909ce0cec282852f2a3e40620e8c0bf0c6a153426981d10c11119611a952504760efc21b845908ca12ec1ab84ad1e721d7415744bb88ca0efc16b80bf05ca0c6475586fd157d08d626e83ef08521f1411d84f92a560b9425585010406140c2868235019a10dc23284bb063114362078411090604fc25dc0bf0dfa11be1318eab11b508d617284ab0a02080c28187c3026611bc780823507f2101c189838d04521bf43f692a9239217f442742358a0618d428280bf08fe0c743f6854d09a61bf411a446f8e7655041208a6d014b1924052423588de12ec11a4505a01a58443f2450382620ee41df83b707b604cc05f873b04824032280c5d51bce04c41dc83bf076e0e1c1878aff2b26520a27cc4290f8a08ec17d84f91bce17bc09883bf070e0f6c217998f0d9a0eea26ec4290f8a533c410882307b61b9c01c84dd09f20f0a26ec8230f8a10a4a6783db0072080c9da84dd09f2576417284ab0e3d13e63be87dc89bb1f140c595590fb910a63e2841906025f2cae99a23299e576419680df03160b94255871f300a681c3f243db87b60efa204c26b1edd0f6e09883b7077203f41bf434b87ba0012196cd492a4a0f0a030c0610a29086e01d8d8110560cb207ec2290e5e03f201dc34b095a0cb43e2821b1afa0d146bc87970dfe35ec0178d711aee50e441e897f100a0f5c5378be10076125cadf434b8c7e086cbd48d7c843720bc19640ab84125e6a04ec0ab06950066004838b00b236bc1e5821b1a160f6c6af809d07be00640518093315a39821edc21b1352342a02cc05900110a0ebea8d3f07ba0a0a02cc0590436342c1ee87a92b7e00144fb83c183be02d202cc0090436342c17d98d109f20f7402c88c1000a04e40ef82e285073d44002421b80120e2c1868097012606c62f7803682d7124498b416385e262aa087c0a30811031608783ec813f46947ad919880cb077c0c985f30bde058c032877b0f121e0c1ed85d1204101962f780650efa1e2c3c28b8280cb191c2f781870c1e06542f9864b00ca006404f87f300721f14a7a88ff050610a45ec84870362086a04fc5ef0032191c30785f30c96002416c861709e6143cb2c84dd18b20f0406284210d0e027c06740658c8e061c307973f032a02d42f9864b02c6140c0b595ff1396019426c416b807219d4aff816b0a01140e3ad97a911ea172c09c83c1098a10843439330806700cc26c45019c3e385c31589ca820f0fb408383b489ff317464e44fd8c6a18bc72e401b8392006a27dc61d012513e621195aa86870e6c17a83bc86671e442b2978d06850a8e01180270dc1054e3fa98d702a60ccc0aa860b0339002600482a280db002403642ad80120ab227ac0091129033e00480ce80a7002402944f38012199a066c009019913c60048b6081e7002407940ff801203fa15cc00905710a76004829c851b00241464035801200d200ac00900290156004805489db002477444e780121732250c00909411386004903e89bf002449c44d980121e0216cc00905b1086e004821a899b002475e44cb80121992264c009301913160048bcc88d7002423540eb801203aa261c0091d4513060049806897b0024ce544bb8012669a25cc00932dd12de00495ae89670024b0c44ab801249d2254c00921dd128e0048ff4893f00245d3449580123a12246c009174512160048d26890700246ae44818012355223fc009193d11be0048ca888db002462644658012325a22ec0091b1911660048e1888a70024674444f8012368a223c009199510fe0048dac886f002472f4431801239ca217c0091a3110b60048e568827002464744118012316a207c0091a8110360048d6e880f002471643f98012321a1f8c009195d0fb60048e6887cb00246e143cd80123a2a1dfc0091cc90ef60048d6a8777002474043b9801238ba1dbc00919550ed60048e32875f002470443ad80123a321d3c00918750e6e0048dbe871b0024710438b8012)) (q (ReplayFast.packedGroup 6 0x1e9c2f784750002345c87e816b19d500fe1ab8059007e5f5410b8e0702de3a0c27182d90eca608c57c8469123607dc47c986109d502265e7803f187101f629f80b10b390016323800480af00341e28298801b02241ef807d001a031c04a80890f520f2c40180991056037c05180010032363c6d2805704c101f604483c515a610ac00680c7012a0f2c06680d700fa10f4210930a81af1c44059853d03b101f610d807d09f5003621580c7012a02241e580cd01ae20acabf8db73386003410d846901c210849af40e1b1c600da06fc7370e221f1c01b83e901ee1f7a06bc095079620ac6cd40cd812a0f2c04c40c7812a0f5c1e5882b17dd02561e5809504360334009882f0fe602243d483c508361f4417c83932b7e576cadd82b52aa6548c14285d5092e04540fb8d971b660e74ccd80c6812b033404483c50e3a02cc1538271073a1fcc3d487c529ea02540d081a30c92047c2ce40cd87ae0f2c4178beb32fa004c3f980890f520f143e28345148231c420d4089811220bc77c4089918e204c2628055012e125c0848cc080ff01fc81881c5213501fe0e681c323d101d64e5819b01ad00b601691c3208e070c935402d8d122dba00fc65b01c1005e3d282a10db64af402e9035098e2b9c3ef84572a8e0cda009d4cf104601fc00f87d12c86510431e801307720efc1db837f070e134c05f87bf092227cc4d282ff0446238c096838128ea0c040f2839a8027007cb21863d0fa2510403f94cf104600b406680171fa2004c25381b28027007c3e894cf019a037ca2096430c7a5d2436b807f10461fcc80781850112004c3fd87ff00ea14b4990818e80eb1c840b78169037a18640c78b65010601d470782ef05e616542c18ce708f66024859416984c2362c0da8da080eb020c71581ab1c2d004e066801f2c8618f43e894cf01be061404488231fa2129c807816f005a5104ba48721002601fc0a2819903a2195c29681bd057a67bc03a816901b106f60de8c9483a35cb406c41998dae1924043819926420dec085957b217a0be44ec8b9119cd0336016801f0fa25104b21863d2e921c8436b801300fe533c41195d3019a19240e881d3028a05d408591e883a7208ca67807f003e5d24b2187d1288218f401695d300261b5c39080cd0c92074440187ff031e25e4b2881d309d209840a58d8b1b4212440cb908683a7063cb28817503a6329c6428c95032e12448ed41d382ea102c0c791d9032e59420e8c6d71b56327470f81b3081602fc62c89792136425c84984ef1be5033606681d11b56327470f840b331107460a2817523d23edc818414589d209840a58d8b13fe3682066c6250ff6200c3ff80cd12f206cc0a284e904c2052c6c58da114e612443df812d05fd05165398175025a05146538c85192a124426987bf0a9a0e948f183a3208905160ba81450816112c8dc41b39b56397464e8e1f047e39c2066ca73025a03343b8876f0ed6063c6d58e5d193a387c7388df304d21244557822a831f186c63c821b0106373a08dcdab05e6341a066c0cd1b56327470f8e711be609a4205997b0cba4242066c61b18f2086c6e78dff058212b2016c01f0fa2533c41187f32c5a2574a9280cb019257fc1018023004201bc1bd87910bde06740d081590255007ebe487211046533c03f823702625a940c783db0026005c8a1801f005a200c22092de805b0f6c098802d1cc6410c6d0402d8a9a088409982611b1608a408d401f89d2088464a401780fe005a009c237002603c4ac886472ca5004e11b928b019a29cc03f8017003e04c4b21863d1fa2403c3e894cf01be00b404480cd06f60be41778823094e05bc31297492bda0b9408581b3078a0694009985501ea66f20d9d28b059e03640d984e9190a327464a83b71896134c1ec41b3836609840a58d8b316236820d9c269075622e4a1d956f1c56385c70f83b90f7e1fec563410b87fe0fd427440cd90460334af695e2819b208cb9f90c105c9007e03f8017299e208c1a393fd22860f6c94595ed05ca050406c880322da0f9c5f3834f003e06bc0e940178f8a510400b407f8e7e03e4be486e70dae5a94ac887c50e7e208c01c82030fe601fc0ef81dd0c92594c06681991022580454996af02165c6474a87a5004e06cc45f8197056106ce0f689e1043906660c4818b17b101fe39f88230072195c03f80f52ca502be1fd828c80ff1cfc41180390cae01fc0d996a50f8a080c06680af0fba1ea43d387a5066a0874013900f32260aac0ce40af8e7e564441180390cae5f2437386d70c4a5a943e294cf117e0ac40fd83c5032202bc28481990fba1e542c681450e8e07fc0af809312a2133203fc1b32f921b9cb52873f04ba097c03f81fb019906ce41180390fc903364118039299e56443128203019906ae3df8ac6819b06ac41780cd03a2117420383f90626102c14583c925ae06cc20741d183a213a418e84b704ca0f2423f82358a9a61220e8c0bf096e419a066c0cd097610da0d9d5bf06e106ae41784aa828b1a540d591b50d2a06ac0e0903681f3074400bc017009b03e441140178f8a08ec0268145068e106418097cb2ba65f0c19683c50316165411180170366321464e89f3194d06ce17281b3180a10d41689a070e3d06ce05f83ff05ca419c2258250802f0b9464a8e170566005a0a2c75d04760134098818f028a) (q (ReplayFast.packedGroup 6 0x18cc0c283870a9a05ac5d74185830a060c0b440a5830a029405883bc83131eec39883f7103106161db83bf07720e6c4cf8387030a0eb40b49525017e18d431e954111220dfc253949682d302941de83bf02d20eb4058839b076e0ee43e9899f070d05a61dc8169076e06161cd8731077e18cc3dd84031032261c9e28813014a0ef4b9280bf084210bc4c282232c8905a639883bf0c661eec2018819131650ec409813f876e048ea418de5061d046632d98fe814b0d1c08c80a5075904661df87c3068e204c31b8415076e57f44c393c502460e6c1a1811911cd048e1df86370f860edcafe8989299604cc09f82bf0a92048c2d7413f827e204c1a385ef0f5204a41ee957508465b1c0bf86728247204c1df83b9024612441bf413f877e10bc09f8169057d04fe2a4813e82d30bc420a81330f8617bc1dc958b1312229c5628358827f0edc17886370fd604cc3e183472bfa262445394cb2202328c2d783bb144a0dfa091c3b9075a562c4c494cb114e10543f583bf026618d43e183470f8e048c15f81690b5e1224aa583bb027e3c1c111842f06b60e0c3da416987720eb4ac58989114e10541df81330f861dc4192413f8f8e562c4c688671312532c20a87eb026618d43e185af1e0e122421786ab0dce12f405f99b103a9048e3e383bf02660ee431a87c3068e159c2a4813f0b5e1224aa586ab0776196c3ce8122827f0efc1dc8635057e152409881330f86088c0b4837f027e0eec0c283ad082a562c3988989147e229c2ea835b07061f8a0c2c13f07760efc0988133057e15241dc8635044605a4cc7837e827f04c409f83ef082a004c1d6413f877e0afc1dc879d0cb604c409985490c6a088c0b4837f02461f0c09f94b1114a5fd44b183870fd62a3c1d6416989221cb416e413f82620bc421787a905de0afc3ce865b04460efc1dc86350fee152409987c3024604fc24486a30b5e1e4c485845b115a5d04ad6835a827f04fca2d83ac827f04c4178842f0f52088c1df83b9057e152409987c32b161cc44c48a3f114e17541ad87c72b59048e31a8549026204cc3e186e70e7612f41d695fd082e02fc3f58987131a258c43382ef03aa05bccd94119877e0eb431b8175070e04c41dc958b1312229c08c82bf0bde1554aab95e9085d0466453956d0446532c09987c30a920a942d7837f09126852052c0a50f9a0f6a052c3b9077e04c405283870c7a55041ed40a58c6a004c1f784d3014a1fb409987c3073607bc0f2967b123504363dd848081e3194c74f8638816f04c4417840c81231f2cb3395bf02b62902023c63507d90116a5a95ff0caa01149458091016e011c97b8f7302324c8c2229268808f0114048804701e23db4086811984b20dac2bb410d812203c494580472bfe2862078c5bf12b90116aff8045008e4b1c04894b529ee257206ac495074e08041af409f8f4a0ae2043c169013d012602480d50232021c323864b03be03c42f9855904ba24a4b74850b024606242f485ef01723f84308841f0d0e04fa024c0d5010e191c078804881ab021c1f0864b0be601ec3ad85ef0bd20464043864703be15640cb818b01723f84343841f04ba043486580d50c2204fe16c84f30012185c40b4119823203c6078825f0169046632583c10eb6191c07c83950b01021e043825d0781014ed098052807b18dc01e40e589c20ed2043c5e901ca021c323811901ca17cc325807b0eb6021c07c84228233160420f4087810e03961ca83c0810f0614d0f80130c8e192cb008087102e046407284390eb600242f785fb05b21864255408783125afc043816f343e004c0eb80950316078c093813f10060c7418c995f074d0616d0f864b00261d6c1ff84ec82d70eb420083b682d328a427b84ef1f39042601780370c8e4d4a07bc4f5078e086a034cf0300d1038624d85ce81af1f0c46640cd847a5a0a053c18300c50256053918e80a7683c73340178f96005a00fc005003e0254417882b00a6028c1508c2117fa06c460b80e312f623e401b85d527561184234913e803f007c066882b0031033600f882b01c2305c00280d708c63c145fe82a10199038600f80cd003e20ac0708c2108c600141508bfd196e1e6c1ef8bce803f1d7400f80f701f220bc6098beb180a268c5da40f7b2fa1d7400f800501ee2ffc60087990c5632dc1508bf081ef007c3ae801307de18bc07b810917c60534150815e8213007c0028b5b068a2b6207bc01f0c5e1d7400280f7175a3c141508baa81ef007c317873900260fbc00280bf0e6a0424a4d852d01ed042605f8013083204fccbe875d003e302c3e1813301fa0bfc4a08c1081ef2d6c36286f5307236a2070c75d01af028c066c82f00a5031e009863f0bc609ac32840b192d603e200fc01f012b08ec1ce863d104a1f4c0159541283a54942538095105e2ed204ac82f01133014619828f1839016620d8012803f007c4d48058803f007c02cc813105e309404b809300af17bc084401f827e1fcc00287a9105e3094051802f0f8a0d1460c83f3059604cc414918112f60f7c1ee8093003e2f9201fc30731a100d617094de801b2bac1cc8332800b015c00683d507ae0f1401a88130f8a03e4a12803f006e17bc0028097178500fe006803501f2125c01b403580ae00341ea83d7078a200c417882b087a1ff4044803f006a028c04b8d0119ee) (ReplayFast.packedGroup 6 0xb6404c87a70bde30b43b980cf18b23b8417a80a50fd21f0c099918d2312463c766848f0b36124440187fb1e6e258c45b8989114a513cab28f83164255b41ac826d04de05c45cd803a8007002402583470005012e00f804b018e020402682d881035a6c04040c78096002600f8093018e0022025c04b0153007c049875d0011012e0258131013717bc3e58acc811318f45a996828097038402540538e763932025c01f1caa38dc31e95411c1e32347268635017e12443e997df2a4a129c856403b848e08b200fc01f01c2014a00fc04b003e03e401d80891b5668241ce87d30c7a00acaa084a704c2362c248952509d2052c85640898076007c3f9804b014a022464e839d0fa618f4691802b0046550425380cb194e32142488635273242b430e880318f24d0ccc9818b0f06194492e8135035e4682044c0f900260474044816f0fa6007c07c8e1f0e6a02fc134803b00260fbc0528d070236571c45c88b72876632c1668e710446615a044c2690076007c00983ef014a022470f8e1b000a61cc9fb88b9287663e2044c03b00260fbc0258567014a0e7431e8d230056008caa084a70196026c26b80a910f222c40448533019a02fc67397d707ce082c3688212819b029430e90a3216e11a431a8e248153373c1478dfe81370e7401180cb0c7a5504025802b094e24accd28d2304d2004c1f787f30ace029426d9993019a1e443c187210152022438383d112c222e4042943b01f6088c0fa81f70526026cc2098d9041214fc2f240fb87de2592054c4db00566354059853f30820834497824f03f500ee07c801f00260fbc0258567014a39746d0839d0fa618f4015816f2a82669464a8e631c2e1cbc13480bf0076187425684db332603343c880a9117250ec166960b04460acc059892f308102a60528961139230741538cfc8077012c009801f1cba18f407c8da1192a385c05f95411cc61974134872f073a008c065802b094e1f4c0b783ef014a1e643f490ab216e148401d8223059a22346d88801277900ee02580f91b42029400983ef003e39743e9816f3212307431e8c951c2e02fcaa0839d0056129c01180cb2156398c32e97d720be33f434b83cf213221e42a399930959007e052807d0f32012c30c80f91b4200143158cb70076004c6c58b5b03ce1af435f86ff003e36cc1218cc9074204c4096814480a7012c73380a500a618b473c8799000a32dc703807d1b820d5c00f81e71c6101f6002886280a7014c1c48053014a0a6417583c51c62007c03e861d1c0e029400f87071c6232b4a41888d1102438c0fb98b71e8901f6052813f1959014e6e083f500fa3a240298dc1015204c4048c7a90fea0242054c0a5000a012c7338305195901f602987a90fea012c73380a5000a01f400f83e70f8e29040548131083e5a72054c393050d01f602987a91b821fd40258e670a9202943cc87c7148201f4048c421012101f6098841f3329014e6e08d1b05e602941e7804b1cce15243cc83f501f6381c0c2813100a61edc3df8e8902d234cc9e9816f07524f8403e87a51d0622147a298d50c92191429d853f084202e4b29843480fb4f4c0c0817d1a66346c3fa87931a4a0c0c176807d30ce02a203ec71d31aa01f432280b90fc1014e05287990096399c2a48dc1030a04c417983f50f9603ec70383cf00a638c40c78e89319605ac45b877b32720ea20c7cdc105e60fd405283cf0fea05a49e9816f02fa0ea445b89711d063ae438a84790fce01f405c416982d238c20c2c3f52bd21f0c6ca88a482d702943cc87e92b9e1c6a0b4cdc107ea02942108cad096209a4ae380bf0e6a26ea07dc0a50c3a1c1418d8cac80970294026800501c2012c140969b1a36381c071897527c2623c6e083f5049257ba025c0e1009a159c2f4804b2b7e19ec07d404b81c2013473c80a5000a04c41fd804b1b8205d4ab298a904a9012e02685e9014a038473c8b9b173e00142cb87f70096381c78280e310b6189474186510f4a07745a38230809701342f487c901c205a43d487e10732012c070804d1cf2029431280cf03ce0d5c00f41698ace03ec38a904e827f0014174412d8e761f9c1b2981882471e94bcd98030dae62f2070c82b014902b69e4820d015a109a052c0a5009a0eb40c280e106fe048c3d5898b28761ee426f819b0bd256fc2178169070e04b41cd8b7b057e0edca90834d000e0c3ca4183b8825b0f1c45e4123814a01340b540e1814a01340b58169070e066c05283b909a601341d687310bd206140c7876901c2195c29681230912149447188eb28ea20fc304816f02ea04fc1cd41238336029402683b9031e1da42f480e10cae14b409187d702d20e1c59790db076e0afc1ca8397198e0aec1a6412382d20e1c2698185025a0edc05f956733b223ac0b78175107e048c1cd40e18bd21f5c0ef97690fca02e424d80e106d61aa20c7c0a5077205a41c3804d075a65944c6886709a617a40c281a3031e195a0d1c0a503360ee42f487d7030a075c0ef97690fca0edc05c80bf33ea03820cdc169070e02941de804d075a1ef41fe819b085e0ee4cb2898b13123eec4539a110446068c1bf9819097a26e4bce41a385e21ef40b48387014a19744d98d5b057d066e05281998f5224fa0c7c52d14220eda0c2c169070e18bc1dc4169826e02960b4816f077e0ee405283ad0f76)))) (q (q (ReplayFast.packedGroup 6 0x114c07584070a9618ac797836c80cf113c21f845d09d2189c16b875480c3379c0048203009a03e4030844f08ba0a5c27482d7017e41c4837856d0ade41a47fb8c592e7e41ac2d1900c80c3004c40e862501f2379cadf83ef009a12a43e28025071a0a2422c83f908a603ac0ba854b04d25c9417987a1275e22e445b985b287611acc2c814e804b1c9c012847f03ce0d5405f82f3078e0282012c061004a0aba030c54b31065dbc490846d298659f2014c471016601840fd857d0bba32f413a8477005219ca012c99f0825007e31a890c8003068c01280b10f8a03740468217021200bc00f80010fb6266c773864500ce0272037c0c9251601c403781ee803f48ac072907d2a4a007c8eb81a722e503960d481af23ae4ed48b9408d804a015c06e408ba2e641f40dd91d680b346048ef81bb21190096012805900af191c01b402580b2015c081819d2c5a067c009881b0346058409887f3030203bc86080ed06e2039407e808b0f520094011808d02d2035c9eb8657026a434c4aa8b7512ee28ec2b9815f0bda164c0f4834081df060404e81d50c8a02dc05380ef06e207b401280210b1a15940aa8e950969040e02b801300b2206c0d1816102621fcc081962d2516068404e81d506e20564b1d8129023e5fda081c1a32e7e015c017895480af00dc08180590262082c0cd8057034a41340d940578346015c088820b002604841b8410380b2004c0d181670206015c09581110243190420d4059827a016200dc01b024105863e281aa82b70dc47b440e5833a4304c19404781ca1384023413d8fa204f2056c1610f5202b42e083751861039e3be83010b81006e0d8801b202606dc8a3401d81ce0072090cf7f144e2a52056c7a902b61702030c0b30e3a02b49e4847d0242083403040dd8f8a03e409e405b81c207d402d4095812a037485b81c7235d049e09382572306071c84741b3836602740ea8e9e8363006c0dc81cd2011030e38a80c30575012e1c983dd1e12228c569973f009631c2035c1eb07ce2b4a027c673009e0484035858a828f0e2c1d383b507e203cc37e82d308dd04260268013070615e40a380f90b0218f40d8882f021106c61c1803909261e943ca80f907de20bc10e81b105860aa415786cd0591087622782d5088e1b3424241b183620e14367835c836305d4207836930fe620a0a3c7c5070615e4409819b035604f40d88625043a051c04b8cf102be001465b8ced070a350a0a3c21d0f8a04f431281b1005e066c1c1857904420e1431282c9081e051c19c989f338a246c18b913684430c2419782a929c625b210ec7c503560e0c2bc88130126025c084c355070a120a07cc73f01f1002639f8008800704240014017802e000a087c10f0005085e1a58002806b00d400140df81be000a109c2830005016e02d80028417125c001402f805e000a02bc0570005033e39f80ce84031cfc27940018002000a01bc037000500c6018800283ff23d400141f587d2000a0f7c743000507b624c80028147028c0014097812e000a0e7c1cf0005079e39f84e683cb1cfc25041e38e7e0b620ecc73f0995075e815800283ab653400141d38f1a000a0e8c5cb0005072e2d48002838b08cc00141c3b2ba000a02ec05d000506f6c828002836b1cfca1041b3b356000a0d8c345000506ae6bd8002834765f4001419b8542000a0c7d6e900050626ca48002830b5f140014181a9c2000a0bec245000505debdf800282d75d1400141699592000a0a6d7b50005052e95e8002829308dc001414584f6000a0a0c6db000504f6a12800282631ce400140f58e6e000a070c7110005035e3858002819b1cfc39e40c78a7a000a05bc543000502a616f8002814f150400140a58ea6000a04ec75b0005020621180a680a70f1414c8054808b145ca80401f8282050c03782b680132e54b2980f50cad000e00480a50006014c002804d008a007c06380810521014e3ae8008803f03e4004c0e1014a000c00f80d7027a014c3fd861b0012196c1ef80a9013a2d9c63480cd0f960e8405b409d803e035c09e8053000602941ef80a90bde1e9c30d80090cb602743fd85f7027e077c4d980cd074204c43e580b910ae11dc34e413f8bde19444d98642827b001405241058f420412099c3f5029904b631981888037072c00d411db19a13c2075c00501d50026070800882370f7409e40fd8dde05da07dc41713ad035e0708e54819b038473340c7803e365a054c0e11a3502760708e06808b007c71b4041808a010204cc7cb01720de2044c7c1058d018e30b838e80a703840448e67000617dc316801f1caa014c05285ef0132370404e897d12ea021448b8a991b7a05bc2838062813b03840528053003e39542f788050f360c8c68d409982ea0fd494f86d327e90226070801f13663952040c01f1632000c1a38c8d1c1e267c0a4406380a6038470394bd000e3d1461c90e31959014e07080a50e0a1bfc004404b8e2a083c04e403b85ea035a004c01f1caa381ca5e8e828007002400f80a90096000c71b801f05b2007c5478e0f00a63232004c0090152012c1a38b6b0076108c031403b8152060c004c009009602a43e28003003e022401d808116d602a2044c00901521f1400f8089191902067078a8f00a703f4029403b803e022471b400980960d1c76280a90fea000c00f80a5083e) (q (ReplayFast.packedGroup 6 0x21438a8a9b009b07dc341403f885a001c00f83e506be0ed401e8019001663549e986450c921dec3c18563098604ac0b287e0807b6664b3e4007905e03e4003842d013603e404080f90032001c216840d06be00f41f089b30f4e17bc1f686cd092a00fc026804e807b03e400c8007085a0d7c20682f1070a019c246849f074e00f416d80630ec61d7c3cf849513660fb406284d92bae22a445588a7297e24244628aff0b5e11340ab8489095e076c424954b079a1c8c359822480c703e4003842d081a0d7c3d385ef01061f72003c0f906be159c3d08007074e00f40398067081a0e140438003012e006402b82b90106018c1e681230fce3fc41048a20812f0bc41c286fd05b61e84246849f026e03fc1da83ed008e14bcaeb88a9114a3eec498889b138a1d34b128163020a123c12681f9022e122a043c0f900e6021caa1842307d5021e1af840d0f42159c00c82b90e2a413c041c7c70f920f343ab83ec80e703e4003803d0f960d7c3d08567010e01cc251801900ae0ae42a59867150a1c5423c80830ab2025c0bd85650bd21f8432b853f0171025e07c8007007a159c04380730032152c25182b906be1e8402b8715010611e42ac87cb07e2300c1ff80f90fee051cb168125040501ce18080f9074e1fdc14c852909b60fbc1d883b507e257744468881136207dc03980d4810f03e400383a7007a0b6c1af8003010e12544b9826307e1021e001830101f2001c1d380870a5204dc1f7804701fe0ed407983f1099e14bc3608526810f1e9400180f9023a24fc00380f9074e0b6c00c86fd09b216c448e83f118061ca413186e8800f03e40038003010e0c041f8990f00323ce41da4087800e03e4175835f081a0e1403380030ace006415c8063042a0f32041d7130fce1eccbcd83cd0f6e1f2c0fb865d2aba103203ccbbf086101ce0918715019a1bca025c11b07ba1fdc1b78c710186012a02bc7a90f4e027a00fc013003e1ca41f8403392ce265a00fc013003e04dc1c583e500060fc437d80830769007e0098003003e0f942128032803f004c02383ed07ca1fbc246849f00061bec1a3805707de0fc4134801f076a03cc267891111c623ac9e293bd107e197c330876f2ade0b34473961d02e605c441c401f84d21fbc00f83b480af004c1f2800300671fbc1f8826908161bec1da804701e6133c297891111c64ef47a794b51d5d000e02b8003075e0184000833b01f2086c03983488007015c03c80870436000c1758bfd1ba631f4a41888d110220bc02b807918fa00cc0028bfd148a1b1c87181f700b900ce043821b0712000e02b882f0006025c046815e800720bc03c80a3010e086c00283dd042e00cc0014087873e01e402b8087095a20bc017808d02be01f42d08df71a6e024400b8cdf1bfa1bfc5728c7c811b17bc01b408780f208040514079905e000203bc8a52bad018631e800a80af20ac02b84ad0c6e01dc3dd8061067226a407b829c80ef018419c830100ae12b40ec8077321e54ac017833b02de10ec1a4407780ee0cbc0ec80610672015c256831f002e0c2c1a4898301f501de0ec821300ae018419c83dd0fee0e441b781d9002e31c2039c21106a501c6491826d04de20d2030c06100ae12b2030c3fd0f7a204c31b806130de262445394cb2bd20cbc3d4820107be057c2a481cb06520a941a940618e660d2202bc82d014501560788650809b05fc13c82e6807b00141af83d3074d00ae01582a2807303840b482b0804b1ea40e5402383be00dc05a864b0152027200ec01d0306002c00e860b0c76061cb5f801b0c8e192431e87f50072080406781e318b214bc0c58023083e3a9402a9347220a15bc9a440238d0e27b44ec856f26d5007600d800b0c8e192431e801d004600e40ca81dd003a008c00d800b0c8e192431e8201019e078c29780248073080406781e30a5e00e200ec07900e6006c00586470c9218f43fa8201019e078c297803d003a1e9413397690bca04ec30987cb221e1a6423389bc807b01dc00586470c9200940ca8039a02e00e48908573270500e62b7856d22310096005863b0c7a0a640129337268e15b49a440258fea015434395bf06de119c8c5810126b615b49b54023aa8e604c309401d88aa5c8c309401b80ae002e005801b0002013411d80390b021f4469180608037002c14d802703be006cb57969b014617a44ab81b50c99006e00d82990016077c14d961b007a015417e801d006e17cc032812e803b0a6c00d8299001600f402a82fd0046145cbef8071004a1644607833d030e083c6b4801c80e3006c14c800b007a01541ef87a903be192c42b95bf0f06107c3438d330c1e05e40c3827703c500f600d829900160a6c01185170842049a00dc00b0536008c28b80270316065cb9d96bb26de183c30896af0ef61e0c36e801b10ae0094046972300e200f404381c9037e3dec55e902c811b077c05580b52cd101c6b91833f0401006e42b81d680171274038829b0046194cb1d800b0036060c046816108410236328829b0046194cb1d80710016060c00d8039084100f601e84ac80e30a6c01398050ca1019e20184c880c3215c326402580921932009c001105e000407c87c500260c4431e8de72b7e6642009c75d000203e4009841b00260fbc6f3804d01f256fc101800900c255040338025071a0a2422c83f903ca) (ReplayFast.packedGroup 6 0x17400b93ff028a007c04b800927ce013402080030e12012432e80550e42013c041804504c608a4a2f84cf09223c5c4364009800e05043d2805d01ae1f244d980090fbe07c419597130431007e0038017003e003c3e4957f03a5007e003800f003e03d400b9a0a803f0134007801700aa0124abf804f007a4524022400f808e003c00ac2eb003d003e0038017001e02bc0258055007a005403080a3009a021c3e185490065005600b800f002a012c02a803d070a17bc3d3801700aa3b5c0248405009d003e1ef800700e201843ce8017008e014c1f387a901c2003c01f854b00465f5c0f980df2829008e0038017009e015402582f50fde02bc039806d0056008c3e48049009a5d7421e80888057001c00b805500960bd43f780af009e01ac4a28023009208a4bae843d256d003e0038017008e014c03080af0096023c3d48055001e1e1417e804f00d62514011804904524b12007c00700e2011c007879d002e015417a87ef07ce023c3d4865b169201343e1854902ba00ec08a94bf0056008c041405385f6643c00f4047808e01c4020865b002e0154029804d00ae01843ce854930ee012c1ee82990096001c010803680af0f7c0234053800e028a023c071007a005c02a82f100820e1405e804e802f005c04d8060802f001c04f804d008a014c0248491012e000c00b807108d2011c02b82eb0096159c0068487094a0fd4033935880a7001c02380f5038a073c05a8036802f001c00b4047800e005c042804900ae027c0238041009a011404b800300da01c4050804b0712014a050c4690f3a1cb424887bf0cba1c242a484cf0fde09948a2982f326604644968907298e114417b867f279a16bc295853103fa1abc05d4085800e015c04b800300821c2402280f50faa0284038865b010a0e2402587ef04ca1a9c02782232b3d021605080710082014e042803d012e000c457893711121c2402b805321c6013a050c007038a0624b4b814c813f04dc02b4097800e066a02bc00700ae028c02640578b2e004c003803f0336005c3e580570006238403840958f7a0432048c5f70966152c157408f800e00ba009c01309b1015e0098056808f004c023408780260312042c01301a9020e00981068033004c00c401580260052040c013331501de009877880e7004c24f407180261252036c013091901ae009841e80cf004c21040638026190a030c01308590156009840c809f004c1f8404d80260fb2025c01307c9012600983cc808b004c1da404180260e9a01fc013071500f6009835e8073004c6db40358026366a014c0131c750046376818b00e9003e23084692fba000a000c00702da012400781bd038602743ec87db028205f405b8645033600041ca839904ba002c7588b150042056c0c78039083a06440d6400f800e003401a800702821f6c3ec80290022097c0b68049145a194c0178153001e255406c8a650c162c3201ac01300220124a80402984be03b43ec87db0bc9009e14c802080471f1c4a28144804317bc003802102921de432187f7005e4ddc01180e72e4e0f0c8fc8d49038242da011c7790c8602547d79799011e0112010c01f000e066c000802f0c861de4010802307664d4c013821700a9009e024843d2649008e003802f01d201d4325928b01390086003800d005e066c3fb80ad01ce5844c0297272ac65cfc1ba837301a24c940138021002e44ac02093a7271e0544065843d043e00b485b93532542065c325829f0661007e003801f0002028c017802304e6001c1f08035058a050c064842301b1007e00380b10046043c13983e1006a003405c80a306021f2c16280b5300a06141be400d8be600da004c3270295001e416800707be1ea441780090fee03e41ee811b085a0a6400c800d000604744d49575081a2d1c0b79823124221a40cc83ed09b2031411786c8801b00240038357001a56fc2f4804a801b20bc00480f906ae0e9c37e800707be10b41ee82990032128c08d87f70f5255d45a3816f03320fb426c800d15c21f1c1e683b509a61bacc15400d87ba0bec08d8357033205ec14c80f907be46ecb37800d030e063428782bb2f32190c09c83608013004c00387a9127e01b4004801907ea20bc00f800707be10b42a583ed09b200a4206839300d60e9c2608265046a0ed2014c17507ea0bd4103896f089201da004c82f003e139400383df0bee01840368137001602441fa83ed018a636c20f840d1d9a463c3108923124a21cc429800904fa02cc12197dd31aa3e5cb6886450c9256e422f4009800e0f7c216854907ea0c341d384c104ca2ac4c3b82530f3a0812003c013105e001c24f848d06be0f9400f87ef09ca00242b3802925960064b3e8175117222ec41e94bd092a196c37b80ff076a0ab42698eff09aa18244a686230aa201c2014c009000e007c1f2835f002a05bc35888b7113a52f424a8239074e1e7c2f787a705e61f941c18ab3064207dc08a80290bb2453c03d813e8013001c00a835f07ca007c216803f009e05bc35888b9010a22dc004804d074d002645383e5003e0ed401e8019026e002cc6a83ed0c8a14ec29f95e9081a02e421080090869013e0b7804f074e0ed401e8019131e002a027c04f0d61013611c8265092a2a6c38a87a5009900fe003801f06be0f941798015007e0e9c2db804f8472099445c84950f4a))) (q (ReplayFast.packedGroup 5 0x25c001808f000e0014071897b11f21e64040801900221754010857508c211a40a5807d00710026004800d0125002600880210012025c001808f0122005414b82af07ee1eec9ef8288801b0034003800906aa10dc3d487bb0966004c1c680110baa008421f812d1312532c0e58078802b023c048800d000e002400985b1123620f4a65898d002a100c3d58017001a0024201996532c602541ae80212b7d00560068009002a111c22e844f12021eeccb1848507de16aa00ac00d000e00241fb87ab002a005e22c8453080e1eec0124015801a00241fb9965025a02544d4835c8023001c01b400d800e00bc0038027002200341b3836b003a0d8c05380b701310036003800d013a005400680170c92061c0164017801a01a200ac01f002a042c033801700650056003801d016e031c006801502ee3da200fc007003a003400f8031076600b43228036805b001ca5a8177005900c6013800d003a007c18083e1296a14a4018803d00761ec403f81cd0316411a01ec649086500ee00394b502ee1ada018c027061a2984b6683790fae018c03b9376803f52d4085806725be4c2c22294d5248a01fc3249376803b001c006809c802f007c985400d800e00440188017001a077c171825b003a0144051973e803b007401840338216019c998400d800e077400681d080630044011c0070146066c01b85f52e7e578c0609804802f001c0518037011a0002008c007002200c401180330cae023400b4033800e003403d4023a96a001c0188011014e01ec05b85d3018e0c344aa80d900463da41d9815a8063001c0088027006202dc05380b88063001c04e4011800e01bc008830d01b200cc011803106e21314c0a4031887a089a008c0110061008e00a80668023001c0ee803b0c9205f4008807504b6008a018c007007607fc01e803f002200c201fc007007600f40ff86470086092c018818b032a065c0458a4d218a3e2c069805f1f4e006c06d97650b2e018a018c007004e0c3402881870326016401897b3098900f600381dd004e27ec00a805b00ce0dda01dc00702ee01a2019c4732455009e00380a3006e17bc00780270042002c0c1802b8c8a075c3094027800e009c00e80a3006e17bc00085f5001a00bc186837103a201ac62892df248a1114985401d800e028c01b85ef000217d40cd800d061a05dc00e81d100420dc2013c007014600dc2f78001001a009c015817700ca0784035810b04fd00ae00380370146009c2f7802f061a18e403595632c5a0362011c18700a1007e18a9114802f17a4000400faed200048104009800e003c06b801f00ba0024052811302d50026003800f0296) (q (ReplayFast.packedGroup 1 0xaa000c007000604dc017801100360004034928b00ce008c06c4003800e028c04b8003001220ac00c80050052004401080350c5604ca002c0091056) (ReplayFast.packedGroup 0 0x7011a001c0018137001600040c18011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37867 : (runProg 6 (evenMask 217) (s37867,get4 s37867 0) p37867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37867 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3173 64),Z6895,(R u1 Z6 1)⟩,⟨Z882,(R Z4222 u87 87),Z7400,Z882⟩,⟨(R u32 Z1562 32),(R Z5139 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2316,Z5700,Z2316,Z2316⟩⟩,⟨⟨(R u1 Z180 1),Z3528,(R Z6990 u116 116),(R u1 Z180 1)⟩,⟨Z1084,Z4385,Z7506,Z1084⟩,⟨Z1761,(R (R Z5260 u87 87) u103 103),Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z5858,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3716,Z7129,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z4548 u103 103),Z7691,(R u121 Z1274 121)⟩,⟨Z1949,Z5389,Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6362,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3879,(R Z7253 u110 110),(R u78 Z634 78)⟩,⟨Z1393,Z4693,(R Z7801 u116 116),Z1393⟩,⟨Z2166,Z5531,Z2166,Z2166⟩,⟨(R u121 Z2936 121),Z6722,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3259 u128 128),Z6917,(R u65 Z28 65)⟩,⟨Z916,Z4258,Z7431,Z916⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5164,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z5730 u103 103),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨Z251,Z3569,Z7010,Z251⟩,⟨Z1114,Z4418,(R Z7561 u110 110),Z1114⟩,⟨(R Z1814 u103 103),(R Z5291 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2658,(R Z6014 u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z473 78),Z3741,Z7158,(R u78 Z473 78)⟩,⟨Z1311,Z4582,(R Z7723 u110 110),Z1311⟩,⟨Z1988,Z5425,Z1988,Z1988⟩,⟨Z2806,Z6460,Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3954,Z7275,(R (R u78 Z702 78) u110 110)⟩,⟨Z1450,Z4720,(R Z7840 u116 116),Z1450⟩,⟨Z2196,Z5555,Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z6761,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,Z6939,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4294,Z7455,Z970⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5197 u87 87) u103 103),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2439,Z5764,Z2439,Z2439⟩⟩,⟨⟨Z304,Z3614,Z7042,Z304⟩,⟨Z1146,Z4491,Z7599,Z1146⟩,⟨(R u68 Z1851 68),Z5330,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2723 53),Z6139,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3791,Z7190,(R Z544 u79 79)⟩,⟨Z1338,Z4613,(R Z7750 u110 110),Z1338⟩,⟨(R u112 Z2073 112),(R Z5462 u103 103),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,Z6546,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z719 15),(R Z4148 u103 103),Z7302,(R u15 Z719 15)⟩,⟨Z1498,(R Z5077 u103 103),Z1498,Z1498⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨(R u57 Z3014 57),Z6798,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3422,Z6968,(R u68 Z161 68)⟩,⟨Z1023,Z4337,(R Z7475 u110 110),Z1023⟩,⟨Z1712,(R (R Z5224 u87 87) u103 103),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5795,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3679,Z7079,(R u4 Z353 4)⟩,⟨Z1224,(R Z4514 u103 103),Z7657,Z1224⟩,⟨(R u117 Z1917 117),(R Z5364 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z6270,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3833,Z7228,(R u68 Z581 68)⟩,⟨Z1369,Z4642,Z7773,Z1369⟩,⟨(R u121 Z2126 121),Z5494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),(R Z6614 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z811,Z4182,(R Z7360 u116 116),Z811⟩,⟨(R u78 Z1534 78),Z5103,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5671,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6859 u110 110),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u110 110) u128 128),Z6902,(R u1 Z15 1)⟩,⟨Z894,(R Z4236 u87 87),Z7405,Z894⟩,⟨Z1566,(R Z5147 u103 103),Z1566,Z1566⟩,⟨Z2321,Z5707,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z206 65),Z3534,Z6995,(R u65 Z206 65)⟩,⟨Z1093,Z4392,(R Z7518 u110 110),Z1093⟩,⟨Z1765,(R Z5269 u87 87),Z1765,Z1765⟩,⟨Z2611,Z5865,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z424 65),Z3722,(R Z7133 u110 110),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z4553,Z7699,(R u121 Z1280 121)⟩,⟨Z1963,Z5395,Z1963,Z1963⟩,⟨(R u53 Z2763 53),Z6378,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3883,Z7258,(R u78 Z680 78)⟩,⟨(R u32 Z1400 32),Z4702,(R Z7806 u116 116),(R u32 Z1400 32)⟩,⟨Z2182,(R Z5537 u103 103),Z2182,Z2182⟩,⟨(R u121 Z2940 121),Z6728,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3266 64),Z6924,(R u65 Z32 65)⟩,⟨Z935,(R Z4270 u103 103),Z7438,Z935⟩,⟨(R u32 Z1609 32),Z5171,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,(R Z5742 u103 103),Z2413,Z2413⟩⟩,⟨⟨(R u78 Z262 78),Z3577,Z7017,(R u78 Z262 78)⟩,⟨Z1118,(R Z4470 u103 103),(R Z7574 u110 110),Z1118⟩,⟨Z1818,(R Z5305 u87 87),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6042,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z485 78),Z3756,(R Z7165 u116 116),(R u78 Z485 78)⟩,⟨Z1315,Z4586,(R Z7730 u116 116),Z1315⟩,⟨Z2002,Z5430,Z2002,Z2002⟩,⟨(R u53 Z2810 53),Z6470,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z707 15),Z3970,(R Z7281 u116 116),(R u15 Z707 15)⟩,⟨Z1470,Z4732,Z1470,Z1470⟩,⟨Z2210,Z5561,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6781,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,Z6943,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4300,(R Z7459 u116 116),(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5203 u87 87),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u112 Z2489 112),Z5777,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3620,(R Z7049 u110 110),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1153,Z4497,(R Z7627 u110 110),Z1153⟩,⟨(R u68 Z1862 68),Z5336,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2727 53),Z6170,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3795,Z7194,(R u4 Z551 4)⟩,⟨Z1346,Z4618,(R Z7755 u110 110),Z1346⟩,⟨(R u57 Z2086 57),Z5469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,(R Z6562 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z723 15),Z4157,Z7320,(R u15 Z723 15)⟩,⟨(R u32 Z1502 32),Z5082,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2236,(R Z5655 u103 103),Z2236,Z2236⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6820,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3467,Z6974,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z4355,Z7480,(R u53 Z1038 53)⟩,⟨Z1729,(R Z5230 u87 87),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5816,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3686,Z7086,(R u68 Z367 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z4521 u103 103),(R Z7665 u116 116),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1929,(R Z5371 u103 103),Z1929,Z1929⟩,⟨(R u117 Z2747 117),Z6302,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3840,Z7235,(R u68 Z589 68)⟩,⟨Z1374,Z4648,(R Z7780 u116 116),Z1374⟩,⟨Z2141,Z5499,Z2141,Z2141⟩,⟨(R u57 Z2921 57),(R Z6638 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4187,(R Z7366 u110 110),(R u1 Z825 1)⟩,⟨(R u78 Z1545 78),Z5110,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5676,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6872 u116 116),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u110 110),Z6907,(R u65 Z20 65)⟩,⟨Z901,(R Z4245 u87 87),Z7414,Z901⟩,⟨(R u15 Z1570 15),Z5152,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2345 u110 110),(R Z5715 u103 103),(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u65 Z213 65),Z3540,(R Z6999 u116 116),(R u65 Z213 65)⟩,⟨Z1100,Z4404,Z7525,Z1100⟩,⟨Z1782,(R Z5276 u87 87),Z1782,Z1782⟩,⟨Z2621,Z5970,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z431 65),Z3729,Z7139,(R u65 Z431 65)⟩,⟨Z1296,Z4565,Z7707,Z1296⟩,⟨Z1973,Z5407,Z1973,Z1973⟩,⟨(R u117 Z2783 117),Z6412,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3888,Z7262,(R u78 Z686 78)⟩,⟨Z1423,Z4706,(R (R Z7813 u110 110) u116 116),Z1423⟩,⟨Z2186,Z5542,Z2186,Z2186⟩,⟨(R u121 Z2944 121),(R Z6744 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 (R (R Z3285 u48 48) u60 60) 64),(R Z6928 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z942,Z4278,Z7445,Z942⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5182,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u15 Z2417 15),(R Z5749 u103 103),(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u78 Z269 78),Z3585,(R Z7025 u116 116),(R u78 Z269 78)⟩,⟨Z1125,Z4477,Z7579,Z1125⟩,⟨(R u4 Z1828 4),Z5315,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z6069,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z506 15),Z3778,Z7176,(R u15 Z506 15)⟩,⟨Z1325,Z4592,(R Z7737 u110 110),Z1325⟩,⟨Z2034,Z5448,Z2034,Z2034⟩,⟨(R u53 Z2820 53),(R Z6486 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4126,(R (R Z7288 u110 110) u116 116),(R u15 Z711 15)⟩,⟨Z1475,(R Z5065 u87 87),Z1475,Z1475⟩,⟨Z2216,Z5572,Z2216,Z2216⟩,⟨(R u121 Z2980 121),Z6786,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3375,Z6953,(R u4 Z149 4)⟩,⟨(R u4 Z989 4),Z4308,(R Z7464 u110 110),(R u4 Z989 4)⟩,⟨Z1680,(R Z5208 u87 87),Z1680,Z1680⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z5782,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3641,Z7068,(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),Z4505,(R Z7639 u110 110),(R u32 Z1184 32)⟩,⟨(R u53 Z1879 53),Z5353,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6210,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3803,(R Z7198 u110 110),(R u4 Z560 4)⟩,⟨Z1355,Z4628,(R Z7761 u116 116),Z1355⟩,⟨(R u57 Z2102 57),Z5475,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,Z6580,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z729 15),Z4167,Z7337,(R u15 Z729 15)⟩,⟨Z1509,Z5088,Z1509,Z1509⟩,⟨Z2240,(R Z5661 u103 103),Z2240,Z2240⟩,⟨(R u121 Z3038 121),(R Z6827 u116 116),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3489,(R Z6978 u110 110),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4364,Z7489,(R u117 Z1056 117)⟩,⟨Z1743,(R (R Z5247 u87 87) u103 103),Z1743,Z1743⟩,⟨Z2576,Z5828,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z377 68),Z3692,Z7097,(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z4530 u103 103),Z7675,(R u57 Z1239 57)⟩,⟨Z1937,Z5376,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6316,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z611 15),Z3866,Z7242,(R u15 Z611 15)⟩,⟨Z1379,Z4678,(R Z7785 u116 116),Z1379⟩,⟨Z2151,(R Z5521 u103 103),Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R Z6666 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4200 u87 87),(R Z7384 u110 110),(R u65 Z845 65)⟩,⟨(R u32 Z1554 32),(R Z5127 u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u124 Z2282 124),Z5682,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6885,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z6911,(R u65 Z24 65)⟩,⟨Z911,(R Z4250 u87 87),Z7424,Z911⟩,⟨Z1592,Z5157,Z1592,Z1592⟩,⟨Z2354,(R Z5723 u103 103),Z2354,Z2354⟩⟩,⟨⟨Z225,Z3563,Z7004,Z225⟩,⟨Z1104,Z4413,(R Z7535 u110 110),Z1104⟩,⟨Z1793,(R Z5286 u87 87),Z1793,Z1793⟩,⟨Z2634,Z5998,Z2634,Z2634⟩⟩,⟨⟨Z456,Z3735,Z7146,Z456⟩,⟨Z1305,Z4573,Z7715,Z1305⟩,⟨Z1982,Z5413,Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z6426,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3926,(R Z7268 u110 110),(R u78 Z695 78)⟩,⟨(R u124 Z1435 124),Z4716,(R Z7827 u110 110),(R u124 Z1435 124)⟩,⟨Z2190,Z5549,Z2190,Z2190⟩,⟨(R u57 Z2952 57),Z6756,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3325,Z6935,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z4284,Z7450,(R Z966 u87 87)⟩,⟨(R u32 Z1617 32),Z5189,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2421 15),Z5759,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u15 Z290 15),Z3594,(R (R Z7032 u110 110) u116 116),(R u15 Z290 15)⟩,⟨Z1134,Z4482,Z7589,Z1134⟩,⟨(R u4 Z1836 4),Z5325,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u60 60),(R Z6094 u116 116),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z535,Z3784,Z7182,Z535⟩,⟨Z1330,Z4604,Z7743,Z1330⟩,⟨(R Z2056 u48 48),(R Z5454 u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2834 117),Z6538,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4136,Z7298,(R u15 Z715 15)⟩,⟨Z1487,(R Z5072 u87 87),Z1487,Z1487⟩,⟨Z2221,Z5577,Z2221,Z2221⟩,⟨(R u57 Z3010 57),(R Z6791 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3412,Z6962,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),Z4312,Z7469,(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),(R Z5218 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5790,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z346 4),Z3671,Z7074,(R u4 Z346 4)⟩,⟨Z1195,Z4510,Z7649,Z1195⟩,⟨(R u117 Z1903 117),Z5358,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6224,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3809,Z7212,(R u4 Z566 4)⟩,⟨Z1364,Z4633,Z7769,Z1364⟩,⟨(R u121 Z2119 121),Z5483,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2909 u128 128),Z6592,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4174,Z7353,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1518,Z5096,Z1518,Z1518⟩,⟨(R (R Z2263 u48 48) u60 60),Z5666,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u124 Z3088 124),Z6840,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3500,Z6983,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4374,Z7502,(R u117 Z1069 117)⟩,⟨Z1750,(R Z5254 u87 87),Z1750,Z1750⟩,⟨Z2582,Z5834,Z2582,Z2582⟩⟩,⟨⟨Z387,Z3710,Z7120,Z387⟩,⟨(R u121 Z1265 121),(R Z4538 u103 103),(R Z7682 u110 110),(R u121 Z1265 121)⟩,⟨Z1943,Z5382,Z1943,Z1943⟩,⟨(R u53 Z2755 53),(R Z6334 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z619,Z3875,Z7248,Z619⟩,⟨Z1389,Z4688,(R (R Z7792 u110 110) u116 116),Z1389⟩,⟨Z2160,Z5526,Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R (R Z6694 u110 110) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z869,(R (R Z4212 u87 87) u103 103),(R Z7392 u110 110),Z869⟩,⟨(R u32 Z1558 32),Z5134,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2296,Z5694,Z2296,Z2296⟩,⟨Z3158,Z6891,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3174 64),Z6898,(R u1 Z7 1)⟩,⟨Z885,(R Z4224 u87 87),Z7401,Z885⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5142 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2318,Z5701,Z2318,Z2318⟩⟩,⟨⟨(R u1 Z181 1),Z3530,Z6992,(R u1 Z181 1)⟩,⟨Z1087,Z4388,(R Z7508 u110 110),Z1087⟩,⟨Z1762,(R (R Z5263 u87 87) u103 103),Z1762,Z1762⟩,⟨(R Z2608 u116 116),Z5859,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3718,Z7130,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z4549 u103 103),(R Z7693 u110 110),(R u121 Z1276 121)⟩,⟨Z1951,Z5391,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6366,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3880,Z7254,(R u78 Z635 78)⟩,⟨Z1394,Z4694,Z7803,Z1394⟩,⟨Z2171,(R Z5532 u103 103),Z2171,Z2171⟩,⟨(R u121 Z2937 121),Z6723,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3260 u128 128),Z6920,(R u65 Z29 65)⟩,⟨Z917,Z4260,(R Z7432 u116 116),Z917⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5166,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z5731 u103 103),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3570,(R Z7012 u110 110),(R Z253 u14 14)⟩,⟨Z1115,Z4419,(R (R Z7562 u110 110) u116 116),Z1115⟩,⟨Z1815,(R Z5301 u87 87),Z1815,Z1815⟩,⟨Z2659,(R Z6022 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z478 78),Z3745,(R Z7159 u110 110),(R u78 Z478 78)⟩,⟨Z1312,Z4583,Z7724,Z1312⟩,⟨Z1995,Z5426,Z1995,Z1995⟩,⟨(R u53 Z2807 53),Z6462,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3958,(R Z7276 u116 116),(R (R u78 Z703 78) u110 110)⟩,⟨Z1458,Z4729,(R Z7843 u110 110),Z1458⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6762 u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,Z6940,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4296,Z7456,(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5199 u87 87),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5766,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3615,Z7043,(R (R Z328 u79 79) u87 87)⟩,⟨Z1147,Z4492,Z7600,Z1147⟩,⟨(R u68 Z1853 68),Z5332,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),(R Z6154 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3792,Z7191,(R Z545 u79 79)⟩,⟨Z1339,Z4614,Z7751,Z1339⟩,⟨(R u112 Z2076 112),Z5464,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u64 Z2870 64),Z6550,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4149,(R Z7303 u110 110),(R u15 Z720 15)⟩,⟨Z1499,Z5078,Z1499,Z1499⟩,⟨Z2228,Z5586,Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z6802 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3424,(R Z6969 u116 116),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4349,Z7476,(R u53 Z1027 53)⟩,⟨Z1718,(R Z5225 u87 87),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5807,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3682,(R Z7080 u116 116),(R u68 Z361 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4516 u103 103),Z7661,(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z1919 u103 103),(R Z5365 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2743 117),(R Z6286 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3835,Z7229,(R u68 Z583 68)⟩,⟨Z1370,Z4644,Z7776,Z1370⟩,⟨(R u121 Z2128 121),Z5495,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z6618,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4184,Z7363,(R u1 Z814 1)⟩,⟨Z1535,Z5105,Z1535,Z1535⟩,⟨(R u112 Z2269 112),Z5672,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6860,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3206 u128 128),Z6904,(R u1 Z16 1)⟩,⟨Z895,(R Z4237 u87 87),(R Z7407 u110 110),Z895⟩,⟨(R u15 Z1567 15),Z5148,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2334,(R Z5709 u103 103),Z2334,Z2334⟩⟩,⟨⟨(R u65 Z207 65),Z3536,Z6996,(R u65 Z207 65)⟩,⟨Z1097,Z4398,(R Z7520 u116 116),Z1097⟩,⟨Z1770,(R Z5271 u87 87),Z1770,Z1770⟩,⟨Z2613,Z5868,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3724,(R Z7135 u116 116),(R u65 Z427 65)⟩,⟨Z1282,Z4554,(R Z7701 u110 110),Z1282⟩,⟨Z1966,Z5396,Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z6386 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3884,Z7259,(R u78 Z681 78)⟩,⟨(R u32 Z1406 32),Z4703,(R Z7808 u110 110),(R u32 Z1406 32)⟩,⟨(R Z2183 u110 110),(R Z5538 u103 103),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2941 121),Z6734,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3268 32) 64),Z6925,(R u65 Z33 65)⟩,⟨Z938,(R Z4272 u103 103),(R Z7440 u110 110),Z938⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5178,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u15 Z2414 15),(R Z5743 u103 103),(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u78 Z263 78),Z3578,(R Z7018 u110 110),(R u78 Z263 78)⟩,⟨Z1119,(R Z4472 u103 103),Z7575,Z1119⟩,⟨(R u4 Z1822 4),(R Z5308 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6053,Z2665,Z2665⟩⟩,⟨⟨Z490,Z3763,(R Z7167 u110 110),Z490⟩,⟨Z1316,Z4587,Z7733,Z1316⟩,⟨Z2003,(R Z5443 u103 103),Z2003,Z2003⟩,⟨(R u53 Z2817 53),(R Z6477 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3971,(R Z7283 u110 110),(R u15 Z708 15)⟩,⟨Z1471,(R Z5061 u87 87),Z1471,Z1471⟩,⟨Z2212,Z5562,Z2212,Z2212⟩,⟨(R u121 Z2977 121),Z6783,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,(R Z6944 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z4305,Z7461,(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5204 u87 87),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u112 Z2498 112),Z5778,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3621,Z7050,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1154,Z4498,Z7633,Z1154⟩,⟨(R Z1865 u116 116),Z5338,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2728 53),Z6174,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3799,Z7195,(R u4 Z554 4)⟩,⟨Z1347,Z4620,Z7756,Z1347⟩,⟨(R u57 Z2089 57),Z5471,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2879 64),(R Z6564 u116 116),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4158,Z7322,(R u15 Z724 15)⟩,⟨(R u32 Z1504 32),Z5084,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2237,(R Z5657 u103 103),Z2237,Z2237⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6821,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3477,Z6975,(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),Z4356,(R Z7483 u110 110),(R u53 Z1039 53)⟩,⟨Z1734,(R Z5231 u87 87),Z1734,Z1734⟩,⟨Z2560,Z5824,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z371 68),Z3688,Z7087,(R u68 Z371 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4522 u103 103),Z7670,(R (R Z1233 u87 87) u96 96)⟩,⟨Z1931,(R Z5372 u103 103),Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z6306,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3841,(R Z7236 u116 116),(R u68 Z590 68)⟩,⟨Z1375,Z4673,Z7782,Z1375⟩,⟨Z2145,Z5504,Z2145,Z2145⟩,⟨(R u57 Z2922 57),Z6642,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z833,Z4188,Z7367,Z833⟩,⟨(R u78 Z1546 78),Z5111,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2276 124),Z5678,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6876 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6908,(R u65 Z21 65)⟩,⟨Z903,(R Z4246 u87 87),Z7417,Z903⟩,⟨Z1571,Z5153,Z1571,Z1571⟩,⟨(R Z2346 u110 110),(R Z5716 u103 103),(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z214 65),Z3542,Z7001,(R u65 Z214 65)⟩,⟨Z1101,Z4405,Z7526,Z1101⟩,⟨Z1787,(R Z5277 u87 87),Z1787,Z1787⟩,⟨Z2622,Z5975,Z2622,Z2622⟩⟩,⟨⟨Z436,Z3730,Z7140,Z436⟩,⟨Z1299,Z4566,(R Z7708 u110 110),Z1299⟩,⟨(R Z1974 u110 110),Z5408,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2784 117),Z6418,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3890,(R Z7263 u116 116),(R u78 Z689 78)⟩,⟨(R u124 Z1424 124),Z4708,(R Z7819 u110 110),(R u124 Z1424 124)⟩,⟨(R Z2187 u110 110),Z5543,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2945 121),Z6745,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3317,Z6929,(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4280,Z7446,Z952⟩,⟨(R u32 Z1614 32),Z5183,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2418,(R Z5752 u103 103),Z2418,Z2418⟩⟩,⟨⟨(R u78 Z274 78),Z3589,(R Z7027 u110 110),(R u78 Z274 78)⟩,⟨Z1126,Z4478,Z7580,Z1126⟩,⟨(R u4 Z1831 4),Z5319,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z6070,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z512 15),Z3780,Z7179,(R u15 Z512 15)⟩,⟨Z1326,Z4597,Z7738,Z1326⟩,⟨Z2040,Z5450,Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z6494,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z712 15),Z4128,(R Z7290 u116 116),(R u15 Z712 15)⟩,⟨Z1476,(R Z5067 u87 87),Z1476,Z1476⟩,⟨Z2217,Z5573,Z2217,Z2217⟩,⟨(R u121 Z2981 121),Z6787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3376,(R Z6957 u116 116),(R u4 Z150 4)⟩,⟨(R u4 Z990 4),Z4309,Z7465,(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),(R Z5210 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z5784,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3642,Z7071,(R u4 Z340 4)⟩,⟨Z1186,Z4506,Z7640,Z1186⟩,⟨(R u53 Z1885 53),Z5354,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z6218 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3805,Z7199,(R u4 Z561 4)⟩,⟨Z1358,Z4629,(R Z7763 u110 110),Z1358⟩,⟨(R u121 Z2112 121),Z5477,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2906 u116 116) u128 128),Z6581,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z4169,(R Z7339 u110 110),(R u15 Z730 15)⟩,⟨(R u32 Z1511 32),Z5090,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2241,(R Z5662 u103 103),Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z6836,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3491,Z6979,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4365,Z7490,(R u117 Z1058 117)⟩,⟨Z1744,(R Z5248 u87 87),Z1744,Z1744⟩,⟨Z2579,Z5830,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z378 68),Z3694,Z7098,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z4532 u103 103),(R Z7676 u116 116),(R u57 Z1242 57)⟩,⟨Z1938,Z5378,Z1938,Z1938⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z613 15),Z3868,(R Z7244 u110 110),(R u15 Z613 15)⟩,⟨Z1384,Z4680,(R Z7787 u110 110),Z1384⟩,⟨Z2154,Z5522,Z2154,Z2154⟩,⟨(R u57 Z2929 57),Z6680,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4206 u87 87),(R Z7386 u116 116),(R u65 Z849 65)⟩,⟨(R u32 Z1555 32),Z5128,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5683,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6886,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3256,(R Z6913 u110 110),(R u65 Z25 65)⟩,⟨Z913,(R Z4252 u87 87),Z7425,Z913⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5159,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2356,(R Z5724 u103 103),Z2356,Z2356⟩⟩,⟨⟨Z228,Z3564,(R Z7005 u110 110),Z228⟩,⟨Z1105,Z4414,(R Z7544 u116 116),Z1105⟩,⟨Z1799,(R Z5287 u87 87),Z1799,Z1799⟩,⟨Z2635,Z5999,Z2635,Z2635⟩⟩,⟨⟨(R Z461 u14 14),Z3737,(R Z7148 u110 110),(R Z461 u14 14)⟩,⟨Z1308,Z4574,(R Z7716 u116 116),Z1308⟩,⟨Z1984,Z5414,Z1984,Z1984⟩,⟨(R u117 Z2788 117),(R Z6442 u116 116),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3934,Z7269,(R u78 Z699 78)⟩,⟨(R u124 Z1436 124),Z4717,(R Z7833 u110 110),(R u124 Z1436 124)⟩,⟨Z2191,Z5550,Z2191,Z2191⟩,⟨(R u57 Z2953 57),Z6757,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,Z6936,(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z4289,(R Z7451 u116 116),Z967⟩,⟨(R u32 Z1618 32),Z5192,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2428 112),Z5760,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u15 Z296 15),Z3595,(R Z7034 u116 116),(R u15 Z296 15)⟩,⟨Z1135,Z4484,Z7594,Z1135⟩,⟨(R u4 Z1837 4),Z5326,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2692 u60 60),Z6122,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z540 u79 79),Z3786,(R Z7184 u110 110),(R Z540 u79 79)⟩,⟨Z1335,Z4605,(R Z7744 u110 110),Z1335⟩,⟨(R u112 Z2067 112),(R Z5456 u103 103),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2843 117),Z6539,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4141,Z7299,(R u15 Z716 15)⟩,⟨Z1495,Z5073,Z1495,Z1495⟩,⟨Z2222,Z5579,Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z6793,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3413,Z6964,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),Z4321,(R Z7470 u110 110),(R u68 Z1008 68)⟩,⟨(R u65 Z1700 65),(R Z5220 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5791,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3674,Z7076,(R u4 Z347 4)⟩,⟨(R u32 Z1197 32),Z4511,Z7652,(R u32 Z1197 32)⟩,⟨(R u117 Z1905 117),Z5359,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z6234,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3823,Z7220,(R u68 Z574 68)⟩,⟨Z1366,Z4634,Z7770,Z1366⟩,⟨(R u121 Z2121 121),Z5484,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2910 u116 116) u128 128),Z6602,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4175,Z7355,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1531,Z5098,Z1531,Z1531⟩,⟨(R (R Z2265 u48 48) u60 60),Z5667,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u124 Z3094 124),(R Z6844 u110 110),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3501,Z6986,(R u68 Z174 68)⟩,⟨(R Z1070 u87 87),Z4376,Z7503,(R Z1070 u87 87)⟩,⟨Z1752,(R Z5256 u87 87),Z1752,Z1752⟩,⟨Z2583,Z5837,Z2583,Z2583⟩⟩,⟨⟨(R u1 Z389 1),Z3712,Z7123,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z4540 u103 103),(R (R Z7683 u110 110) u116 116),(R u121 Z1268 121)⟩,⟨Z1945,Z5385,Z1945,Z1945⟩,⟨(R u53 Z2756 53),(R Z6342 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3876,Z7250,(R u78 Z631 78)⟩,⟨Z1390,Z4689,Z7797,Z1390⟩,⟨Z2161,Z5527,Z2161,Z2161⟩,⟨(R u121 Z2933 121),Z6715,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z873,(R Z4214 u87 87),(R (R Z7393 u110 110) u116 116),Z873⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5136,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2299,Z5696,Z2299,Z2299⟩,⟨(R u64 Z3170 64),Z6892,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3183,(R Z6899 u116 116),(R u1 Z9 1)⟩,⟨Z888,(R Z4230 u87 87),Z7402,Z888⟩,⟨Z1564,(R Z5144 u103 103),Z1564,Z1564⟩,⟨Z2319,Z5703,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z182 1),Z3531,Z6993,(R u1 Z182 1)⟩,⟨Z1088,Z4389,(R Z7510 u116 116),Z1088⟩,⟨Z1763,(R (R Z5264 u87 87) u103 103),Z1763,Z1763⟩,⟨(R Z2609 u116 116),Z5862,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3719,Z7131,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z4550 u103 103),Z7694,(R u121 Z1277 121)⟩,⟨Z1954,Z5392,Z1954,Z1954⟩,⟨(R u53 Z2761 53),Z6370,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3881,(R Z7255 u116 116),(R Z651 u79 79)⟩,⟨(R u32 Z1395 32),Z4696,(R Z7804 u110 110),(R u32 Z1395 32)⟩,⟨Z2176,(R Z5533 u103 103),Z2176,Z2176⟩,⟨(R u121 Z2938 121),Z6724,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),Z6922,(R u65 Z30 65)⟩,⟨Z926,Z4265,Z7434,Z926⟩,⟨(R (R Z1605 u79 79) u87 87),Z5168,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2401,(R Z5739 u103 103),Z2401,Z2401⟩⟩,⟨⟨(R Z254 u14 14),Z3574,Z7013,(R Z254 u14 14)⟩,⟨Z1116,Z4420,Z7567,Z1116⟩,⟨(R Z1816 u103 103),(R Z5302 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2660 u116 116),Z6034,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z479 78),Z3746,Z7160,(R u78 Z479 78)⟩,⟨Z1313,Z4584,(R Z7727 u110 110),Z1313⟩,⟨Z1998,Z5427,Z1998,Z1998⟩,⟨(R u53 Z2808 53),Z6463,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3966,(R Z7279 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1468,Z4730,(R (R Z7844 u110 110) u116 116),Z1468⟩,⟨Z2206,Z5558,Z2206,Z2206⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6779,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,Z6941,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4297,(R Z7457 u110 110),(R u4 Z976 4)⟩,⟨(R u32 Z1623 32),(R Z5200 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2485 112),Z5767,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3616,Z7044,(R (R Z329 u79 79) u103 103)⟩,⟨Z1150,Z4493,(R Z7601 u110 110),Z1150⟩,⟨(R u68 Z1857 68),Z5334,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z6162 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z546,Z3793,Z7192,Z546⟩,⟨Z1340,Z4616,(R Z7752 u116 116),Z1340⟩,⟨(R Z2079 u103 103),Z5465,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u64 Z2876 64),(R Z6554 u110 110),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4150,Z7304,(R u15 Z721 15)⟩,⟨Z1500,Z5079,Z1500,Z1500⟩,⟨Z2233,(R Z5653 u103 103),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6804 u116 116),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3462,Z6972,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z4353,(R Z7477 u116 116),(R u53 Z1032 53)⟩,⟨Z1720,(R Z5227 u87 87),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5812,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3683,Z7083,(R u68 Z365 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z4517 u103 103),(R Z7663 u110 110),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1924,(R Z5368 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z6294,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3837,Z7232,(R u68 Z586 68)⟩,⟨Z1372,Z4645,(R Z7778 u110 110),Z1372⟩,⟨Z2131,Z5497,Z2131,Z2131⟩,⟨(R u57 Z2918 57),(R Z6622 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4185,Z7364,(R u1 Z817 1)⟩,⟨(R u78 Z1536 78),Z5107,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u124 Z2271 124),Z5674,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z6861 u116 116),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3207 u110 110) u128 128),Z6905,(R u1 Z17 1)⟩,⟨Z897,(R Z4238 u87 87),(R Z7409 u116 116),Z897⟩,⟨Z1568,Z5149,Z1568,Z1568⟩,⟨(R Z2342 u110 110),(R Z5712 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u65 Z208 65),Z3538,(R Z6997 u110 110),(R u65 Z208 65)⟩,⟨Z1098,Z4400,Z7522,Z1098⟩,⟨Z1773,(R Z5273 u87 87),Z1773,Z1773⟩,⟨Z2618,Z5871,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z428 65),Z3725,Z7137,(R u65 Z428 65)⟩,⟨Z1288,Z4556,Z7702,Z1288⟩,⟨(R Z1971 u110 110),Z5404,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2781 117),(R Z6394 u116 116),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3885,Z7260,(R u78 Z683 78)⟩,⟨(R Z1418 u60 60),Z4704,(R Z7810 u116 116),(R Z1418 u60 60)⟩,⟨(R Z2184 u110 110),(R Z5540 u103 103),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2942 121),Z6738,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u32 Z3273 32) 64),Z6926,(R u65 Z34 65)⟩,⟨Z940,Z4273,Z7441,Z940⟩,⟨(R u32 Z1611 32),Z5179,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,(R Z5745 u103 103),Z2415,Z2415⟩⟩,⟨⟨Z264,Z3579,Z7019,Z264⟩,⟨Z1123,Z4473,(R Z7576 u116 116),Z1123⟩,⟨(R u4 Z1825 4),(R Z5309 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6062,Z2667,Z2667⟩⟩,⟨⟨Z493,Z3775,(R (R Z7168 u110 110) u116 116),Z493⟩,⟨Z1317,Z4588,Z7735,Z1317⟩,⟨Z2030,Z5444,Z2030,Z2030⟩,⟨(R u53 Z2818 53),(R Z6478 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4122 u87 87),Z7284,(R u15 Z709 15)⟩,⟨Z1472,(R Z5063 u87 87),Z1472,Z1472⟩,⟨Z2214,Z5564,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z6784,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,Z6947,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z4306,Z7462,(R u4 Z986 4)⟩,⟨(R u32 Z1627 32),(R Z5206 u87 87),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z5779,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨Z334,Z3629,Z7053,Z334⟩,⟨Z1155,Z4499,Z7634,Z1155⟩,⟨Z1871,Z5339,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6197,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3800,Z7196,(R u4 Z555 4)⟩,⟨Z1348,Z4625,(R Z7759 u110 110),Z1348⟩,⟨(R u57 Z2095 57),Z5472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,Z6570,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z725 15),Z4165,Z7333,(R u15 Z725 15)⟩,⟨Z1505,Z5086,Z1505,Z1505⟩,⟨Z2238,(R Z5658 u103 103),Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z6823,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3481,Z6976,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4361,(R (R Z7484 u110 110) u116 116),(R u53 Z1041 53)⟩,⟨Z1736,(R Z5233 u87 87),Z1736,Z1736⟩,⟨Z2572,Z5826,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R Z7091 u110 110),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R Z4524 u103 103),(R Z7671 u116 116),(R Z1234 u96 96)⟩,⟨Z1933,Z5373,Z1933,Z1933⟩,⟨(R u117 Z2749 117),Z6310,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3854,Z7238,(R u68 Z592 68)⟩,⟨Z1376,Z4676,(R Z7783 u110 110),Z1376⟩,⟨Z2147,Z5505,Z2147,Z2147⟩,⟨(R u57 Z2926 57),Z6644,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4190 u87 87),Z7374,(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z5113,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2279 112),Z5679,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6878 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3218 64),Z6909,(R u65 Z22 65)⟩,⟨Z905,(R Z4248 u87 87),(R Z7421 u116 116),Z905⟩,⟨(R u15 Z1572 15),Z5155,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2347,(R Z5717 u103 103),Z2347,Z2347⟩⟩,⟨⟨(R u65 Z218 65),Z3543,Z7002,(R u65 Z218 65)⟩,⟨Z1102,Z4406,(R Z7527 u110 110),Z1102⟩,⟨Z1788,(R Z5281 u87 87),Z1788,Z1788⟩,⟨Z2623,Z5990,Z2623,Z2623⟩⟩,⟨⟨Z440,Z3732,(R Z7141 u110 110),Z440⟩,⟨Z1300,Z4569,(R Z7710 u116 116),Z1300⟩,⟨(R Z1975 u110 110),Z5410,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2785 117),Z6422,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3902,Z7265,(R u78 Z690 78)⟩,⟨(R u124 Z1429 124),Z4713,(R Z7821 u116 116),(R u124 Z1429 124)⟩,⟨(R Z2188 u110 110),Z5546,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2946,(R Z6746 u116 116),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3321,Z6932,(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z4281,Z7447,Z958⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5186,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u15 Z2419 15),Z5753,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨Z277,Z3591,Z7028,Z277⟩,⟨Z1127,Z4480,(R Z7586 u116 116),Z1127⟩,⟨(R u4 Z1833 4),Z5321,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,(R Z6086 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z517,Z3782,Z7180,Z517⟩,⟨Z1328,Z4598,Z7741,Z1328⟩,⟨(R Z2052 u48 48),Z5452,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2822 53),Z6502,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4133,Z7295,(R u15 Z713 15)⟩,⟨Z1479,(R Z5069 u87 87),Z1479,Z1479⟩,⟨Z2219,Z5575,Z2219,Z2219⟩,⟨(R u121 Z2982 121),(R Z6789 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3380,Z6959,(R u4 Z151 4)⟩,⟨(R u68 Z999 68),Z4310,(R Z7466 u116 116),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),(R Z5214 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 Z2505 112) u128 128),Z5785,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3645,Z7072,(R u4 Z341 4)⟩,⟨(R u32 Z1190 32),Z4508,(R Z7641 u116 116),(R u32 Z1190 32)⟩,⟨(R u53 Z1888 53),Z5355,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z6220 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3806,(R Z7200 u116 116),(R u4 Z563 4)⟩,⟨Z1359,Z4630,(R (R Z7764 u110 110) u116 116),Z1359⟩,⟨(R u121 Z2115 121),Z5479,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z6588 u110 110),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4170,(R Z7341 u116 116),(R u15 Z731 15)⟩,⟨(R u32 Z1513 32),Z5093,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2242,Z5663,Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z6837 u116 116),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3493,(R Z6980 u116 116),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z4366,Z7492,(R u117 Z1059 117)⟩,⟨Z1746,(R Z5249 u87 87),Z1746,Z1746⟩,⟨Z2580,Z5831,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z379 68),Z3696,(R Z7114 u110 110),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z4533 u103 103),(R Z7678 u110 110),(R u57 Z1248 57)⟩,⟨Z1939,Z5380,Z1939,Z1939⟩,⟨Z2753,Z6322,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z615 15),Z3873,Z7245,(R u15 Z615 15)⟩,⟨Z1386,Z4685,Z7788,Z1386⟩,⟨Z2157,Z5523,Z2157,Z2157⟩,⟨(R u121 Z2930 121),(R Z6682 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z859,(R Z4208 u87 87),(R Z7388 u110 110),Z859⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5129,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5685,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6887,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,Z6914,(R u65 Z26 65)⟩,⟨Z914,Z4254,Z7428,Z914⟩,⟨(R (R Z1601 u87 87) u96 96),Z5161,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2365,(R Z5726 u103 103),Z2365,Z2365⟩⟩,⟨⟨(R Z249 u14 14),Z3566,Z7006,(R Z249 u14 14)⟩,⟨Z1110,Z4416,(R Z7553 u110 110),Z1110⟩,⟨Z1805,(R Z5288 u87 87),Z1805,Z1805⟩,⟨Z2637,Z6002,Z2637,Z2637⟩⟩,⟨⟨(R Z462 u14 14),Z3738,(R Z7150 u116 116),(R Z462 u14 14)⟩,⟨Z1309,Z4576,(R Z7719 u110 110),Z1309⟩,⟨Z1985,Z5417,Z1985,Z1985⟩,⟨(R u117 Z2789 117),Z6450,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3938,Z7273,(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1441 u96 96),Z4718,(R Z7837 u110 110),(R Z1441 u96 96)⟩,⟨Z2194,Z5551,Z2194,Z2194⟩,⟨(R u57 Z2954 57),Z6758,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3337,Z6937,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),Z4290,Z7453,(R Z968 u87 87)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5194 u87 87),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u112 Z2430 112),Z5762,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z297,Z3596,Z7037,Z297⟩,⟨Z1137,Z4489,Z7597,Z1137⟩,⟨(R u4 Z1838 4),Z5328,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6130,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3787,Z7185,(R Z541 u79 79)⟩,⟨Z1336,Z4606,(R Z7746 u116 116),Z1336⟩,⟨(R u112 Z2070 112),(R Z5458 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2857 u87 87) u103 103),Z6542,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u15 Z717 15),Z4142,Z7300,(R u15 Z717 15)⟩,⟨Z1496,Z5074,Z1496,Z1496⟩,⟨Z2223,Z5580,Z2223,Z2223⟩,⟨(R u57 Z3012 57),Z6796,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3417,Z6965,(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),Z4322,Z7471,(R u68 Z1010 68)⟩,⟨(R u65 Z1703 65),(R Z5221 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5792,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3675,Z7077,(R u4 Z351 4)⟩,⟨Z1205,Z4512,Z7654,Z1205⟩,⟨(R u117 Z1907 117),Z5361,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6260,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3829,(R Z7223 u110 110),(R u68 Z577 68)⟩,⟨Z1367,Z4636,Z7771,Z1367⟩,⟨(R u121 Z2123 121),Z5486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2911 u116 116) u128 128),Z6606,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4176,Z7356,(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1532 78),Z5100,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2266 u60 60),Z5668,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R Z6852 u110 110),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3505,(R Z6988 u110 110),Z175⟩,⟨Z1076,(R Z4380 u103 103),Z7504,Z1076⟩,⟨Z1755,(R Z5257 u87 87),Z1755,Z1755⟩,⟨Z2584,Z5855,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z392 1),Z3713,(R Z7124 u110 110),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z4545 u103 103),(R Z7685 u116 116),(R u121 Z1270 121)⟩,⟨Z1947,Z5386,Z1947,Z1947⟩,⟨(R u53 Z2757 53),Z6350,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3877,Z7251,(R u78 Z632 78)⟩,⟨Z1391,Z4690,(R Z7799 u110 110),Z1391⟩,⟨Z2162,Z5528,Z2162,Z2162⟩,⟨(R u121 Z2934 121),Z6716,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z877,(R Z4220 u87 87),Z7398,Z877⟩,⟨(R u32 Z1560 32),Z5137,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2304,Z5697,Z2304,Z2304⟩,⟨(R u64 Z3171 64),Z6893,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3202,Z6901,(R u1 Z12 1)⟩,⟨Z890,(R Z4232 u87 87),Z7403,Z890⟩,⟨(R u15 Z1565 15),(R Z5146 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2320,Z5704,Z2320,Z2320⟩⟩,⟨⟨(R u65 Z202 65),Z3533,Z6994,(R u65 Z202 65)⟩,⟨Z1090,Z4390,Z7513,Z1090⟩,⟨Z1764,(R (R Z5266 u87 87) u103 103),Z1764,Z1764⟩,⟨(R Z2610 u116 116),Z5864,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3721,Z7132,(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z4552 u103 103),(R Z7695 u116 116),(R u121 Z1279 121)⟩,⟨Z1962,Z5393,Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6374,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3882,Z7257,(R u78 Z679 78)⟩,⟨(R u32 Z1399 32),Z4701,Z7805,(R u32 Z1399 32)⟩,⟨Z2177,(R Z5534 u103 103),Z2177,Z2177⟩,⟨(R u121 Z2939 121),Z6725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,Z6923,(R u65 Z31 65)⟩,⟨Z930,Z4266,Z7435,Z930⟩,⟨(R u32 Z1607 32),Z5170,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2412,(R Z5741 u103 103),Z2412,Z2412⟩⟩,⟨⟨(R u78 Z256 78),Z3575,Z7016,(R u78 Z256 78)⟩,⟨Z1117,(R Z4469 u103 103),Z7568,Z1117⟩,⟨(R Z1817 u103 103),(R Z5303 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2661 u116 116),Z6038,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z482,Z3749,(R Z7163 u110 110),Z482⟩,⟨Z1314,Z4585,(R (R Z7728 u110 110) u116 116),Z1314⟩,⟨Z2001,Z5429,Z2001,Z2001⟩,⟨(R u53 Z2809 53),Z6466,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z706 15),Z3967,Z7280,(R u15 Z706 15)⟩,⟨Z1469,Z4731,(R (R Z7849 u110 110) u116 116),Z1469⟩,⟨Z2207,Z5560,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6780,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R Z6942 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4298,Z7458,(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5202 u87 87),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u112 Z2487 112),Z5775,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3619,Z7048,(R (R Z330 u87 87) u103 103)⟩,⟨Z1151,Z4494,Z7615,Z1151⟩,⟨(R u68 Z1859 68),Z5335,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),(R Z6163 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3794,Z7193,(R u4 Z548 4)⟩,⟨Z1341,Z4617,Z7754,Z1341⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R u64 Z2877 64),Z6558,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4156,(R Z7305 u116 116),(R u15 Z722 15)⟩,⟨(R u32 Z1501 32),Z5080,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2234,(R Z5654 u103 103),Z2234,Z2234⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6809,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3465,Z6973,(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),Z4354,(R Z7479 u110 110),(R u53 Z1033 53)⟩,⟨Z1726,(R Z5229 u87 87),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5813,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3684,Z7085,(R u68 Z366 68)⟩,⟨(R Z1231 u87 87),(R Z4520 u103 103),Z7664,(R Z1231 u87 87)⟩,⟨Z1925,(R Z5369 u103 103),Z1925,Z1925⟩,⟨(R u117 Z2745 117),Z6298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3839,(R Z7234 u110 110),(R u68 Z587 68)⟩,⟨Z1373,Z4646,Z7779,Z1373⟩,⟨Z2136,Z5498,Z2136,Z2136⟩,⟨(R u57 Z2920 57),Z6630,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4186,Z7365,(R u1 Z823 1)⟩,⟨(R u78 Z1543 78),Z5109,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2273 112),Z5675,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6871,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3208 u110 110) u128 128),Z6906,(R u1 Z18 1)⟩,⟨Z899,(R Z4240 u87 87),Z7412,Z899⟩,⟨(R u15 Z1569 15),Z5151,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2344 u110 110),(R Z5713 u103 103),(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u65 Z212 65),Z3539,Z6998,(R u65 Z212 65)⟩,⟨Z1099,Z4402,Z7523,Z1099⟩,⟨Z1776,(R Z5275 u87 87),Z1776,Z1776⟩,⟨Z2620,Z5962,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z430 65),Z3726,Z7138,(R u65 Z430 65)⟩,⟨Z1291,Z4557,(R Z7703 u116 116),Z1291⟩,⟨(R Z1972 u110 110),Z5406,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2782 117),Z6410,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3886,(R Z7261 u110 110),(R u78 Z684 78)⟩,⟨Z1422,Z4705,(R Z7812 u110 110),Z1422⟩,⟨(R Z2185 u110 110),(R Z5541 u103 103),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2943 121),Z6740,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u32 Z3279 32) 64),Z6927,Z35⟩,⟨Z941,Z4277,Z7444,Z941⟩,⟨(R u32 Z1612 32),Z5181,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u15 Z2416 15),(R Z5748 u103 103),(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u78 Z268 78),Z3581,(R Z7023 u110 110),(R u78 Z268 78)⟩,⟨Z1124,Z4474,Z7578,Z1124⟩,⟨(R u4 Z1827 4),(R Z5312 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6065,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z500 15),Z3776,Z7173,(R u15 Z500 15)⟩,⟨Z1320,Z4589,Z7736,Z1320⟩,⟨Z2033,Z5446,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6481,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4124 u87 87),(R Z7287 u110 110),(R u15 Z710 15)⟩,⟨Z1473,(R Z5064 u87 87),Z1473,Z1473⟩,⟨Z2215,Z5565,Z2215,Z2215⟩,⟨(R u121 Z2979 121),Z6785,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z6951,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4307,Z7463,(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),(R Z5207 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z5781,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3637,(R Z7064 u110 110),(R u4 Z335 4)⟩,⟨Z1182,Z4500,Z7637,Z1182⟩,⟨(R u53 Z1874 53),(R Z5352 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6202,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3801,Z7197,(R u4 Z557 4)⟩,⟨Z1349,Z4626,Z7760,Z1349⟩,⟨(R u57 Z2100 57),Z5473,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z6577,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z728 15),Z4166,Z7334,(R u15 Z728 15)⟩,⟨Z1507,Z5087,Z1507,Z1507⟩,⟨Z2239,(R Z5659 u103 103),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z6825 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3483,Z6977,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4362,(R Z7486 u116 116),(R u53 Z1043 53)⟩,⟨Z1741,(R Z5234 u87 87),Z1741,Z1741⟩,⟨Z2573,Z5827,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z373 68),Z3691,(R Z7093 u116 116),(R u68 Z373 68)⟩,⟨Z1235,(R Z4529 u103 103),(R Z7674 u110 110),Z1235⟩,⟨Z1935,Z5374,Z1935,Z1935⟩,⟨(R u117 Z2750 117),Z6312,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,Z3861,Z7239,Z599⟩,⟨Z1377,Z4677,Z7784,Z1377⟩,⟨Z2149,Z5508,Z2149,Z2149⟩,⟨(R u57 Z2927 57),Z6662,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4198 u87 87),Z7380,(R u65 Z843 65)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨(R u124 (R u112 Z2280 112) 124),Z5681,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6884,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3221 64),Z6910,(R u65 Z23 65)⟩,⟨Z908,(R Z4249 u87 87),Z7423,Z908⟩,⟨(R u15 Z1573 15),Z5156,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2353,(R Z5721 u103 103),Z2353,Z2353⟩⟩,⟨⟨(R u65 Z219 65),Z3550,Z7003,(R u65 Z219 65)⟩,⟨Z1103,Z4408,Z7533,Z1103⟩,⟨Z1790,(R Z5283 u87 87),Z1790,Z1790⟩,⟨Z2633,Z5996,Z2633,Z2633⟩⟩,⟨⟨Z450,Z3733,Z7142,Z450⟩,⟨Z1302,Z4570,(R Z7714 u110 110),Z1302⟩,⟨(R Z1976 u110 110),Z5411,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2786 117),Z6423,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3910,Z7266,(R u78 Z692 78)⟩,⟨(R u124 Z1430 124),Z4714,(R Z7823 u110 110),(R u124 Z1430 124)⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6755,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,Z6934,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),Z4282,(R Z7449 u110 110),(R Z964 u87 87)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5188,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u15 Z2420 15),Z5757,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨Z281,Z3593,(R Z7031 u110 110),Z281⟩,⟨Z1128,Z4481,Z7588,Z1128⟩,⟨(R u4 Z1834 4),Z5323,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2690 u60 60),Z6090,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z529,Z3783,Z7181,Z529⟩,⟨Z1329,Z4600,Z7742,Z1329⟩,⟨(R Z2055 u48 48),Z5453,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2833 117),Z6536,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z714 15),Z4134,Z7296,(R u15 Z714 15)⟩,⟨Z1485,(R Z5071 u87 87),Z1485,Z1485⟩,⟨Z2220,Z5576,Z2220,Z2220⟩,⟨Z2999,Z6790,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3384,Z6960,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),Z4311,Z7468,(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),(R Z5216 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z5788,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3651,Z7073,(R u4 Z345 4)⟩,⟨(R u32 Z1191 32),Z4509,Z7643,(R u32 Z1191 32)⟩,⟨(R u53 Z1891 53),Z5357,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6222,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3808,(R Z7211 u110 110),(R u4 Z564 4)⟩,⟨Z1363,Z4632,(R Z7766 u116 116),Z1363⟩,⟨(R u121 Z2117 121),Z5482,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2908 u116 116),Z6590,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z758,Z4173,(R Z7349 u110 110),Z758⟩,⟨(R u32 Z1515 32),Z5094,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2246,Z5664,Z2246,Z2246⟩,⟨(R u121 Z3041 121),Z6839,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3498,Z6982,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4368,(R Z7499 u116 116),(R u117 Z1067 117)⟩,⟨Z1749,(R Z5250 u87 87),Z1749,Z1749⟩,⟨Z2581,Z5833,Z2581,Z2581⟩⟩,⟨⟨Z384,Z3707,Z7119,Z384⟩,⟨(R u57 Z1253 57),(R Z4537 u103 103),Z7679,(R u57 Z1253 57)⟩,⟨Z1942,Z5381,Z1942,Z1942⟩,⟨(R u53 Z2754 53),Z6326,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z618,Z3874,(R Z7246 u116 116),Z618⟩,⟨Z1388,Z4686,(R Z7791 u110 110),Z1388⟩,⟨Z2158,Z5524,Z2158,Z2158⟩,⟨(R u121 Z2931 121),(R Z6690 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z864,(R (R Z4210 u87 87) u103 103),Z7389,Z864⟩,⟨(R u32 Z1557 32),Z5130,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6889,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),(R Z6915 u116 116),(R u65 Z27 65)⟩,⟨Z915,Z4257,(R Z7430 u110 110),Z915⟩,⟨(R (R Z1602 u79 79) u96 96),Z5163,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z5728 u103 103),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3568,Z7009,(R Z250 u14 14)⟩,⟨Z1113,Z4417,(R Z7559 u116 116),Z1113⟩,⟨(R Z1813 u103 103),(R Z5290 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,Z6006,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z472 78),Z3739,Z7155,(R u78 Z472 78)⟩,⟨Z1310,Z4581,Z7720,Z1310⟩,⟨Z1986,Z5423,Z1986,Z1986⟩,⟨Z2805,Z6454,Z2805,Z2805⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3942,(R Z7274 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1447,Z4719,(R (R Z7838 u110 110) u116 116),Z1447⟩,⟨Z2195,Z5554,Z2195,Z2195⟩,⟨(R u57 Z2955 57),(R Z6760 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3339,Z6938,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),Z4293,Z7454,(R Z969 u87 87)⟩,⟨(R u32 Z1620 32),(R Z5196 u87 87),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2433 112),Z5763,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u15 Z301 15),Z3613,Z7038,(R u15 Z301 15)⟩,⟨Z1141,Z4490,Z7598,Z1141⟩,⟨(R u68 Z1848 68),(R Z5329 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z6138,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z543,Z3789,Z7189,Z543⟩,⟨Z1337,Z4608,Z7749,Z1337⟩,⟨(R u112 Z2071 112),(R Z5460 u103 103),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2859,Z6544,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z718 15),(R Z4145 u103 103),Z7301,(R u15 Z718 15)⟩,⟨Z1497,Z5076,Z1497,Z1497⟩,⟨Z2224,Z5582,Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z6797,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3420,(R Z6967 u110 110),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4330,(R Z7472 u116 116),(R u68 Z1013 68)⟩,⟨Z1706,(R Z5223 u87 87),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5794,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3677,(R Z7078 u110 110),(R u4 Z352 4)⟩,⟨Z1221,(R Z4513 u103 103),(R Z7656 u110 110),Z1221⟩,⟨(R u117 Z1914 117),Z5362,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6262,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3830,Z7224,(R u68 Z580 68)⟩,⟨Z1368,Z4641,(R Z7772 u110 110),Z1368⟩,⟨(R u121 Z2125 121),Z5487,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),Z6610,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4181,(R Z7358 u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1533,Z5101,Z1533,Z1533⟩,⟨(R (R Z2267 u48 48) u60 60),Z5670,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6853,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3527,Z6989,(R u1 Z176 1)⟩,⟨Z1082,Z4382,Z7505,Z1082⟩,⟨Z1760,(R (R Z5258 u87 87) u103 103),Z1760,Z1760⟩,⟨Z2585,Z5856,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z396 1),Z3715,Z7128,(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z4546 u103 103),Z7688,(R u121 Z1271 121)⟩,⟨Z1948,Z5388,Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z6354,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3878,Z7252,(R u78 Z633 78)⟩,⟨Z1392,Z4692,Z7800,Z1392⟩,⟨Z2164,Z5530,Z2164,Z2164⟩,⟨(R u121 Z2935 121),Z6717,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z879,(R Z4221 u87 87),Z7399,Z879⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5138 u103 103),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2308,Z5698,Z2308,Z2308⟩,⟨(R u64 Z3172 64),Z6894,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37867 ok37867)
