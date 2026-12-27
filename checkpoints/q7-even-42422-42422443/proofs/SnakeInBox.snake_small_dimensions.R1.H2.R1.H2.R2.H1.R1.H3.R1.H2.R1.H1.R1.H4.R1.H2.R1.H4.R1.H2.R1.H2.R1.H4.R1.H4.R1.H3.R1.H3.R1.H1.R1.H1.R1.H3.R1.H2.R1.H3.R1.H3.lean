import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s40110 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7986798647) (lf 6936804512115580141582) (lf 90117)) (node (lf 12013854883) (lf 737285) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198964) (lf 139651802185806) (lf 138551150198964) (lf 138551150198964)) (node (lf 66526426865737) (lf 963886874530332756) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1253509) (lf 3195149) (lf 6936804524210208047140) (lf 1253509)) (node (lf 3154485291) (lf 95666437832750) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 9371729710346070769708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338129) (lf 1044959917515800588) (lf 6510338129) (lf 6510338129))) (node (node (lf 5436219409) (lf 3277113) (lf 1153040264479834172) (lf 5436219409)) (node (lf 131404458745999) (lf 1135023662652096519) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 1035923578652672046) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1022413883442593828) (lf 15638241481) (lf 15638241481))) (node (node (lf 12416393365) (lf 3539303) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930791) (lf 11677384750) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 1035953265466703926) (lf 14295916691) (lf 14295916691)) (node (lf 17248919761) (lf 1022435875286089788) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1138823) (lf 1007675) (lf 6789140490831622602772) (lf 1138823)) (node (lf 125905692598437) (lf 1106040) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 786522) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087635) (lf 9298194957620464107604) (lf 6376087635) (lf 6376087635))) (node (node (lf 9597722763) (lf 3162391) (lf 1153025969352065062) (lf 9597722763)) (node (lf 1417261) (lf 98964972765236) (lf 1417261) (lf 1417261)) (node (lf 127008023044291) (lf 837764096744439852) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 1044959917650018318) (lf 1859779) (lf 1859779))) (node (node (lf 14161191059) (lf 3227973) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 126452763508832) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 7822257255745224917044) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 1022421580158320678) (lf 1941707) (lf 1941707))) (node (node (lf 102265185853586) (lf 3375481) (lf 102265185853586) (lf 102265185853586)) (node (lf 66524279136281) (lf 113261777895476) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311307415701) (lf 9371900854828492554298) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 1022431477776384068) (lf 974947) (lf 974947)))) (node (node (node (lf 1155205) (lf 14093884496544902398014) (lf 7674539171474529533974) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 86870344859678) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228325425) (lf 139653412798566) (lf 4228325425) (lf 4228325425)) (node (lf 1567320846086340684) (lf 1035953265466703962) (lf 1567320846086340684) (lf 1567320846086340684))) (node (node (lf 112709673787531) (lf 3195173) (lf 8191327243009885143088) (lf 112709673787531)) (node (lf 97318390243469) (lf 125353251864630) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 9298122878036193493036) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 1022439171136667668) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 810731505810817156) (lf 3260753) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 94568603549726) (lf 12550824099) (lf 12550824099)) (node (lf 113813078204559) (lf 98962489688116) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941733) (lf 1022435874480783408) (lf 1941733) (lf 1941733))) (node (node (lf 34636696870935) (lf 3383707) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124557991190806554) (lf 786486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 8486529196882861523002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 140752723837016) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598023) (lf 3162371) (lf 7969849206241004863510) (lf 598023)) (node (lf 7046766629) (lf 94564442800133) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 963857189729648670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909873183) (lf 1022395190134030348) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 113811198828687) (lf 3457327) (lf 7969885253729721565240) (lf 113811198828687)) (node (lf 34637770711055) (lf 112159112495180) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107521091) (lf 1135002771930923054) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394278) (lf 140752723296278) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 963853893275631750) (lf 3539291) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 95669054717996) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396644407632502259728) (lf 1135009369000722486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449731119) (lf 999900278990553144) (lf 7449731119) (lf 7449731119))) (node (node (lf 999903581552459926) (lf 12080685108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094124085) (lf 139650460008506) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 1135019264605683788) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 7969930265536739541004) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548871) (lf 16577781975) (lf 1153022669206519822) (lf 548871)) (node (lf 55528357404707) (lf 1089632) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (node (lf 103971162662587912732344344) (lf 116554675732564) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1384593) (lf 3162383) (lf 7969822192339821985828) (lf 1384593)) (node (lf 3959775267) (lf 95666438078510) (lf 3959775267) (lf 3959775267)) (node (lf 56630151028807) (lf 9371756731943835041836) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338129) (lf 1022401787338113038) (lf 6510338129) (lf 6510338129))) (node (node (lf 11879456909) (lf 3440955) (lf 8191291221909447508030) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 1026938371710943318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 8486529190285791756334) (lf 114912724033677) (lf 114912724033677)) (node (lf 893027) (lf 1022421580024102948) (lf 893027) (lf 893027))) (node (node (lf 1269787) (lf 3342697) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 116559910174766) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 139646433427510) (lf 1744981) (lf 1744981)) (node (lf 17248886961) (lf 1044959920737026108) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 1204363) (lf 2072701) (lf 1153018271562596372) (lf 1204363)) (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672815) (lf 16912449626) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510305365) (lf 117655797973078) (lf 6510305365) (lf 6510305365))) (node (node (lf 10403045515) (lf 3293463) (lf 7231952435987167510576) (lf 10403045515)) (node (lf 33538393350157) (lf 1035926879402246196) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 918828888426643500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 1022401787740766228) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3162439) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 139647037456480) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465414) (lf 7896125296833490157620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (node (lf 101716906541208) (lf 12080382004) (lf 101716906541208) (lf 101716906541208)) (node (lf 972894631594852500) (lf 963872582892437562) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 679987) (lf 140752723673156) (lf 679987) (lf 679987)))) (node (node (node (lf 1105927) (lf 141304358953151) (lf 7305658333195195957270) (lf 1105927)) (node (lf 783718705347707014) (lf 1134993976442454046) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 499761) (lf 6641602572536254922782) (lf 499761) (lf 499761)) (node (lf 53332690034767) (lf 1144052852273938522) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7527046280383705464964) (lf 3162407) (lf 7010609525898806263864) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 918836587491065914) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 1135001672419590188) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1022407285433204758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 954862087250813060) (lf 3473751) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538930286629) (lf 102265185058846) (lf 33538930286629) (lf 33538930286629)) (node (lf 131406606491791) (lf 1144013269855060020) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484325) (lf 140752723509296) (lf 16980484325) (lf 16980484325))) (node (node (lf 87421577519247) (lf 3506559) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399648939) (lf 16912449590) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441748167) (lf 9372080998813587701818) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 6493947545257412608012) (lf 1728691) (lf 1728691)))) (node (node (node (lf 204817) (lf 3326211) (lf 1153043560464629782) (lf 204817)) (node (lf 11342766245) (lf 1035922481221517356) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 1035914782559649822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 105784551419033653416149022) (lf 1022407284762116108) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7600842271574581174406) (lf 3309873) (lf 8191327247407931654200) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 113258623926350) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198019) (lf 837765194242801710) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841))) (node (node (lf 1677910037) (lf 3244383) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 116554273030198) (lf 14027448465) (lf 14027448465)) (node (lf 1958063) (lf 140749837197368) (lf 1958063) (lf 1958063))) (node (node (lf 6509813785) (lf 442375) (lf 6509813785) (lf 6509813785)) (node (lf 68723570860085) (lf 13690994764) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191327264458147414166) (lf 963883575995449422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 6789077437138304417806) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286739) (lf 13872496543863466164312) (lf 1153029266276384782) (lf 286739)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 139652204838996) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 1135023662652145748) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1646761) (lf 3293455) (lf 1153024869706203172) (lf 1646761)) (node (lf 12550774955) (lf 837768495663366196) (lf 12550774955) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 7527109346167288709164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 1022418280012775438) (lf 6510288977) (lf 6510288977))) (node (node (lf 1543675923) (lf 3350935) (lf 1153040265150922822) (lf 1543675923)) (node (lf 3288719405) (lf 8926265434) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 9371981913024715604014) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007727) (lf 1022435873675477028) (lf 1007727) (lf 1007727))) (node (node (lf 10404224882845061103626) (lf 3285391) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93696104730989123407757334) (lf 125356003328046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385285) (lf 9298077849736501100602) (lf 5973385285) (lf 5973385285)) (node (lf 1153052362330144944) (lf 140754334220348) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1597587) (lf 1153060609606975724) (lf 7674674278363839266836) (lf 1597587)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866543) (lf 983136) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389353557) (lf 1135024762163822678) (lf 8389353557) (lf 8389353557))) (node (node (lf 13624369291) (lf 3244315) (lf 7969840213335401267248) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1144013270325116980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 954857685445673004) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 1022418280415428628) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182836929063844724740) (lf 3293511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 1135032459349426276) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 8486430114392524308532) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147))) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (node (lf 12416516248) (lf 138550545711156) (lf 12416516248) (lf 12416516248)) (node (lf 1098997070629994644) (lf 102262635184186) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007267) (lf 1044959921408114758) (lf 2007267) (lf 2007267)))) (node (node (node (lf 581639) (lf 140204310257855) (lf 6936804516513626652694) (lf 581639)) (node (lf 1035923583015338118) (lf 810742499852582956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4765294659) (lf 9371756724247253647390) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 1135033558256894048) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 25840603766799) (lf 3309863) (lf 8191201146618365050936) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 1026922978548154426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 9298194935630231552044) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 846759199962005526) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 84023517438318590189256710) (lf 3227993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125297806) (lf 9371981916323250487348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 1022420481854636088) (lf 16980484269) (lf 16980484269))) (node (node (lf 122606218076303) (lf 8926461959) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911276699) (lf 116560715481146) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881943) (lf 954875277631717452) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 7010555458514021908492) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598057) (lf 3383707) (lf 1153022670011826202) (lf 598057)) (node (lf 11879653541) (lf 1144008872278605868) (lf 11879653541) (lf 11879653541)) (node (lf 125908377182403) (lf 8486529181489698734110) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579551) (lf 846753702403866636) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 139279) (lf 3473717) (lf 1153049060304551992) (lf 139279)) (node (lf 131403519221927) (lf 963886877416013908) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448843) (lf 9371783754641110941742) (lf 5436448843) (lf 5436448843)) (node (lf 66527500754985) (lf 1022424877887946778) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 204821) (lf 3375461) (lf 204821) (lf 204821)) (node (lf 134702322458773) (lf 11543461932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 117654187327542) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 1022421581634715708) (lf 17114718415) (lf 17114718415))) (node (node (lf 794641) (lf 12483354682) (lf 794641) (lf 794641)) (node (lf 8389107757) (lf 138552156323916) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 113256140849230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 6789095451536813932558) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138821) (lf 13872496542763149099064) (lf 1153040261392826382) (lf 1138821)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 126458199326806) (lf 8523341871) (lf 8523341871)) (node (lf 119311374647448) (lf 1135023662652194900) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1812045835) (lf 3227925) (lf 7969822193439333613606) (lf 1812045835)) (node (lf 11745452171) (lf 954862085975212084) (lf 11745452171) (lf 11745452171)) (node (lf 118211393167559) (lf 837764094731173932) (lf 118211393167559) (lf 118211393167559)) (node (lf 811075) (lf 1022425976594284558) (lf 811075) (lf 811075))) (node (node (lf 5570256915) (lf 3522881) (lf 1153043564893814872) (lf 5570256915)) (node (lf 3288702993) (lf 139647037456474) (lf 3288702993) (lf 3288702993)) (node (lf 1062963875027648652) (lf 98962086740020) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443))) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 139649654702126) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307530437) (lf 954865382027067450) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153051262549885104) (lf 1022435875420307518) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 106501) (lf 1139548161054703804) (lf 1153024868632461332) (lf 106501)) (node (lf 56628540203047) (lf 954849991347306526) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796044462) (lf 138553766936676) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389402701) (lf 9372081014206750490710) (lf 8389402701) (lf 8389402701))) (node (node (lf 9887652990688889487364) (lf 3244321) (lf 1153029268558086192) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 116557158711350) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 963864884297777196) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 1022424877485293588) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 99516071190675) (lf 3490127) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 138547391594616) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 8412670159695316156468) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 1022421580829409328) (lf 7315693613) (lf 7315693613))) (node (node (lf 4228112399) (lf 3473789) (lf 4228112399) (lf 4228112399)) (node (lf 34638576050203) (lf 13825065014) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232775721031) (lf 1035930175722487866) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 1044959922079203408) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1630343) (lf 9445881521099197104318) (lf 8191183113528157863958) (lf 1630343)) (node (lf 3825541159) (lf 918828890909671468) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 954849988864278558) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 1135033558257041510) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81605370723245044590043142) (lf 3440941) (lf 8191210153817619808312) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 954875280114745420) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 837765192095285294) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1022431474689376278) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118208171548823) (lf 3359067) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 126454441230366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 954865381221548086) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 1022425979412856888) (lf 7449927759) (lf 7449927759))) (node (node (lf 122608365592727) (lf 11543830572) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224227824150619963546) (lf 125356808634426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631495) (lf 112158239834188) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 7969822179145682452492) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253511) (lf 3260681) (lf 6789194542823244169252) (lf 1253511)) (node (lf 15637815465) (lf 837765197128482862) (lf 15637815465) (lf 15637815465)) (node (lf 125908377247941) (lf 7822203208151649861676) (lf 125908377247941) (lf 125908377247941)) (node (lf 139652943757470) (lf 1022425976460066828) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 3288473613) (lf 3424567) (lf 1153030368875036732) (lf 3288473613)) (node (lf 96218744414351) (lf 1035944471454072916) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 9371900848231422787630) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1022439171539320858) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 729113) (lf 3359079) (lf 729113) (lf 729113)) (node (lf 9002839869819446395028) (lf 11543707692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586627) (lf 125351037239350) (lf 6107586627) (lf 6107586627)) (node (lf 17248936145) (lf 1022425979681292348) (lf 17248936145) (lf 17248936145))) (node (node (lf 11208532131) (lf 13825064967) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 13825212494) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287348809) (lf 1035941170838765646) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 1153011674090078222) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 155653) (lf 7986667575) (lf 7010591488410552565774) (lf 155653)) (node (lf 12013887651) (lf 1089626) (lf 12013887651) (lf 12013887651)) (node (lf 138551150198956) (lf 117661971955796) (lf 138551150198956) (lf 138551150198956)) (node (lf 66526426865689) (lf 963886874932985940) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1384581) (lf 3244301) (lf 7010591500505180471332) (lf 1384581)) (node (lf 3959791659) (lf 1026916381478387758) (lf 3959791659) (lf 3959791659)) (node (lf 8412670172896167501956) (lf 7600869300864496861228) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 794719) (lf 140752723214348) (lf 794719) (lf 794719))) (node (node (lf 9731956877) (lf 3309881) (lf 1153043563014766652) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 1144030862511161428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 95665565417518) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 1022418281489170468) (lf 15638241449) (lf 15638241449))) (node (node (lf 14563877013) (lf 3211625) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930775) (lf 102266258800686) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 1135032458745249846) (lf 14430134467) (lf 14430134467)) (node (lf 17248919729) (lf 999902478013808700) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 1204359) (lf 2072827) (lf 7674584206371291693076) (lf 1204359)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576082975) (lf 15301640282) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376087579) (lf 9371981933915436531796) (lf 6376087579) (lf 6376087579))) (node (node (lf 10403029131) (lf 3211543) (lf 7969930279830390702118) (lf 10403029131)) (node (lf 26941055131685) (lf 98962489376775) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023109831) (lf 9297996777246626889772) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 140752723230734) (lf 1859747) (lf 1859747))) (node (node (lf 10403111059) (lf 3260741) (lf 10403111059) (lf 10403111059)) (node (lf 11879702697) (lf 8926462048) (lf 11879702697) (lf 11879702697)) (node (lf 61029271347279) (lf 837768493180338228) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941675) (lf 1022424878693253158) (lf 1941675) (lf 1941675))) (node (node (lf 102265185853578) (lf 3408249) (lf 102265185853578) (lf 102265185853578)) (node (lf 3825639465) (lf 116560312827956) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771093) (lf 963872580879171642) (lf 134704738771093) (lf 134704738771093)) (node (lf 974931) (lf 1022435875822960708) (lf 974931) (lf 974931)))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 7969687076654419230742) (lf 1220741)) (node (lf 96218610196643) (lf 86870479077406) (lf 96218610196643) (lf 96218610196643)) (node (lf 516153) (lf 16912449656) (lf 516153) (lf 516153)) (node (lf 1567320846488993868) (lf 1135032458745249882) (lf 1567320846488993868) (lf 1567320846488993868))) (node (node (lf 112711552835723) (lf 3227941) (lf 1153040263674527792) (lf 112711552835723)) (node (lf 130304007577765) (lf 8926462006) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 9371909854331165917228) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 1044959918052671508) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 954846693886673028) (lf 3342673) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824083) (lf 95668115193886) (lf 12550824083) (lf 12550824083)) (node (lf 122609439694991) (lf 1026919677798596660) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072813) (lf 1022439173015715888) (lf 2072813) (lf 2072813))) (node (node (lf 52228882915351) (lf 3408255) (lf 52228882915351) (lf 52228882915351)) (node (lf 105016045559987) (lf 15301640246) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151126) (lf 9371972912422530613306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 1044959923018727518) (lf 2056371) (lf 2056371)))) (node (node (node (lf 139269) (lf 3195139) (lf 1153025968278323222) (lf 139269)) (node (lf 3825606697) (lf 94566926254124) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 9371909846634584522782) (lf 1613893) (lf 1613893)) (node (lf 69825364451359) (lf 1022398488668962828) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 6420178585566483398790) (lf 3178801) (lf 8191246182614638837816) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 954876379626373198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 1144009971319881774) (lf 13893214411) (lf 13893214411)) (node (lf 8781695141208057757862) (lf 1022407285701640218) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 963857191877664902) (lf 3244381) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 1144016568389681206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958119) (lf 1022439173552586808) (lf 1958119) (lf 1958119))) (node (node (lf 999903581552459918) (lf 12080021511) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094124077) (lf 113263388508236) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 1135019264605880396) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 6789068429939049660430) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 155659) (lf 139654554501334) (lf 1153024868229808142) (lf 155659)) (node (lf 55528894308389) (lf 786439) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 126458065109076) (lf 4228341807) (lf 4228341807)) (node (lf 103972048106303450790821912) (lf 1026937269984641108) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1646737) (lf 3211535) (lf 1153022670682914852) (lf 1646737)) (node (lf 3959775243) (lf 1144009971790233646) (lf 3959775243) (lf 3959775243)) (node (lf 47834057990211) (lf 918828887084285996) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510288977) (lf 1022407284896333838) (lf 6510288977) (lf 6510288977))) (node (node (lf 14026940557) (lf 3473723) (lf 8191327250706466537534) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 1026938369496236039) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 9298185929530488422446) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007725) (lf 1022424878559035428) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 7896125300132025040954) (lf 48933972369477) (lf 48933972369477)) (node (lf 15638077617) (lf 140750105632828) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1335435) (lf 14020088513050675347516) (lf 6936804515414115024916) (lf 1335435)) (node (lf 8412526040113556504708) (lf 17046683653) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672799) (lf 17046683738) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510305357) (lf 1135024762163773526) (lf 6510305357) (lf 6510305357))) (node (node (lf 11476787339) (lf 3326231) (lf 7969822198936891752496) (lf 11476787339)) (node (lf 33538124849165) (lf 98964972961844) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093574) (lf 918828890037256236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 1022407285298987028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 1035953267547095140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465358) (lf 918833286070501428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859787) (lf 1022439172344627238) (lf 1859787) (lf 1859787))) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (node (lf 12416614568) (lf 125356405981236) (lf 12416614568) (lf 12416614568)) (node (lf 1098997070630109332) (lf 9298122885732774887482) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111830139851395718072385586) (lf 1022431477910601798) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 122887) (lf 141304358887615) (lf 7674593214670058078230) (lf 122887)) (node (lf 8486285992611741450374) (lf 1144001175697211422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 466993) (lf 9371720695450234617886) (lf 466993) (lf 466993)) (node (lf 69825498701915) (lf 1035953265466703968) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 918828891447050372) (lf 3211559) (lf 7231970454783723536440) (lf 918828891447050372)) (node (lf 130303739076749) (lf 954865384510095418) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 1144008871808548908) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 1022408384944848918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 112160789856286) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297862) (lf 1035926877187604532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 140749300523056) (lf 15906676941) (lf 15906676941))) (node (node (lf 105014032031895) (lf 3539327) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648923) (lf 17046683702) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748119) (lf 927853679867445324) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 6789140486433576091660) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 335889) (lf 3416479) (lf 1153018271965249562) (lf 335889)) (node (lf 11879653543) (lf 94566926450732) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943860034904068) (lf 1134993975838195742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 105785658228184424395685918) (lf 1022408384273760268) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7600842271574514024582) (lf 3375413) (lf 8560262128882793775160) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 113258758144078) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197963) (lf 837765194645454894) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755045) (lf 846761398985261082) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 204823) (lf 3318163) (lf 204823) (lf 204823)) (node (lf 134702591025317) (lf 113261241024556) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 116554675683382) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 140752723574840) (lf 17114718439) (lf 17114718439))) (node (node (lf 253969) (lf 1105974) (lf 253969) (lf 253969)) (node (lf 68723570860077) (lf 125358016593996) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061571222) (lf 963883576398102606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 7010438366023221690382) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548883) (lf 13872496543863466164280) (lf 1153030365788028942) (lf 548883)) (node (lf 88255274414891845003001860) (lf 15301927012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 14362034262) (lf 4228309023) (lf 4228309023)) (node (lf 119311441764505) (lf 1144030862041104468) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7379454317793767374980) (lf 3326223) (lf 1153018272770555942) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 918833288956182580) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 7600896322462261133356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 846754801915494414) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3375425) (lf 8191327260602071187536) (lf 1812111379)) (node (lf 3288719401) (lf 9060483162) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 1135002771931463726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 1022439172210409508) (lf 909387) (lf 909387))) (node (node (lf 10404368998033136959498) (lf 3482023) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93696104730988573316399126) (lf 126455514972206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973385237) (lf 9371873833230728282170) (lf 5973385237) (lf 5973385237)) (node (lf 1071986469257216176) (lf 1022424880303865918) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1597603) (lf 9445872513900345131196) (lf 7969822183543728963604) (lf 1597603)) (node (lf 56628540153895) (lf 86870344515614) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200551866527) (lf 16912449632) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389353549) (lf 1144031961552781398) (lf 8389353549) (lf 8389353549))) (node (node (lf 7453250302387237781643) (lf 3277083) (lf 1153024870511509552) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 102263507337270) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416071) (lf 954857687056285740) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 846758100450377748) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 1144039658604183652) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 7896161325630509187124) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 846773493613166640) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2080563215) (lf 3391869) (lf 2080563215) (lf 2080563215)) (node (lf 101716906541208) (lf 139650057355316) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 1135009369000984634) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 140752723689542) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1171591) (lf 9445881521099734106334) (lf 7010591492808599076886) (lf 1171591)) (node (lf 1384489) (lf 810742494416699399) (lf 1384489) (lf 1384489)) (node (lf 5033746499) (lf 9371783745845017919518) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 1144052852273938528) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 43433863667727) (lf 3326247) (lf 1153024871048380472) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 102263507845178) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 1135001672419835948) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 1022420479572934678) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 84023517546404981246148614) (lf 3277145) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 10603937822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 1135006070466347060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 855785090914435128) (lf 15906480301) (lf 15906480301))) (node (node (lf 122608365592731) (lf 10604306462) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415303) (lf 9298113888429124780108) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 1153018271025725452) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 79791760605869320014184452) (lf 3178761) (lf 1153024869035114522) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1144008872412823596) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 9371972897029367824414) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699514015) (lf 1022420478901846028) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473615) (lf 3522869) (lf 7969849227131725791292) (lf 3288473615)) (node (lf 105015240155279) (lf 116557158809684) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 918829989548884014) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 1022425977399590938) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3825410069) (lf 3391845) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 11543511084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1135024762163740726) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 882808887701962812) (lf 17114718383) (lf 17114718383))) (node (node (lf 1297089471254298640) (lf 13691297868) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 68723570810925) (lf 139651667968076) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777753) (lf 1135020364117262414) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7010456380421731205134) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1204357) (lf 1024123) (lf 1153043559927758862) (lf 1204357)) (node (lf 125905692565667) (lf 983045) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 14362280022) (lf 8523341855) (lf 8523341855)) (node (lf 977398781112287384) (lf 1144030862041153620) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1812062219) (lf 3277077) (lf 1153022670817132582) (lf 1812062219)) (node (lf 12550758563) (lf 954862082686615559) (lf 12550758563) (lf 12550758563)) (node (lf 127008023060679) (lf 837764095133827116) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 1022431474152505358) (lf 811043) (lf 811043))) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 125353251864672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 98962489393204) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 1022418281623388198) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 102815008776331) (lf 3506547) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655849) (lf 12080037940) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530389) (lf 8412670162993851039802) (lf 119311307530389) (lf 119311307530389)) (node (lf 974965) (lf 1022439173955239998) (lf 974965) (lf 974965)))) (node (node (node (lf 172037) (lf 2089087) (lf 1153043560330412052) (lf 172037)) (node (lf 88858040197222780681601030) (lf 963857190602063902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650796044446) (lf 139653278580836) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389304397) (lf 126450683084890) (lf 8389304397) (lf 8389304397))) (node (node (lf 9887797105876965343236) (lf 3277089) (lf 1153030368069730352) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 8926216246) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 963864884700430380) (lf 5973286981) (lf 5973286981)) (node (lf 134705543946405) (lf 1022425976996937748) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 139646903238776) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945487) (lf 8486457135990288580660) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 1022424879364341808) (lf 8389501005) (lf 8389501005))) (node (node (lf 6375596047) (lf 3506557) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124558541550665770) (lf 14227767350) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775720983) (lf 102262635233338) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 140752723771472) (lf 2023635) (lf 2023635)))) (node (node (node (lf 139271) (lf 9408965512754617893054) (lf 1153022669743390742) (lf 139271)) (node (lf 7046766631) (lf 954857687928700972) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 954849990474891294) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 1144040757646000230) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 113810124972175) (lf 3457325) (lf 1153025970560024632) (lf 113810124972175)) (node (lf 34637904994343) (lf 112159112249420) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 95663954509870) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118208171532435) (lf 3391835) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 10604183582) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502292552) (lf 102260621656118) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7449927727) (lf 1022431476971077688) (lf 7449927727) (lf 7449927727))) (node (node (lf 122608365592719) (lf 11678031918) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224218816401005428890) (lf 126456320278586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631447) (lf 1135019264605634636) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 1153022669072302092) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384583) (lf 3293449) (lf 6936768495413189017636) (lf 1384583)) (node (lf 15637881001) (lf 918829990421299246) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 7895990184446622285868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139652943691934) (lf 1022431474018287628) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 5435957261) (lf 3473719) (lf 7969930291925018607676) (lf 5435957261)) (node (lf 105015105904783) (lf 116557159006292) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448781) (lf 963865985822670894) (lf 5436448781) (lf 5436448781)) (node (lf 15638257893) (lf 1044959918455324698) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268893333) (lf 3424615) (lf 10268893333) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 138550008840236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 8053850166) (lf 6107586579) (lf 6107586579)) (node (lf 17248936113) (lf 936852083230507068) (lf 17248936113) (lf 17248936113))) (node (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 126457662455886) (lf 139100905971885) (lf 139100905971885)) (node (lf 66526963769431) (lf 1135020364117311566) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 8191102044336818536462) (lf 8523800663) (lf 8523800663)))))) (node (node (node (node (node (lf 90119) (lf 17114783975) (lf 7969822180245194080270) (lf 90119)) (node (lf 8338730055520019054755) (lf 1106010) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 14227816532) (lf 138551150149804) (lf 138551150149804)) (node (lf 66526963769417) (lf 8412679184486756958292) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1646725) (lf 3260685) (lf 7231952429390097743908) (lf 1646725)) (node (lf 3154468899) (lf 1035923580733145134) (lf 3154468899) (lf 3154468899)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1022398488803180558) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879456911) (lf 3359035) (lf 1153049060572987452) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 117656804606038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1135002771931217966) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 846766896543399972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14564139161) (lf 3260777) (lf 14564139161) (lf 14564139161)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1135033558256894006) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 1022439173821022268) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1335431) (lf 2089211) (lf 6789194534027151147028) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 15435874394) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107586587) (lf 117654187360342) (lf 6107586587) (lf 6107586587))) (node (node (lf 11476770955) (lf 3227927) (lf 1153043561538371622) (lf 11476770955)) (node (lf 33538393350181) (lf 1026919680013271092) (lf 33538393350181) (lf 33538393350181)) (node (lf 7896134315035445444742) (lf 9371783753541599313964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3293509) (lf 12013723795) (lf 12013723795)) (node (lf 11879702673) (lf 138547391594592) (lf 11879702673) (lf 11879702673)) (node (lf 52232238784527) (lf 9371783757939645825076) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 1022425978204897318) (lf 1958115) (lf 1958115))) (node (node (lf 102264984453258) (lf 3424633) (lf 102264984453258) (lf 102264984453258)) (node (lf 8120639541) (lf 117659824472116) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 963872581281824826) (lf 134704470204565) (lf 134704470204565)) (node (lf 974899) (lf 1022439174357893188) (lf 974899) (lf 974899)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 8191048005539336503318) (lf 1351813)) (node (lf 127004935774371) (lf 1026907585385365534) (lf 127004935774371) (lf 127004935774371)) (node (lf 516145) (lf 17046683768) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 1135033558256894042) (lf 1826911) (lf 1826911))) (node (node (lf 774698310208405636) (lf 3260709) (lf 1153043562209460272) (lf 774698310208405636)) (node (lf 103915728511117) (lf 138547391594550) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1035922479141044268) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 140752723279892) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 837768498751226002) (lf 98966650126366) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609439662223) (lf 1035926877187555380) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941709) (lf 1044959919931719728) (lf 1941709) (lf 1941709))) (node (node (lf 52231030431771) (lf 3441023) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559979) (lf 15435874358) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038389123694614) (lf 1135009369001230394) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 140752723886174) (lf 1859795) (lf 1859795)))) (node (node (node (lf 335877) (lf 3227907) (lf 8191246163922941165590) (lf 335877)) (node (lf 7046832169) (lf 94564442800135) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 86867861782558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364418639) (lf 1022399588180606988) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7600770206283894702214) (lf 3244337) (lf 1153030368606601272) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 113258623877198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 7527109347266800336942) (lf 13758980291) (lf 13758980291)) (node (lf 9076843046387410583718) (lf 1022408385213284378) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 963857191810515078) (lf 3342685) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447589) (lf 11543167020) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448525) (lf 1135019264605519926) (lf 14027448525) (lf 14027448525)) (node (lf 2089199) (lf 999900280601165880) (lf 2089199) (lf 2089199))) (node (node (lf 999903581552427150) (lf 12080701492) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107771) (lf 117661435084876) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 954876376740692046) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 1153002877996924942) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286731) (lf 66528440295513) (lf 7969849201842958352398) (lf 286731)) (node (lf 55528894341157) (lf 1106016) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 14228062292) (lf 4228341791) (lf 4228341791)) (node (lf 103972048137830297584074776) (lf 1035944469373599828) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 1384601) (lf 3244303) (lf 7674692301558441803812) (lf 1384601)) (node (lf 11745468587) (lf 1144009971924451374) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 1026915279751790636) (lf 56630687948871) (lf 56630687948871)) (node (lf 794713) (lf 1022408384407977998) (lf 794713) (lf 794713))) (node (node (lf 14027202705) (lf 3506491) (lf 1153043563148984382) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 117655797940229) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9371972905825460846638) (lf 130305886822541) (lf 130305886822541)) (node (lf 892971) (lf 1022425978070679588) (lf 892971) (lf 892971))) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855654) (lf 11677679662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 918836585008037946) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248690353) (lf 140752723607612) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 1597579) (lf 141304224719037) (lf 7010591491709087449108) (lf 1597579)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216607263) (lf 15301640288) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389402715) (lf 1144031961552732246) (lf 8389402715) (lf 8389402715))) (node (node (lf 13624270987) (lf 3162395) (lf 8191183127821809025072) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 98964099989511) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489704943750) (lf 9298077842039919706156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 1022408384810631188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 125353252028516) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 8412634130898297126964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 1044959919260631078) (lf 1859755) (lf 1859755))) (node (node (lf 2080595983) (lf 3187075) (lf 2080595983) (lf 2080595983)) (node (lf 12416614552) (lf 126455917625396) (lf 12416614552) (lf 12416614552)) (node (lf 9002984002601856041108) (lf 102261024571450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023669) (lf 1022435875957178438) (lf 2023669) (lf 2023669)))) (node (node (node (lf 188423) (lf 141304358756543) (lf 1153012774138593302) (lf 188423)) (node (lf 1035920284480454790) (lf 783720902088310828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441185969646010416) (lf 9371729702649489375262) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332690034719) (lf 125352379449440) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 918828891648401540) (lf 3227943) (lf 7674692312553558081592) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 102263507599418) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 1135001672419639340) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1022413882503069718) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 47832447049751) (lf 3178841) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 113260301500446) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191291231262545068174) (lf 1135006070466150452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 140754334122032) (lf 15906676909) (lf 15906676909))) (node (node (lf 122606218076311) (lf 117656670355463) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399583387) (lf 112162668904506) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610110881991) (lf 7896161338824648720460) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 1153011673955860492) (lf 2007157) (lf 2007157)))) (node (node (node (lf 598033) (lf 3514795) (lf 7010591495007622332442) (lf 598033)) (node (lf 12416524455) (lf 1135001672419213317) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289283) (lf 1144001175227154462) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579599) (lf 1022413881831981068) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1187857) (lf 3391797) (lf 1153040264211398712) (lf 1187857)) (node (lf 105015240155303) (lf 1026933973664432206) (lf 105015240155303) (lf 105015240155303)) (node (lf 927853687049044106) (lf 837765196256067630) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 57731273498665) (lf 1022420479841370138) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3825410071) (lf 3342687) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 1135023662652096566) (lf 14027432081) (lf 14027432081)) (node (lf 16040911055) (lf 140749837393976) (lf 16040911055) (lf 16040911055))) (node (node (lf 794655) (lf 12482723845) (lf 794655) (lf 794655)) (node (lf 4094074925) (lf 126457528238156) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 8412679181188222074958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 8191029986742780477454) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548899) (lf 13872496543863466033208) (lf 7969930266636251168782) (lf 548899)) (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 14362083414) (lf 8523341879) (lf 8523341879)) (node (lf 119311374647496) (lf 1026937269984690260) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 1138699) (lf 3178773) (lf 6936804525309719674918) (lf 1138699)) (node (lf 11745452195) (lf 927840488210939956) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768226848774) (lf 7822257251347178405932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 1022420479036063758) (lf 827491) (lf 827491))) (node (node (lf 1812127763) (lf 3408193) (lf 1153040265822011472) (lf 1812127763)) (node (lf 3288719377) (lf 8926462042) (lf 3288719377) (lf 3288719377)) (node (lf 1062963875027697804) (lf 1144009971320422446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909355) (lf 1044959919126413348) (lf 909355) (lf 909355))) (node (node (lf 10404369013426501148690) (lf 3359091) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 11677925422) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 7896161328929044070458) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153052362329948336) (lf 1022425979815510078) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609606975676) (lf 1153022669609173012) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 837756401035460638) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200551768223) (lf 17046683744) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510256205) (lf 8486529212276024311894) (lf 6510256205) (lf 6510256205))) (node (node (lf 1155085) (lf 3178785) (lf 8191210149419573297200) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 112159112134710) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286983) (lf 9298113870836938735660) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 1022420479438716948) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83418980840614172431630340) (lf 3440975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405347) (lf 1144039658738401380) (lf 3691405347) (lf 3691405347)) (node (lf 122609573945543) (lf 954862083089530932) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501029) (lf 1022420481317765168) (lf 8389501029) (lf 8389501029))) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 12482723894) (lf 1531963) (lf 1531963)) (node (lf 52232775721043) (lf 1144016568389943354) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007219) (lf 1022435876628267088) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1237127) (lf 9445881521099734106302) (lf 7674674279463350894614) (lf 1237127)) (node (lf 2751782949) (lf 94566925910060) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 7896161313535881281566) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 1135032458745413732) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 81604190059559036492267526) (lf 3375405) (lf 7674701319752812838968) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 1135009369605242938) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 1144008871808794668) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 1022424877619511318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 84023517546408279848181766) (lf 3293529) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568007182266614972436) (lf 10603986974) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8781650092016033906830) (lf 1144013269855305780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1022421581366280248) (lf 1957999) (lf 1957999))) (node (node (lf 105014031999119) (lf 11543085061) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 12482986042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441649815) (lf 8412679180088710447180) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7010591487311040937996) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1106053) (lf 3211529) (lf 7674701303260138422298) (lf 1106053)) (node (lf 15637749925) (lf 810743599364210734) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 6641611587432091074604) (lf 125907840344261) (lf 125907840344261)) (node (lf 139652943757518) (lf 1022421578413490188) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 5435957263) (lf 3359031) (lf 1153025970828460092) (lf 5435957263)) (node (lf 131403519221903) (lf 1026937272199315540) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996941) (lf 927837187193028654) (lf 5167996941) (lf 5167996941)) (node (lf 66527500738601) (lf 1022431474957811738) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5972893717) (lf 3424613) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 125355869110316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 8053801014) (lf 6107603027) (lf 6107603027)) (node (lf 16040714415) (lf 1022424880169648188) (lf 16040714415) (lf 16040714415))) (node (node (lf 2617548835) (lf 13690830855) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 116562057658446) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287348821) (lf 1144027563506221134) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 8191048001141289992206) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 1153049057485979662) (lf 1335429)) (node (lf 125906229436579) (lf 1089656) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 138552827412566) (lf 34638576148527) (lf 34638576148527)) (node (lf 119311374549144) (lf 8486529211176512684116) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 2885902347) (lf 3293461) (lf 1153024869840420902) (lf 2885902347)) (node (lf 12550758539) (lf 98964972716084) (lf 12550758539) (lf 12550758539)) (node (lf 118211393151171) (lf 8412553061706957799468) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 1022435872199081998) (lf 1876195) (lf 1876195))) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 125351037239303) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784587) (lf 1135006070465806388) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958125) (lf 846767996055027750) (lf 1958125) (lf 1958125))) (node (node (lf 837756402512576650) (lf 3539315) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825655833) (lf 102266661453876) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 954865383637680186) (lf 117112149942421) (lf 117112149942421)) (node (lf 958547) (lf 1044959920871243838) (lf 958547) (lf 958547)))) (node (node (node (lf 303109) (lf 14093884496544902529118) (lf 6789095455934860443670) (lf 303109)) (node (lf 88859811084653856798556166) (lf 86870344810526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650795946142) (lf 15436021862) (lf 139650795946142) (lf 139650795946142)) (node (lf 1567305452923551820) (lf 138546787385434) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 81000834017446539126980612) (lf 3326241) (lf 7969930285327948841008) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8926265398) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 8412679162496524402732) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 1022431474555158548) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1144052852743716988) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967695) (lf 954862085102796852) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 1022425978875985968) (lf 8389500973) (lf 8389500973))) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 14362001462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106488855) (lf 1135009369001033786) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1022439175700070488) (lf 2023603) (lf 2023603)))) (node (node (node (lf 204807) (lf 17249067261) (lf 1153024868766679062) (lf 204807)) (node (lf 3288670245) (lf 963864887183458348) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 9298113863140357341214) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938719) (lf 9372081023002843512934) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 96217938911371) (lf 3408175) (lf 7969876246530466807864) (lf 96217938911371)) (node (lf 26941189316623) (lf 112159112298572) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107537483) (lf 1035923578652377134) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 1022439171270885398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 711652314142883974) (lf 3440987) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740181) (lf 138549069316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553310987325458780586000) (lf 102261024309302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 972878681226281016) (lf 8523735119) (lf 8523735119))) (node (node (lf 855771350710796430) (lf 11678048302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227823600260169882) (lf 12483231802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 118211661586583) (lf 1144026463994593356) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1153024868095590412) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1646727) (lf 3326217) (lf 7010555471708161441828) (lf 1646727)) (node (lf 8560118009301034123428) (lf 927837189676056622) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 783720901215895596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915261587614) (lf 1022435872064864268) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 401425) (lf 3522871) (lf 1153035866433257532) (lf 401425)) (node (lf 105015105872015) (lf 116556286296071) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167947789) (lf 9298122879135705120814) (lf 5167947789) (lf 5167947789)) (node (lf 15638257865) (lf 140752723329050) (lf 15638257865) (lf 15638257865))) (node (node (lf 12416393367) (lf 3457383) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 139649520484396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 138546787385398) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 1022431477239513148) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013838499) (lf 14228185172) (lf 12013838499) (lf 12013838499)) (node (lf 103916332548268) (lf 13825409102) (lf 103916332548268) (lf 103916332548268)) (node (lf 66526426882121) (lf 1144027563506270286) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 155655) (lf 17114783959) (lf 8191183109130111352846) (lf 155655)) (node (lf 1351717) (lf 786437) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 14227865684) (lf 1564735) (lf 1564735)) (node (lf 66526963769369) (lf 963886876543598676) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1253521) (lf 3326221) (lf 7674674287159932289060) (lf 1253521)) (node (lf 3959808043) (lf 1035923580867362862) (lf 3959808043) (lf 3959808043)) (node (lf 47834058006599) (lf 8412526040109193527340) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 1022399588314824718) (lf 6510338137) (lf 6510338137))) (node (node (lf 14026940559) (lf 3391803) (lf 7969930293024530235454) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 117656804655190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 1035923578652721198) (lf 130306155323589) (lf 130306155323589)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421))) (node (node (lf 972878684850667668) (lf 3309929) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 30239992635415) (lf 113261375242286) (lf 30239992635415) (lf 30239992635415)) (node (lf 963886882651390098) (lf 138546787582006) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17248886993) (lf 1044938474623098940) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 1597575) (lf 2056379) (lf 6936768486617095995412) (lf 1597575)) (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 983130) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825607806998102042) (lf 1026938369496268886) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 13624254603) (lf 3277079) (lf 6936804530807277813808) (lf 13624254603)) (node (lf 26941055082509) (lf 1026919677798285319) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 918828888023990316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328477483045) (lf 1022399588717477908) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 14161207443) (lf 3342661) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 139646903238752) (lf 11879686313) (lf 11879686313)) (node (lf 52232104501263) (lf 7822338320538517733428) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 837756402512576650) (lf 3449251) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94300641405253634983526424) (lf 12080332852) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098997070630109380) (lf 8412679170193105797178) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 811059) (lf 1044959921273897028) (lf 811059) (lf 811059)))) (node (node (node (lf 1613957) (lf 141304358953183) (lf 1153006177068728342) (lf 1613957)) (node (lf 127005338427555) (lf 86870345056286) (lf 127005338427555) (lf 127005338427555)) (node (lf 499769) (lf 139654889193596) (lf 499769) (lf 499769)) (node (lf 53332690034775) (lf 138546787582042) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 918813498284261508) (lf 3309861) (lf 1153049059767681072) (lf 918813498284261508)) (node (lf 130304007577741) (lf 139646903238710) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 94566053789740) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1022401787874983958) (lf 1892455) (lf 1892455))) (node (node (lf 954862087049461892) (lf 3424599) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482805) (lf 10603642910) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 98964100300852) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941677) (lf 140749300326448) (lf 1941677) (lf 1941677))) (node (node (lf 52228882882575) (lf 3473791) (lf 52228882882575) (lf 52228882882575)) (node (lf 105016045559963) (lf 983094) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 1144016568390189114) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 140753059471464) (lf 1859763) (lf 1859763)))) (node (node (node (lf 598021) (lf 3260675) (lf 8191291199919214952470) (lf 598021)) (node (lf 7046897705) (lf 1026915281966759980) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 1026907583170691102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364353055) (lf 1022401787203895308) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7600842263877932630150) (lf 3260721) (lf 7969930289725995352120) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 113258758094926) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 7896044228741662457902) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 1022413882771505178) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3162463) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 102266124582956) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858316945) (lf 963886874261880886) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958095) (lf 1044959920468590648) (lf 1958095) (lf 1958095))) (node (node (lf 253977) (lf 442373) (lf 253977) (lf 253977)) (node (lf 33539064504365) (lf 13690945612) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571270) (lf 954876377143345230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 5682272792713718054926) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548875) (lf 66527500640313) (lf 1153025967741452302) (lf 548875)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 138552693194836) (lf 8523341883) (lf 8523341883)) (node (lf 103972048137830297449857048) (lf 116556286345300) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1646745) (lf 3260687) (lf 7969840206738331500580) (lf 1646745)) (node (lf 11611234467) (lf 98964972421172) (lf 11611234467) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 1135001672419295276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 794705) (lf 1022413881966198798) (lf 794705) (lf 794705))) (node (node (lf 1204243) (lf 3522875) (lf 1153030369411907652) (lf 1204243)) (node (lf 1450033) (lf 1135024762768031830) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 9298194936729743179822) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909411) (lf 1022431475628900388) (lf 909411) (lf 909411))) (node (node (lf 50031738707979) (lf 3457387) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 918836586618650682) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153052362330144976) (lf 140750105829436) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 1335443) (lf 141304224653501) (lf 7231952420594004721684) (lf 1335443)) (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (node (lf 105015911243935) (lf 15435874400) (lf 105015911243935) (lf 105015911243935)) (node (lf 6107603021) (lf 1026938369496318038) (lf 6107603021) (lf 6107603021))) (node (node (lf 11476885643) (lf 3195163) (lf 1153022671488221232) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 1135006071070359604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022413882368851988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1220629) (lf 3260743) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 125352379449351) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 8486421107193269551156) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056363) (lf 140752723427366) (lf 2056363) (lf 2056363))) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (node (lf 101716906541208) (lf 12080578612) (lf 101716906541208) (lf 101716906541208)) (node (lf 1098995421161226388) (lf 1026922976333479994) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 1022439174492110918) (lf 2056437) (lf 2056437)))) (node (node (node (lf 319495) (lf 140204310388959) (lf 1153018271696814102) (lf 319495)) (node (lf 1035923583082487942) (lf 810742494416699397) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1597507) (lf 8412526032412612132894) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 1135032458745249888) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1171471) (lf 3260711) (lf 7969840217733447778360) (lf 1171471)) (node (lf 8707709976289488486564) (lf 102263507648570) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 9298185928430976794668) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1022418280549646358) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 84022336846697872777953286) (lf 3211609) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 116558836432926) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781587041621250719886) (lf 9371972909123995729972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 846777891659677752) (lf 16980484301) (lf 16980484301))) (node (node (lf 105014032031887) (lf 8926265351) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276715) (lf 113262180548666) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653084887) (lf 954875277229064268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 6789194529629104635916) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 598041) (lf 3547567) (lf 7969822186842263846938) (lf 598041)) (node (lf 15637749927) (lf 1135001673023848492) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 1026907583170740254) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609976598687) (lf 1022418279878557708) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1140973581) (lf 3424565) (lf 1153043562746331192) (lf 1140973581)) (node (lf 97318524477583) (lf 1135020364721520718) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9297996778346138517550) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 1022421579353014298) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5972893719) (lf 3514795) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 941365585509941392) (lf 1144030862041055286) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040911023) (lf 855787289937690684) (lf 16040911023) (lf 16040911023))) (node (node (lf 794649) (lf 12483338298) (lf 794649) (lf 794649)) (node (lf 8389107765) (lf 13691191372) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 9371909873022863589454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543862660726840) (lf 1153035863346249742) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 15436128358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 125358687682646) (lf 4228243487) (lf 4228243487)) (node (lf 977398781112287384) (lf 1035944469373648980) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1006739467) (lf 3195157) (lf 7674674288259443916838) (lf 1006739467)) (node (lf 12550791339) (lf 927840488345157684) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768159698950) (lf 7896044227642150830124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843875) (lf 1022424877082640398) (lf 843875) (lf 843875))) (node (node (lf 5570224147) (lf 3440961) (lf 1153043564356943952) (lf 5570224147)) (node (lf 3288703017) (lf 139646903238746) (lf 3288703017) (lf 3288703017)) (node (lf 1062962225558880396) (lf 954862082686631988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811051) (lf 140752723410980) (lf 811051) (lf 811051))) (node (node (lf 10404369013426501148682) (lf 3391859) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 3825655861) (lf 138550143057966) (lf 3825655861) (lf 3825655861)) (node (lf 5704818709) (lf 954865381624414266) (lf 5704818709) (lf 5704818709)) (node (lf 1153052362061512880) (lf 1022431477373730878) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 1089541) (lf 1153060609606910140) (lf 7674692292762348781588) (lf 1089541)) (node (lf 56628003266595) (lf 927828393717252126) (lf 56628003266595) (lf 56628003266595)) (node (lf 105015844126878) (lf 15301804132) (lf 105015844126878) (lf 105015844126878)) (node (lf 8389402709) (lf 9298185951520720978006) (lf 8389402709) (lf 8389402709))) (node (node (lf 42334217707533) (lf 3211553) (lf 1153025970023153712) (lf 42334217707533)) (node (lf 97318390292645) (lf 113258623778870) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 9371900847131911159852) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 1022421578950361108) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10182981059645284720644) (lf 3457359) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959840803) (lf 126452763656294) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 954862083492184116) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 855780692867924016) (lf 7315693645) (lf 7315693645))) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 13690830902) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106587159) (lf 1026922976333529146) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056439) (lf 1022439175163199568) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1368199) (lf 9445881521099733975230) (lf 7969822184643240591382) (lf 1368199)) (node (lf 3288670247) (lf 837764097616855084) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 954849988461625374) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 1144039658134372452) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81605370651179753903570950) (lf 3391789) (lf 7969849224932702535736) (lf 81605370651179753903570950)) (node (lf 8707709976289488437388) (lf 1144016568860000314) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 9371756733043346669614) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 1022425977131155478) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 87421443301523) (lf 3342681) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025196665124454420) (lf 125354929586206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412365) (lf 9372080995515052818484) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 1022424879901212728) (lf 8523735143) (lf 8523735143))) (node (node (lf 122606218043535) (lf 11543814188) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150620029082) (lf 12483035194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415255) (lf 963882478497087564) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 7674674273965792755724) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1187975) (lf 3227913) (lf 7969849208440028119066) (lf 1187975)) (node (lf 12416589993) (lf 95666437537838) (lf 12416589993) (lf 12416589993)) (node (lf 125908377215173) (lf 6862972516317008347180) (lf 125908377215173) (lf 125908377215173)) (node (lf 122609909481630) (lf 1022424876948422668) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 139277) (lf 3408183) (lf 1153029269363392572) (lf 139277)) (node (lf 105015105904807) (lf 1026937269984591879) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448837) (lf 9298086850338686091310) (lf 5436448837) (lf 5436448837)) (node (lf 13282128667113555558440) (lf 1022435873004388378) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 466969) (lf 3457381) (lf 466969) (lf 466969)) (node (lf 9002857885867424759956) (lf 126455380754476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 138546787336246) (lf 6107619411) (lf 6107619411)) (node (lf 17248936169) (lf 891816086956720188) (lf 17248936169) (lf 17248936169))) (node (node (lf 2886000675) (lf 13691314252) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 13825163342) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882133) (lf 1026933971449806926) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1153006176531857422) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1597573) (lf 1007707) (lf 6493992585651732906004) (lf 1597573)) (node (lf 99517413531813) (lf 983047) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 139652339056726) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311240331416) (lf 9298185950421209350228) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 5033385995) (lf 3326229) (lf 7674701309857208188966) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 98962489376773) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486173379) (lf 8486340038001930223660) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 1022439170734014478) (lf 1892579) (lf 1892579))) (node (node (lf 12013707411) (lf 3195205) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 125353386082400) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232238784583) (lf 1144013269854765108) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 1022420480646676518) (lf 1941731) (lf 1941731))) (node (node (lf 86871821664394) (lf 3252619) (lf 86871821664394) (lf 86871821664394)) (node (lf 8120639543) (lf 112162266251316) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 9298113878533520130106) (lf 134704738771141) (lf 134704738771141)) (node (lf 958515) (lf 1022425980218163268) (lf 958515) (lf 958515)))) (node (node (node (lf 565253) (lf 14093884496544902529086) (lf 7010456384819777716246) (lf 565253)) (node (lf 88859811120682653817520134) (lf 86870479028254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516157) (lf 138553901154406) (lf 516157) (lf 516157)) (node (lf 1567320846489043020) (lf 139646433230938) (lf 1567320846489043020) (lf 1567320846489043020))) (node (node (lf 9887797121270329483268) (lf 3178789) (lf 1153035865627951152) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 9060483126) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 963864886311043116) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 1022435872601735188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 1144052852877934716) (lf 12148170899) (lf 12148170899)) (node (lf 122609439695047) (lf 963869282344288308) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 1022431476434206768) (lf 7315497005) (lf 7315497005))) (node (node (lf 17044242358287) (lf 3359103) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 737334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641372183) (lf 1144016568389992506) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 1044959922616074328) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335879) (lf 17249059068) (lf 7674701301061115166742) (lf 335879)) (node (lf 3825541157) (lf 94566926204972) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 963857187716382750) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451407) (lf 138001326563388) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 113810124955787) (lf 3440943) (lf 1153029269094957112) (lf 113810124955787)) (node (lf 34637904994319) (lf 1026932874152804428) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 95665565122606) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394310) (lf 1044959918186889238) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7895918115861830975622) (lf 3490139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996995749) (lf 139648580960286) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396644407632502292496) (lf 102262634922038) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523735087) (lf 1022435875017654328) (lf 8523735087) (lf 8523735087))) (node (node (lf 999886538786652302) (lf 12080021509) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 1026932871938179148) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 7969849200743446724620) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1187973) (lf 3178765) (lf 1153018272636338212) (lf 1187973)) (node (lf 1400875) (lf 954858787440328750) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9297942734051098345516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338137) (lf 1022439170599796748) (lf 6510338137) (lf 6510338137))) (node (node (lf 663569) (lf 3178809) (lf 8191327249606954909756) (lf 663569)) (node (lf 131403384938639) (lf 1135023663256404052) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 95663954804782) (lf 7315496973) (lf 7315496973)) (node (lf 15638257833) (lf 1022408385884373028) (lf 15638257833) (lf 15638257833))) (node (node (lf 14563877015) (lf 3506535) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796951) (lf 98967723868206) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916739) (lf 139646433230902) (lf 14295916739) (lf 14295916739)) (node (lf 17248919785) (lf 972880880249536572) (lf 17248919785) (lf 17248919785))) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 138552290541646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66526963769429) (lf 1144027563506466894) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 1153018271159943182) (lf 7986798679) (lf 7986798679)))))))
set_option maxRecDepth 524288 in
private def p40110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25d44d388d8a4d70c449355283865e0e5c1c652818e521e5293fc8e11215453e8a787aaa4fb09547964df59bea01ca93dc2eb05e60f7293cc0731bea02fa93bc76510a949d602080450f221ca416852738ec61b82938d08b0d52437a937c67123fd49b68a38912a4d70a041715269932625da444c04b135a222406b52678eae1b2a932c825104e0bcc21c4877933e21dc0395263928607cc48888bca47b158491e8072a48b01cc922820ea4c325d44d389b6a49f05f40494e3385da092a70cc94d114326b44504997936a265c3d54e1183e6493c4524dfd929e225e4d788969beb492443a4def8c5a18cc3188dd09bd704440a84de99bd2191c324864b1bdd37a66f48dfd0cb238ca6f4c65b0cbe37aa332cdf10cca38926f0ce2d0c9e37d26edc6510caa37a26e9cddb1ba637843178e189ba718a43158dd29bb738f46ed86351c2122060bf815c832f065c440525f86620ccc68e525d871e271447cc9a711f1496e3ef8999934e26643d548ed936a23b292cc88d12a3267c4a85257916a49564d68888a4a707cc928c951249f267c45c524d8ff21d5c2f685eb0c8a1214422897b0d95492e3ff85c123521b2a924c9af1101491e02688a302a137b632d865f1bd92c7e58d8b1f012549164608874a487183c43cc07310f2254a91ed23d10ed490625f81790d22183c2b1923f92a248f64cf893ea477014c18648c3933e230a59acb33166a024a91cc10701254496892844c8347061404941a1834600a40d0523785060fac1df5235864248ce3b48308a4630efc48786268b63097410745a98b521ecc2d8522f88ba11542d3522d86860d048e451d1904a1dcc8e8490f921e246c4b0522b904a20143b58854a453208421091e6a44f0a0c144820ea347208c8d1498f931e21524a3c9a7128d48964b78938a447043404952219236243a90fc8fb12fb264c4be51a7904210848d3521d86220b924dfc9bf120a20fe40e883f0f4a0eea90dd147136148664108409234d485e41388330f6a0f528d5c697235548563fc87571079484e08280e4a4231234365520f8aca153a906c4d1012522b64d688aca41721e4039520989ae024a481c96b1205481e2bb85c2a40b209c2188858a4071b64382487190e22352900c7450f1d263e3de83d48e37263c38d51ff8eca214a8fec769060947ee40388529367206c3fd884090d721ac4d951f9852e1cca8fbc4e323eb03842a851f388f2143a8f8c7b50f9216aa8f7c827052e10c43b983d50f7a216a4acc9c112b1210e40e8842a3db1d744214839904e20e28f5c76510b147a64d989b51229479e3fe8840a3cb048c0b246198fca16aa30ac615011e18628f1c57f0b0200d28f0c8270866216a2f7c243061917a62f787bb0bd1477e3af881d0ffa10a441f51dd89d613a401a51dba35e476640e87f90eae20fa367c6970d9d475e34f876d0946202437351d589c646e28e9c85d10a947462188854a39f09bc13486bea39b1a7c351824a931721c44c5871a92bf1c6c4d889c1131521b6436895ea39726d44ad51c989ce139401a51c78062067a8e2c7cb238702c422f812b006947061fc8751059d25ee4bd89c4a37f1a843518034a37b1fec332883ca37706640cd8034a3731d4c8c051b7903a20fa8dac69d0fc61d2435f51b381c20a5c2178308a3630a5c18451afa34226fa4bdc9a712f546b614382e2875b0eb438d51ab891a1b3a8d4c97d132625228d3c333077546961438333078120f640e883ca3471f9441851a1938226c2470c99311c1467e02b82490ede457243cc99110f1467622a84a685e3015c36982f104950df6022826903f208a21b9c3730f6a0df28cdc05704d60bb412440c580820b140625199912e065e4d788b6832b065c00581948243048408f87caa32f0cec1ea45c78b8e173c3e551958086060404951938db2132c8b951918d3e1b6c399518f83f2089a8c6c05908b6138c252518b8d3a1a8423e518984d609a4167453f8a7e116c252518783fe0a7a8c1d183230a12ac254853508aa143a8c2c4c5098e143a8c1c53f2239460641382910e6545fe0c284d722f145f63b6917b89c61cca8b9c05722e545e602b826d012545de08e8140a2eb04740c08140a2e7093401984a88bb3177c2ec87caa2e301642658092a2df01048b3516d904e10ea8b5c69f104a20143e551698592457a8b3c11d06d205028b2d15f018e458e3a982cea2c30f1c0ce515f80820312460c9af1181456602b9158a2bb09a402b81f90499456e1769156a2b3093400e8092a2af015c135824e925326b4494515590461d243f18832a2a713540495151936221c4482899507761c5c3d547098e121c343d583bb229f26644d38908a29b046c0a3514b8ae617d42e051498eea15528a3c9c11209451624e8034a2872074212875f050e210c89c83bea2671a543ef87392265450619d837a8d7b1a7435e483987ae0f643da872310712466452899f111921be4378918a27f088c89ec69d08f21b1289dc7db0e7a0fcc41551399386241e4da8906a26f0cc41dd5135904620e2899c20d0d5d44c640e875f050220fc4c6c71b13860eb64da898c87570eb404683aaa25f1f3c39d882aa25b17ec3fa912b8faa44a61d28814a24f0c443af8419089a20fc892c913224727044df51218fca20e288fc86d1391447622d84aca237193c26d848d0a51) (ReplayFast.packedGroup 6 0x3a295cc77123f549ee3a78830a4f3173430e526f8e9e1452933c7e30e9220c2926c1b51fdd492e138822ca483048c0ae52378bf62042918c77110a5489e08280e8a1c30a0438d454d8e4e153284cd0990d924382908c4550951479e2fb8810a21b10f488651d3903a49328d2c1d3033d460e01c9278a2cf2084918516580a64b4289bc69d2571449e34b924a8e1701048b247098e161c2288fc81d224d446e07f92409c671ffc908498f904a263a6f5c059230527063ac911a936b1a5c88f49af904e49ea4d6c821226d269e0268dea934b1a5c933499f904a49ba4cec0571c65266e01e9226932b208491b45b1807a16c24c9c17d075117be14a85ee932320948e94989883a46924c2c81d23cd25e60c09166877f20841df46ab8d2a1aaa098c03b02611b2e34b86ca842b00f410a4211807a0842109c03d0425083e01e820e88cf00fc2334465807e1192234c03f08d102f601c80bc817300e405c40bb807202ea05fc039017d054e026815282a301340a84155809a05520a7c04d029d04d601d813481ab012c06a40d78096035a06cc04b01b108f6027823c847f013c11f423b809e08ea09bc03b026d11ae01f846a842f00f410b4241809e0902099c03b02651246028849089270144249448f80a2123a24bc051092d125602884949083207442046cd8d2e1b3246bc9b511ad25ce4da897290f7270443d496f938225e24a2c9c1128923d64e088f490cf264443349239322248a467c991119d23164c888c4910b2644442494193222612473c99111cd223e4c8888e925f26444a0492d932224ba432c99f10c924864cf8920919b267c46648a5933e229244cc99f1131246e4cf892c91fb246c47e48f3923623ca4a5c96f12951c6e4c9871a92db269c4d248ef934e23ba488c91112d925964888964924f24444934987922226224abc91112ad250e488894292672444499496b92d6261a474c96b11d123464b588d0918f25ac4634863935e218a48fc9af123d22be4d788ae90c326b44304967935a259a464c9ad11911eae4ce87aa90fb266c3d5487b932a1eaa039c87d00e521d643d807290e721d4039486990e601ca00bc869002d219e433801690cb219400b486390c6005a969c663084e062c1de87a9103a0efc38c87a50e2a211495fc9c312b726d44ad8626a3db20748f643bb90420eea1e0c82107810ef641083bca25f206c8974845903a2112313c81f0c4d1ab634a86ac8d5f1a54357452f80b214ba953c747254d220602a8880a4ef209493b521380a6484a939c69f24e54abe2b292aea5531d149545235851a48d28f5c82523d547fe41291fea40b1dcc90251fb904a47ea178c26b05e1467e134919e818b04240625121904644828e7c69d239d467602c919ca3830a448e051b38eea46ca8f2c05523c946f63ae91bca32f209c8cb453f80b214fa8c7c269231d45d60219174a32709bc8c95177808645da8b7c18122dd4aee05191688493015c124424b80ae092a126c0570499094602b82508953016425444ad80b212b2253c059094d129602c84a489570164255511d80b2447242bc82510ad2156412885490b3209442c4853904a214a42dc82510b5093e02b824e844f011411343dd904e0f7241ac8231069032e02080ca818f010406342058d460812230c6a108c1051e02181468287010c0a1414180860502073c05301cd03ae02980ea8dcf1a7c373514d808645320afc05502bd058602a816082cb01540b2416380aa058a074c05301d1038e02980e281cb014c07240c980820322066c04101990516021814482bb01540ae41498086052235fc69d0d7d1b0e34e86c28dcb1a7c37246e38d3e1b8a370c69f0dc11b7e34f86de844b0114112422d808a08b2114c045045108ae022822a88fb011c23e447b808e11ea240c047090111fe023847e8907011c24143d5904e0f521ebc82707ad0f6641383d887b7209c1ed513b903644ea360c69d0d811b1634e86c4906f208c41b4833904620ca418c8231061473602992bea317206c95d49758e8e25d27e6c05723990aa6023918a854b0aa41528fcc90c3218400b52d181c602ac967c0ad0e654b3625486a108ba1f2a965c7cb025a4b0a964c72d053a0a6c3e592c78b06161401a52c5a1fa1a4488052c38e5a1cac05991bea583434c22590b2a23f1d5c3664939903a1d742958845223e24e295fc1070a664afa297c52f08b6129a95fc0ad01c94af60298057060d4aee40f88211b650abe39c820d055d4ae6351872d04520b42953c329254d4ade80782dd214137ee9598dfaa56b15f42d652b38caa192c6f94dfb9bf6197c71e52b1830a0ea2957c76709c61542956c0210046067a955cb5d03da30ca954c7670aca1e52953c7670ad21e52951c6970eb6200495152a5850e26fe21289bea54708e436649bf8ebe241640d89be90e321c448252a18fae1cd4415c81b10554a7e14882d0a53b0d44157929b91e2236e4c988daa533424481c834d21a54a5e47c89b6a52b0a1c90c5137850e44da8d0c7630f2126fe41591a1137d24de4c98936a52710642078a78a523196c41e528f937a21bc22651db9036476c415528d8d062d52945c5c90f95236610688d8a5130cc41a85287a43e4a0a4bbc977132623c2942c28307c648624bac041008a0c8414682d091b31f7c34a873906220a041f686ad055e)) (q (ReplayFast.packedGroup 6 0x26c44b69147102635c63d283ba99771f3c65d87f51026268c483886b07764a841998d7899771f3c65d8d711c5e4ca43fb83330d2a4da2174c7670aca138c8b685510a9612643a2878904ee04149eb92650e660a3c174919b10921b849ef52658ece1594271916d24ca15428b6c5650ece1d148b6879304ee213424c84e30762021c174882310bd45b627187450aca1d9c13d916d0a9e132c9ec856509c61d9c8b6854f0996016413d884d09321d149ea849f0df6217c41193db0e6614542879135014a11fc1e293f927a5500608a814ea7f306041b383b2a7a716ac8f182950871157e04d80d68ab7156c036855ea7a30bf421e516d83b6213424c874509c61d9c8b6449989c61d142b2869f0d3a50043dc87bf0d3e1a8c3d885650e8a138c9ea87670f2612649e98053020a0bcc0ed80df03aa152c9f793f927a1502e3af828712094f4e3b385650e8a1e4c24c869f04ee1ee427193d30a9d126627184990a29501e25f8fb88933501c24c827709c6154442686a30d3a4f8c42f87c70f620eac21d83b107ee50260c0837a89331ee43df869f09c6151408282f30932038c90880a10a25501e271854f0a960bcc426843ca80b3eb479486c91f7d500613d870509a2143a8b6d16d2801500e2c98132a803076c426873305f610f29ffc8c710e94ff6047809107614f669ec8704a7d702249f553fb8112021c1d953f98e8a15943b3884907564fe49ef8792a7f3484402c827b09961c143f592cd06b61b129fbc7f30f9e204c4d489a312fa21ac365870710554fd60be83b0a7e74fcc66983e519414fce1f883e31b89244648888aaa7df4b1c2f553ed8ff247644bd89a48f6f138c9ec85510d3a01649ea83ab07621fac043817d03024fb424e87b70f7a1f242f547b7a7de1edc3dd873301560bec8b28439039e0a6c9f8c12d00694fbe2f587c10e660bec9648438a7db0eac3f592110952144c362802d0446457a9ecc69d09c6213442f88230fc61ccc9ec866f0bb20f3c21d53eb810e0ec29efc27709c6209442688490aa20bcc9eb84992422144c15c80a10e66038c9e9d3d327bb023c1d85211898a484224cc27700b2138c9ea849d0932024c0be85eb0f661f243e2857d27ba4f7c23f8512a7d31fe48ec92f727cf25b44e242e98e660ba421c918106554f960fa820ea7c70b0411353e187c20fb45b353df8bb21ccc2a882b927ad4f7602c869d0d7e176439987cb03f6154405592c6a7b71f943f1847f0a1d4f66908850ea7af0bcc082832a997b1cd439e8cbca7ab011c0208512a7a309dc02c84e3087210f441393d127a61ccc8dc83cf078a0f4c19592cd00fe4dea9e9c6a10f8a12a4337855103aa17aa9e8c27700b20214045808f098a0cac1d4851323020a441fa833b01860b048df837b023a0f6a9e7c33b279b0f6c99d83d6a7930a449e493a6a797060c0a453c98f6a0f6a9e3c30f060d4f1609893c3912e228a9e0c76d0e654efe054819ea77b040c06653bb91ae24529d5c41327554ee6130920aa76f10c414b91d10f7a0f729dac3d707b21ef43948854a767221444d43bd86620f841de53b1852e0f729d7c45d0b0d4eb63f88840a757053440193a2a7534b241ea53a78ea20fe441953a58246057a9d1c39727430cbc1c7539f8fda1f2a9cec08702854e6e3b6880909461b7a9ccc20d0fbe1ab2215c42b13094e5e1978998a72b0fa44d653938ebe210a9c8c7e710654e3e3f98998a71b0a34169538b851a0c229c4c28d0e654e1e1068350a70b1dcc218885aa707088c1bd538186764b248cb537f873e20529bed1dd0e654b9e3f592e6a6f74b241ed532f8eda4cba9bcc17b02b94dde11186bea6eb08e4171537390121b8290fd21f07194dc619d83d6a1c31d84870536f853a0f6289fc7e9227d4db64b6881485cb034c3b082e4a0c306ac0d79060a6d705948f2812507ad4da643d89b0a6cf21dc44653658122023430f5363870a20529b0c33307794d7e0bf8162a6bb23cc3d5535b89c619da9acc26d049d47164258849238a46029abc7e9098a11f29aac31108994d4e2be85aaa6a30cec1bb534f878e06829a6c89710e54d2e111874d0d894d26043861ea68f0fdc89a534587c60a0c1df53438eea1cca9a0c96d12114cfe14883d4a67b0cec3e5533b852e10f299cc0ab01d54cde1489196a66b0a6c14e91e2a66702948af53278fe24c9a998c219059d4cbe251854aa65b116423d532b900a1dac42953298e7a0fc4415532788362102992c70710794c8e93486aaa63b1ba424286dea25317fc89446e58dbe1b9438e876f239e4c7412453218be6204298fd1af10554c760fc86bea637115425253199056486c1de487d929621f298bc76b100a132426b86dea62b15f42d3531384de0922988c18107514c3e1ae8140a61b11944938072a6171f44355530992de268223ac74b08ea1af2983c29706194c161ca8374a5bb1d2496e53038152038a980c86b13454bfe13983b0a5fb048c97dc17d02b94be60c2861ca5ef1f443758812a5eb25b44ae52f390ea234411d52f186120c2c14a824ca5df06040a052ed852e0f52975c0a901d54b563a592d4a5d304840a052e784460dd2972c91f08c94b8e23c85a6a5c3218c44552df914221a296ec7e30d7947ce3a591f2a5b702a407252d98ee6216296bc74b0fd24b5623c86bc9383155c4e052d1820e) (q (ReplayFast.packedGroup 6 0x5326a4a87f30dd6523c5bf89a310d64ca45cb87e713521d0c4838b8129924a143ab8b8317320fdca65c85d1065523e39c83a5041a523aa64c739292a49a4356820d16fe2e044008b95298a268c4d0890710d6448c942932917062e5c1fb87e70e8620cc42e8b99298f10548db54c590020e7c97b54c384e20caaa60d49507ea4ca45b054bfa92a2052894cb8f292a21745cc87f1293652f44e2896d224250ec5c4912916fd52f6a4b8840a613204498486caa93f0cfc090837a91e31d0c41b46af97222d841068739292a527c1a888f111e649a44d586af0b222052a5dd1b70e2a0eeaa5cc8ef12da26641a9858d102952de71d8b80a5130e9494454b590121b7aa59c207041a1afc5c854b18e8620c28fdc76523f552be9f391b6a6bb38ec197935ca95b09d411654ab89a2120aa54c32f10f5527e1978b80a92b2e3ca4f94950e922e443e88b94a94f12348935495a92a2e643e694a590ba20c2a51c39f08124a14936d26d08995256a4a862b1719528614183baa93f527c5cb5495970a5284a4a8b88a9431f4c5ca54958f9a527c5cb874f172a1f44a4a913d1721527e3e78b94a93b1ba496b54958f9a1f3c3e887d5172e2e445bf874904462d84a4a93471705526e20a8b80a92b0a0c2078b8d0fa62e243cf879b0c9621044e18907292a0eeaa4cc5fb102a0e7c5c054978c962e32a4ac3df07ca2e5c890875107c62d8289fc753227d4c164e389c524d225b43568813040e4c12a49c7bd06e9524623c874b0d8a0dbc2d74d0b9a162712a47c6ad12e6204aa46c57d0c3925ce4b989a2a6474c8c4d4548b8ffa2e02a44d12310790fa63ed83e910554e0623c85aea6ef1d349bb4981904e4e0247ec98111fa0e4aa43c1bf27b55216170823aa9070584092c127024a1f2aa40c0a10206457c063926501c651fe2718775288d51f6247947b9266224aa3cc295048e1dbc18245198b2a044409a45118a321c84288526381fe498c2ae547786820a6c1ed547589621144099944508c9482613d9208a8e71b2411e547181fe22e449f81f30aba06a428d9264a8df03dc01c8171026e226c442920b000a02eaa36c17d04da0eba469c6c9047a125449988d2a2f711fc23d874b22f551ae45088c9029e08ec0d482d901c551a601c80fb10d11ac6358850708f9519e07b8039009a0444a32c87328c7225c09954618e461cc428a545f805e00ac0d25209804a00740c29208a8bb0da40a2545b89ae1c1436287410e0951663f586c4a8af24cc45545538b2a1144232454d8a9a154a474c76b10b521d643a88e90635358e20c840b0822358a88cc691223151563469118a85f50bc45f545388ca249c44354518122023430e544f829e004411d544d899612aaa25c7ad0f7616aaa24c773086a2162659c71d0e4e1452657ccb30bfe17ec6574cb3996617d465f54478ea64e22a22c927113d510e0c283b09113026c444544182462202a1fc4b710ed50f63908731059d50ee3a894398fce44d2a1bc5030a161ccaa1ac25f007a01340b6920aa86705d408885bd02a5167e2cc859f0f9550c629c80e6a85f232411e542d8d7211fa094c1290f9550ae0888132a85307f4114542784ea00bc0908371284b1adc11454238ba6186aa10c2690491507e2d08142a83b04c400580b8a83717540b054198b66185aa0bc11d028550560898132a82714d42f084a4a823164c603540f8146031aa06c6fb094d4fbe463889ca7bf0e140fa823ea7b7025c06b80bb2492222a9ecc131278605429e9c0870c394f0608a819302a2229445853bb832622b443f52658142040c072483fa246451c41f5261922a244c4839123107d48f641087a10e36242c4e3883e8f431e843d3920da36e462e89c83baa28b4b1c9f785e702b645128b6c271045139568ee93c09c9b09cc1134e3b865e0e5c1a84e378c662fa26bcc1b302d6157c08a888d114a054267dc0472419323625f869101fe48f23dbc6b909050ba63b3856509c645b42a882e9104e209424cc43901c210ea174c5650ece1d14174879304f64fd4271916d0a96132c02c855109324f5439980ab05f6323438287b71af214542878103242233ec9f74d7b9af6385c3168e0c9af718dc3188e3a9af3212421c4d0b92da204a3dbc05909c64f541e783ab0f6e1fac42492c9259932363b3856509c645b42a8874509321ccc2a582e90f26132c13d86e900b2128c24f86fb0a2a32342874cfb851e457a667c7dd0fbe1f4469e4cbd8fea17ec32385c099771fb48f185ac991b02ac17d810301c6465405a874527aa118c23f8c8d10be448415e915e991f453c4d64c8d85f602ac13f8407072a21741d584330fda16ac2b887c923c607ec147837b07be32346478cd31caa344c39c9260991f32ec64787d11c6e342c7278e43199e0c442fd86472181323e40989ab191e21bc6859355199d32ee3fb87f51ae5323e4d489a324d2241c3558739194648646474c9d90f62682646d18b197632f43e788191346241c43592a12652323490c8c9c997732ec65ecd79197a49946bd8e4d10060ccc90c86950fae453a65eccfb197e32f4930c31124c1499693293698c5a331a932c73d24c20c443168d02a4c30ac46ddd3bb089935e66dd862d1b6132ee3e78cbb1af21fd42fd88131b6e26a439a93229af332f46d3882b24c21aaa65dc7cf197617ec65e882b136e) (ReplayFast.packedGroup 6 0x16cc004800700ba01841a387e7026a2c0444d889f1246255c23286390c110dc624d805120262bdc2ea90191616013c7fe914d06e20db43f58ff920122c748088b2f203a09bc9014b2f901e1aa45974b1d88aa11fa24dc05120262bdc2ea90190bc2406c2d98b0b009e3ff424d84cb098e13148ae901d202e40447fc86850d5253442ca8fe5229a1fac58e54d180120174030860908d22bf6491895295ef013c7fe80512026464c80e94d120322bdc0478091098a0584808811b1fca165457e880f0762402257bd4d120320144809804f1ffa464c80e8af702c205ec0be8fe52012203c2c98afc95ef2c2c018811b1fca1aec3f5847f2022165457e8af7101e1aa4804836b1ff11aee585804f1ffa51b4804880f15fa2ab42ca834d20223fe435d847ea9a30144809817f299f132430d4aa7869a1aa45534b0b809e3ff402890131d4a3a8c585817f0baa1324a62c1610062049436e84a893a3013c7fe805120263a9475189d1049a00bc10093afa98205824e8d019009e3ff4028901300aa3a9475186d90dba4074092880f02c2274424d80929617013c7fe805120263a9475193f529822c2c36e8125275e1f2aa60c5dd0bca1f2a9fac04f1ffa530410094c527ea4022a62c44b08863ffc8cd900ea98309ac1368fff08964022a5fc8b7112e04c2585d019009e3ff40289013242240448ae91931ff21b0c80e86a915ee2c2c2fb8b2ea2e7023c0469172a97b09b412654b7823605ec0b046db809e3ff402890131d4a3a8c3488687202e406c26385352826178429f84ab006200cc36c86db02c2023404382490ade1d143c882e70d5d52ce0bd817d1fca0d34804549783f2089293dc7e524f5523e084915e997b15dc65e548986820a6c1ea536d8dce4c4c36f53478d8a09d435e5305830645da3bec109021a144a357c7850efa1cca1accb9506b22e645c794970d5e2e2c3fd94950bf62e1c5c052e3831244a62bb8626970f10544c2839f26da27121acc359171e539c21991eb10ba538a5bfc4e30aca4cba5b0d48913411abea7483590d5e2e64388c85d23f51abe3578b948dfb09cc11646af8fe253f45bf86fd07be0fe41d287110fc61f943578b888e2353f45bf86fd074a0fe45b083df0fe22e3ca4b8743292a1c445c99215138a23bc4b688130dd252cca5b4711907652f237ed4fd16fe1fc45c794970e860d64a4a8711242a20f45c9875d170e4e6c37486fb0dfa2e4497188332252523c5b052e3894620243d987e529b217c44c0c17f0c3d1c46a7e8b7f0fe22e3c4e2896d0e221f945c485ff074a52fa388d4fd16fe2e3ca4b874306b220cc8948b61074a0fb41d590d086b34d1c1ac94c50e22533c5cb471186b253144c094c1260a2e4438887bb29a62e245c6863325c62e12388d4c1260a2e4434e871117160d6419d8827273e5342a60c711171653cc5cc94ff17294c1639a94f317322e543888b8b06b253143f8833b292a209c4e1886b298253e49828b930dd21a7c40487632a0153163f387ed29a22e5a4c0c7111716173ca798b99172a1fc41ac833b268e1914a4a89db13ba209c2e3869f0e3e1a745c98b910eae53144c08833080e2e5ca7c8844a98b1a745c8869f17260d641fa94c4a9830d641fb94c1172d522e017822886b32dfc5ca8b8f29c62e3ca798b990fe21c445c583a529fe27144b694bf0bfe2e241ac948aa9ff1fc43229502a68f53cc5cc8711171619149a38b8929fe2dfc5ca87f1171e17fc1d294bf1342448ca81d3ad107a106c3ae8b430cde2e1aa7fd4fd29fd54062ec86dea9ff2e5c9a394d0a9fb1d0ca7dc3f7287153d60e9867aa68f53d43f694fb172e1d0c9a354fba9e62e6432288270e222e2ca7a833b29ee2e4c90a89c310d65254a60932916c20a448cb83db03a610f2a7cc7350dd64c12a7bc69f10124e7aa7acb7f29e62e5442f94e706b31c445c5866f171a0d645c3548b83da2d0a1accb8f0e860e94a798b990fe21c445c5857d0c8a52543ae948b138a23bc4b68813297e1ba42f9862b170a44841ef8358a5ab223c45943598fca1d0ca4a912125aa0fe42d58b9116c204bc1068358a98b53145b054f38e222e2c33894e7a9ce2d0aa77c74329bb0fdc9c8539f8afa4e7a388d49529ce2d0c3888b99086619cc5c78b8d170e18b45cb885d29ba53bc5c08b95128a0e7c2fd89a1102953c62238814a9df15dc9158b951726123465e54998c4e21b44e491bc8f334c7c41e47118ff61c44322883d138a25b45c787fb292a52645ca4711a92a1c3c388879929d62e643fd875d170e2e345c785770c5a2e5c3a186290c562e245c2912109c615941ef83f707f2143c5bf8b6108f22e445c094ed841a4d72a75c85d29d32e3ca71d4e317191e665c68b8f0c5a2e5c3a1862910621f945c447978f321c743cb4e338d2e38caa73c1ed171d53963b8867323c1538e3168b96a9c3128c9cd94d90be21b9c440826f29bf00bc12454dd90062e02a6dc17d02c5536625188090bcd4a463fd9290a9af21ac415548ba91620f2a6ac4db0a51534e3188b8ca9a32e343188b88a97b2e045cc8415104e2e541cf94bca99f0fdc41a54bd972a2e643fe88090d3e2e3ca4a94bd138a23e44b694bf102617fc3748b8924e615f43f2822f0f960cb41c6517d8d3e45f2a66c4630d55532691089cb236d44f63f4913ca98b2e54a6494c51701)))) (q (q (ReplayFast.packedGroup 6 0x16bc0978043030605048bb861d004600a4087811b0b66024c129878d10ba542ca71901d09de145c2b282c90cf606a4a8d951d11ca229449095211d923b5c76a8edf0d5212c4235552182d60542a8ec0fd0f1a542c42e85650cf60c6c16c80e708720772a8dcf451e763c0476684bd0d5205ac0a8846b290f248c453501d8c8a134c30e85b329d21c94396869d0ade031c28d853b0cde0b4480b837d060e546c79d8ecd1cda407474780f709fa521aa8dc0fd2a3a546c2258eceaa3b112c748551b836635e45a48b5f22862d0aa85c5b30f721f1434f86a10be2129c29c851b0aca031c3418e7f1e863b7474f8ef901f235e2a84c69d0d3e2e446208bdb17262eb43af87f12a1534be1fd869d0d464984a8284d30d26187c0468229030a4f2c350847f0ea2542469791731eae3ac42cb8c08aa133b0c7d393f52a1134be350869d08fe1cac6978517058a54741d2951aaa3f01440268ed6aa3b112c79d551baa1254662258eaeaa13165c5d14d2f874a34bc5d3862f1745541693083fb0d3a1a8ca82808f0122135426683b30452543c0a4868d2a1154163469504aa1f1f143d885a6aa0b1a4c930950f2a320fec3e2869d0d461ec4a8d82292a3a1e34a79950527f216b2a8ec7c50e5a1ec43a882d10b4e1424154551ba4c2543ca8c83fb0e4a1f143d88751011a0c9c3c8885d0b56169c0a086830552046c7de85652a1a19d2a8cc75107f653a43e2872d0d3a1a7c3d8878729fe1c1413c94f324f6023416885ad2a2f031c0148140aa1f4984349869d0d3e1a8423f950f0bfe3e8ca8b94c58f0e531438255178bfe0fec34e86a32a2e08a47df8f110d521a743148c22aa2f0fec04681492a2b165c75f550f87f6543c34692610d26544c7df87872989544e34e869f181654463758c08aa1f1a8434e847f0d3e1a8c11487050d1a3e8c7888fbf0d523022a84d5091f7d54363dc87c50d3e1a842f685eb0a6a129aa84c7c50f6216ac34e8fa31e223d7c75f86a9069a165c69c55059f8e3f044078f6aa4c31d44a8092610e4a1a7434f878f0f2a0c9c26b8704a4c3540434983f907f60f7c392869d0d3e1d44a82950910ba1e4c190830f172231045d68bdb1726103c3af83a5050e49842264b918dd61fcc5d58c3b17b22e443ab840f2a1746dc89c89acaa131a3c7dc40db81b61542a83c69f0d460932a82c69d0d3e1e2426b870504f654143478f5aaa0b1a3ca81c44b1e7d34be34e869f1a5e1bac69655018d1e1a347da54ff8d3a1a8c13a8228a9f314ec93254f38d3a1a8423f927b055153a603f80890216043489b54e38d3e1a842e684a8a9a70b7443a54d1920e0eea943c80108224a8c11c928693cb27844f28092a99f276c4ee8092a98b0c9c13d8fe4a967133423e541b864e09ec3c8469387f20fec3d88751106221743494d759a8e0e5c6ba46938d261a7434f8c45175e2f7461b8c3d103a103c19887df0ff247644e289c31332241c1de8625184d2ab60218aaca7eb3c54761834d1ecd4ebe0c08148a6ef01cc493846a965f103c59752039ece112c7a251739e061aa47ab501d9d5e45dc7735017830a024c13b9016a0331c94396869d05a20df4182501784e60b42809c10b0add404646488689ff309cc1144665907637a43324fe59ed6112c7a44ea59f5e3ef42de8edc965f10546ae4b0b86421e4257bc27b07512ab608e80a3237d274642e91fe90f31f8c89a46dd8fd64dda36dc65b0c96369235dcda30ca236b202ec04d00ba3fba2cfc8790c110dc638e872306110186496895280bb3a8c752804f1ffa014480989d10dba0dc4092805d1536406202ec59f0d4a01740278ffd28da40247518ea500a2404c4e886dd06e2049436c901d0d8e018402f880f0df225044a986bb0db605822cfc05d009e3ff4a3690091d463a94028901313a21b741b881250db240741be8ff90b3e40644078aad29660d340a08fe4954f08041a2459f809e3ff47518ea500a2404c4e886dd06e2049454d437180a2404c0278ffd13a21b6480e86dd00ba0dc47528ea30f6a1fa4a36837d20123fe457b90190b3e168c8088aa71fc92c063a686bc93a3013c7fe805120263a9475189d1049a00bc1008b01298245cc0b04b0180a2404c0278ffd13a209340178a9b203245747fc805d06e21fa4a36900915ee4074265870495ef1fa4597880f20222ab42d2834d1fc92a6e0bf941a93a3013c7fe915d1ff201448098091011a274480c85d5095200c40b049d1809e3ff4136900904de4074046805d101e2ab41a68fe50d6b046c0a0405d9d463a94028901306e21fb402e93f5298101760278ffd00a2404c02e86b502fa05fc8b9900920321b64407901c80bb0dc41a38589000e017435a813f0db63f944a7889702691ad635a83710fda013c7fe805120263a9475194c48db70dc42c4805d00c205fc80c86db0c1d1aee1b8858900a2404c02e80610b66175430590188d6b1ad402890130992131404783710fda16b42be858102c11ad604783710fda01448098ea51d46046c35a900906ba4eba35ac37100a2404c2648091011e022c3f689d0893705fc2ea94ce86e32c2c028901315ee175480c849b06e23f9454d901108aa2c743f586b50d76407254dc3711fca01448098af70baa40642f0901b0b662c2c0278ffd0b2a2c0454d868729a21a941be8ff9069a51b48044b018b2a) (q (ReplayFast.packedGroup 6 0x562e04d958aac47026401c80ff02d606ac0268869241621cc45688bb2492064c0f9862b017553e60eb94f8ac43131c29c84a4ac0f581c0984dfd826637f4305561f9146225ca01561d926601cab0dc509018d586690588bb03e5585e34781f2ac2b06ac0f954198b125062b09c5890c3d0b5e0c28af6859b0b3439182d6ac2305fcb07c5d50c3932ee0148023003600bc65d560da8ae124a48cc919029d521e2ca84512866521c234560b83560542b04c927113e566a369c6d30ed2092ab03c3470755581635c8704ac071d0435e560195fa1822abdc4932af611a2affc6d9049952fea5f81f2abfb134423f55fb899612a2afcc4d70c3957de0c295f589ae186aaf9c455098a11eaaf8c5090add57be2678616abdb03ec27c80baabd7026405d55e982e206dcae955e7900e19b4abc55e58966123aaf1c62318c957860b581ab1c220542aafc27b0125240e48188a8aa4f05a4aaf9526abbf025caeec0ef01ad576e3a08790abb306148bc55d789921292aeac1d12901574e0889198aba3048c0b055cf8142040c06355cd88a2572e2df848eab93046c0ea815eab8f499421794c4ab8b046c54d55c382360582ae0c77110b156fe269861c8e17028c38555bd80a250faaddc01b0046024aadcc1fd068956de00c8021012556d6090814286d70dac1ad87caab6712cc28f855ca74b07349d2541da4925072a29c013001613f4a2980baab6313f405d55af810e022c30e857d0c3d56b622b847cab57134c29a85cd094956a600580baab4f0144228930cab4b0d6c11455a384f61c12ad0c14506ba0db43e5559f836e5482acec36725dd566e0b89414ab3304ac0d2559786ce45d2acac0a5014e1cca9d2c5d12749564e269817f0ba2185aac8c6b908f9563e29281bb01ad50b6268942cab1b0b8406a549784d2525aac5c52101ad56260448091019200b423d5587837e157aa32c03b28c9561601d8175097e5192ac1c4510d921242ac0c1cf2605507e08e941eaaff1f9441a53a582fe4e92abec10322bd14f62be85f08a6714cc29e8732aaf7247c49555798ee2216a4d6c3e1081626b2a1dc7cf105520fe2078283107d4ae633692b89bdf1ff420a8397224a46da6e9c3fb287515066e98def0a8218ec5f345419bde301217ac5410a8e1cca175c2eb05ea1ccaabbc1cd274955d62de8150aae7044c1a68130817b0a9c05e42b5810e023c3a2856e855b0ab438682b4a4a307cc92886088d6f1adc1be557182fe17440af556f807a05bc02684c3277155b60b58115035638440a7556b822655a60ba85932acf04cc6fe8608aacb1514252556384aa07d4109556184f609cc35f555fa78604caaaec0870116186aaadc56f2ab31d1428b555781560bac073519983e646640995555898a151498d5153821a454aaa9c03f0976482aaa8c09b01a9553eaa384431ee1553616782d50212031aaa5c5bd1dbd3cd6222843f1e6955262238eb0817f03dc05f5547888e10fc7aa5545815246fa6bcc0f11af154a6a948f031ea20d3c758554381e23a6aaa0d123108134c63648d30aa7f0d2c0b98130aa7b05a4a93c111029d548ea918fa709723ee293ed52724fa3c52a9dc34f27c954e644d8132aa6f040c05080e2aa6b011402082d4aa67111c7c4553181ee54be04c80b8aa5b54b47a884491e6154b6223844b1e6945b634e86a322d954ae0bd811b028554a6a948eb506923aaaa94c34b069a3c1a9eec69f0d3a09ec9ee870485531d4415487b1226950261d594090761549e130825b1dfd549601f803d1e15548e26084bd1f4149160fa9244a7cf4f9c8ec551d81ee03fc73d551b9a5e30c2a0ec89728392fae5f686eb17d5542e0c083b0aa1300ec01f8eb8aa0b008403b80c6a9e70da434954e984ee0ec2a71c04b1d19531605080e6a82350447a282571e595046132825b1e314b2e26494e2a03303dc04c9018a4c3023c9304ebf82d605c476d86b51d7d498604883b2a287054470c8608a26f45dc03c8aac8d6b05ec35a50198172065e0cb81f29ff30e941cb8bc697231334a7946938d3a1a8c7fc42a98d260aa45c88d2f8d3a1a7c5c9cc2f0dd630b25c8cb9317220aa434983fb0ea234bc80c8f67203b0e945d4501984ee4fe41d981851f7e3b0c3e287b10b565042697c72d0d3a1a8c1688ff924052e4e5c882a90d260fec16283ab1725342e8a388ea97271a7c9018b930dd630ba5c9c69d18592e463d887511062217434986e905520fe41fd869d0d3e30bc6168ba9186a2f5c3f987d1081e0e9468591d889133ba4771834d1d510aa634e869f24c2541426994c50f621d4441892612a0a134c1fd901d008e0aa428484890c3a02343c6913689130feca829261203a134c1548509008e1ec43a888310d261cb4244878d226e0b44139869d0d3e07b49018b590dd62d5a244c3fb2a0a498480e84d3055214242778d2f0b42011c3d8875110621a4c1fc83df0e5a1a7c35088230f1a21742b2913705a2129c13984890ba21a0c7b1844b1e85122689b872d05a209cc34e825300f61ee43e287c70d3e1ec42f8951f091204b496591bf01ba480ca848b911ac62e4a244c64503521a7434f82a10312074c0e8901922862e447618e811e8a3ec4750817101f24f6c2449182a28731045ed9143172540763d88751106234bc2c492612a0a134c1fd94e907f20f7c39587c50542) (ReplayFast.packedGroup 6 0x1642508034ae33042cb284d1f874a0e7c68f571780aa014c0f2445f88be161ab8ac30524260c32b89c341272a0f72b88c81f0aea265ab87c3a51a395c361d88378a68f1b149a38224ae171fc43fd8e06a3eb1dd48fa5709852e10bc1ee57078836198c420570589c61d14957957d0a295c0e05180caae030f8c5b656ff8162067ab7ec7470f295bee143833304725be61c682e311c223eaa49c7ad29254cc6147933082bf05f40af56f7852e465ab7ac11b02bd5bce3fe9123228e46dc38a9218ade31cd43eb86ac873b271447c839d02d60e3ab61c7f72d855bbe0228083008602041d88372addb50241ba56eb806a0164b63445d80661174b6356e984320812b73c7472dcb0a441675289a72a51da685c3e1041a0f9c6859288adc70fb41888281055d5b861f68b6cadbf0f9414392a12436486290fc239243e5b7637592a2adb70f9441589b1228e103c3fe92190e2a4c7ab6cc769051a0c843a3830506fa0b3ab5ec9b10e2a5af2b6bc28d0e8e1ccab6ac6630316210c42087150e261e8c8b354a1899612929cac02b005e067a90bc7510522485a98fd31f236d0fa61f4921b27290f9e19883e729415b061cc87f71025395634f8e54a28b19bc8a2537b904e4dea9d4c8272751474e34b91d2931b20744c653578afa4d5ab00c4bb2c0159760dc965caba705acae94dfd82ea37f2ad3c4b12b4d04ae0b6812aab430604ad04b878fe22e1a8ccc1712331234e25b88d2a81b131ca064c8d82f23232964c82725914b3602c92cca9931ff4a64568787c25b0257ec4b515f9592e0779686923306fc48c483f87c620faaf0c1152bc1521e25a9486ac471fc4b255615822a588aaf4c6832bd11b6e0b596148d771b6c35d546782d6519a9bcc11b26f152463f59490a8b709eca2d56d3899a15ba3d0c70f0f415b2619996c8ad8f1dacb6356ad82fe5ab2b44c1732d1155ce0b99572ab1703d4ac540bd81f202f2ac7c0f52b1d560e25e95828da709bc369557582de55d2a9dc2552a753afe0bc8ebea8371d1ca0d554f872a553ab68c17102654f6e07793da8aa712d42a9451982de1462a39c25b28e5508e26b94228857195c2154e378c5a38da97bc7f325ed5ade40296b6ad6705fcb5945a584ea1692b51c53b2d455a6e265969aad2709d4b4946b189aa1ac229bc4cb0a6d59661fb9658a84b09d4a12564989ce592265dc13d1975571e08195c6ab4b09ccad255c982f65722a0fc183283d56462689590abff09bcaff53e584aa4f92a2ec18128b938ce3ac8e32a827131ca0953c987f24f229f1c27127c526d63fc89b4934f05a44d356cf8ff226924cfc807133d2676135899c93231d944c84989904226224bcc04312f12e0e1ac8b82aafb0284abe5557820a555a02ec04b00b92c762628b1ca98b040ca6248e9900a23a29a5c7eb26955b363a79120a637131498d452f898e14ba8cfc1f9233d4676262919ca31f01148c756cb8eea038418654c9884253248d356c9850610841dd56c7900a4db24c6c697131a4762b62c1b3036e401ab3ac33f2ce95b0e1cf8812a5131f54944556782ea559ab60c40b24da26b2b5fc32127195af68a383ba88eb1c0423a539187f64e42b5dd63f1c115ae6383870d24195ade33888e8834709dc0d156b58ede1b8a57ec16f08a216f42348afd0c155ace2eb8160ad6351dc1ed829704915abe4cb88f707195ab62e5816086db06040a4836d2b695aae08580ccad531fa436156a7923e260ab02c4c70a6a12aa2d2c4d12c0916762ce85a50f955a960e492da80c3018430456a383ae4b42b50c091011e09240178160ad3f096c35481f504214b3e08280e72aae4b3ab4ec66f0bd15a6e36c84a6ad3309bc36b8704ad2f041c29d969583a24b6a3dbc4d10f6d5a4e35c8228a807044c0ba9402ad231d1c3c94009807e248443b800908c95a3e0849650ad1b0414981568b8e521cc42aa5689869a04dab43c4fd27b559f6311967cad0b06b4aa856838e3a1ca41675681804e11f2b3fd63f1842301431b8c28acfb1a0c61045c98b921852b3dc10701cd454e13c9152acf302c405787328a6f1b4429b84a6ac37042cb0d5677a39e0932b3ac33d006959ce0198226a84307e4a1056718a7659be083856eacdb1d9c271966b8e8a1cca9abd44b0b5616a49ab85ecac0358042325669900e49da99ec8272679599e3b9843510a959961f783a525424c0497b54a387c6528ab31c33d067e4772b30c2eb020a4592b2fc4c7094d5976078888d083203629e9c5a90b4e1fb48bb51a38e86468a48cd587022a2462185c08b27a50c0e18587290605596e41a87e7175d21e63a48878acb3465c3f396578e4644d2b2ac9cb1085594e350869d08fd5946051915eac7f58fc314862d181d593e70a86fb1c2d59363a282790f1633ec287564b8f9e1e62b24c0c3052602cab23cc070c762fa2b22c7630dbd590e24686eb224d59060c988ad1129549e0889526ac7f30cc3188c06ab9712e4228851f2b9550ae0b4942aac7b050ca7b8140ac77482cb1cc9530c1958de3a086be92070394071851b05b2234a095c3a71206053a094c12b025158d604b9634a27b1d2c89e563581de02eab19c2bb0e65579628f95e4ac63188c334562f83ea08eab16d437018d58ae2d9861cac53008c00d818309a6024a0cbc0f70132065c05d56278992024ab12c69103e5))) (q (ReplayFast.packedGroup 6 0xb96404832f082a1fc4172974b0e1e27148db4d419a46350419985752fa5346ebdb8d1b2faa3572becd7d918655f9e1f88c32af6f5edc90e97e58e9e53eabdbd7b717ad5f8e3b397e18aca1e4abdbd5410fa62f04bdb8c21182a17dc32d8b86af6f0ccc20787f10fa630842ba87a1185e2024be997b705ca1a54bcb8c2c85cb15d41cf87f1103a1f4cb8896af134608bc17296c2afa72074be957dfad725b6aaa0c14d1869237e2b988de9b4b1fc46d286bb2a82268246fc8df2f9b208448397ccafbb1d7c8db57938aca5e4cba64cf58ebe33d2bedcbd72faa2ea2bebc3ed223d36ee1f696e3062236eabeac40f0fe220741d2833107c21c5ca5c975992125d62be9c7170f5626649109759938a52ea3d0d1d92eb2270a38bc7170f41243e4878626afa307940f080a901cd33d63ae8cf4aedb0f941f08d4cae1f1da48fc56d7a20243dc2ca9038ad1b1cf41f8931eac7f1da4b6b521d8b1259fa902c4cf0c3d471e2f585e90b06129a837c8250ee647e282bc40121a5069eb3c81a691bf268cb9048578ce2215a1e0d4b9136d0536be88589029a0f045aa899f0c2a0eac80e8c150bee43b21e0d7d72fa21d1490e97d485cb1ba4939414dafae5f443a28765104a06a41e0906f18425f545eb94dd0756407490282e50aca138c954878f029a237c8e3968d0a9e415c91595faa0af1d141e983c72cda1ec4419414d8b1218540d48189279230545e097450bee05340b1905685cb2f5ca6e81a90cee214c42c87ad080e20cc1e388df05ca2fe2902d7d103520f048378bd7104a5db490282970f7259b433b506f878206a4beb97d10e8a16241da97d3034230840c5921d11bf162430a83ab203a5f6c83743c1afa21d1495c9669100e101c1e08c212c7e5db446f8bd717f215d440f87d305ca5c3c4ae901d07562ea45e08f69272d0b9680e818927922e0c5d48bc116e60cbc3fb82e4aedb47445eb563f91be48763f3883091bf1624b1f42e58ec2034c1408311243a0b9446f88f903560e3a1e0d7d12cd2101c95c87d318422f045fc857503161fdc19983c12ed95f6e2fb8c14afb30fbc5d457d78b1220a4be757d58b125f4eb1f8e3caf235e441ee57058aca5c12be8c85d0b125f3eb1f8c2098cb58fc63257cd8f4e265abe5c6fb0f255dd6403867123c136966d297751a454f560428047008201fcaad93d4ae9b1d142b2974ca3ef1d94339856523ed4d561f89354af93159427185128cc3137c0c5840d0cc2459abe3d30126fd42f634790bca78b04440b493c4a5bf4b7c0a857c5886a5f0e3399578af775eecbb35763acf25d8abe0d71b26d95efe1fc933eaf7b18bc61057bba6824dfabdcc63516d15ede1f18b72af6b4dfca5489a0af6710c497654a98fee52a2bd8c82106661fdc64e937eaf5f1dac36f53898ea20aa49c4524790c605a492357a3900e1dccbd157ad8fc61d2436257ab8ce623a2bd4c9a910215e8e33897a2ae9f011c02286c4ae5b5cb4ba757a7900e179abd2c7732f4710d442d537f8fee4dfa82cd0590826213480181b320a55e860fc82d0aec31cf4994831105025d844dc579f825e0d4abcec6970eb2137c38d538f8d2e4e3abcdc86711354d562089354af331da421e57978df61b72bcac3ef17655e4eabe854e8c07565406546018c02180cb0c5151abe61af2384c3e51036102419988030e1245444155791852210123d3c7170f4e0eeabc7c18b18555e3671d844d040e0c3c168578b88222b1a1ecc3dd07b20cec20257898d52119abc3c4c110ed5e1614b842f07b15e0e90d932891cf0c6c47388a6af030e5c1a9577f80ae0164373577d8e620b42467c23b119e229abbdc20704095de6048824aaeef22bc0c85775874a5c82808c7f720215dce07e8874a0230cbca5c439182960e4219ac38f07220cd4027901104795dc692b81f2aedf044c09853c5a78a053aa5fc11302e252fa64fc93f1242119a649cc97193e4e6c649576d83165c3abaec6972eb911d63f58474aed747242875769a50a4d04b61576788124d82ba5c7d32e95479e3e991e6ae431f4cb9057598fa65d62bb2c47f0a21479e3fa91e6aec704a40d2576191b60ac2bafc6e92d855d763ff8998aeb752e448457598d2e1fccb8856e9867a5ba24b0c76b100a1b821e0c82112ba25844cc92210e2e0f02a5cc7d32971437643b9470a067437481956e9851e5ba2babc7210e620b52baac04500820b32ba9c91508995d3ea2c974f0d7d5d461f18b7aae9f134423d574d89c614520d3c129034d4e0e3f59382ae9723bc4b683530b2620529cbc7f7272d5d264049272ae8f034c3309006ae8b0234043832aae874fac19542e585ca5c3c8e588dcad8b09dc195445788ae13b286ec5930b2e4372819d02f0b2240ca82cd6c520b206ec7f457418302505ab9fc29106760fd41ed533787ea4cdab87c5750cc2137c3134d53ae1e354c1cb8d86ae1f0e7cb87450d8a0a143439953b188624ec2b9ec697100208e4b57573b840e0d52b9cc3f905221d441ed87b522695cdeaca80c6ae6b23d44d05733aa9a028c16a573182120332b97c71d0e4e143ab2bd65707b55cb610e8034a38f00b48e3572b88ae11eab94c42f2ded5c9e5d983ed16f95c9603989430ab95c8e35f86c3098a11543a5847aae431fd42fb8814ae3f1ba410386be9a3f347c6aa83971b115c760c18144ae37) (q (ReplayFast.packedGroup 6 0x18ac5b8431b83ea50bc10942958b6a1f441ef842106661fdcbac896d11f24834c1086bd14c20a541fd839f071e0e3402696f31226113412b816b01fa2db45ba89d510ea181440b86e925ae2dc43158b68852b24e43b38a610d7a1d0c2da87d50fa21f341ef842106661fdcbac88f9241a60841d5839f2de60e3c1c68913009a08bc0f6844d061e095c0b580fd0636239444c942b17460a54a4a8b45051a2a8a14ac51b0636238c92a80d9061e293c6438c75189221d40708605060e3f8c80282950b424d1a49cca610d7a0f7c21083330fee5d6447c920d13be0fec1cf96f3071e0e34489804d03da113412b816b01fa0c6c5b589d511c61d7443a92552992156414580d51271277e53086bd0b6a1f541ef842106661fdcbac88f9241a294c1cf96f3071e0e34489804d045e1134187825702d603f45d0949513be1da41468cf494a7108419987f72eb223e49068c83149e31d4529875d073e5bcc3b494c9236e0e34489827f073a08bc226830f04ae03f467ac30710ea033c2ac8938954703841834a618d7a29841fd8b7294c316d43ea8ba88d7b0f7c21083330fee5d644b688f905065b24a6492210eae272c914839f071a08bc35e86510c961a1c40b86e918265d2461246bd87be108419987f72eb223e4c1085b50f9a1f441cf838d045e5b2491089cb2452528c1878645050653243ae87570eaa1d0c4b68a610d7a2a8c6178cf52736305267ac6e90df6205c2f98e4b1c5e15f4a6c4aa387be5b2491089cb24522a7e32d8c208d7b1d743ab8cf51bf237dc37d86bd08ee11c416184a52d692986b2787430f26385470b8de70aca45422dac3df08420ccc3fb975912da23bcbe985711c0a1f942da839906a6205409785f30b5516d61ef85b514c229963fb842106665f4cbac896d11f248341cf96f326fe5b0c1c7838d122617ec12d8117089a07b4a9080fd11cd29862da83df0fee108419997d32eb225b447c9821153e0fec5328a612ee52a7e1ef87f708420cccbe9975912da23e4c108aa3153e5dce1cf96f326fe5b0c1c7838d1226130c12d85b702de113407e859e8b6b0f7cb649221139648a41ef842106661fdcbac896d2ee648a41ef87f708420cccbe9975912da23e4c10839f26fe5b0c1c784c30b6a05ac0db811722855dce343937e9c3b2344463823d25ee0842702c3df08420ccc3fb975911f260a41cc838d045e25b4b6088150986609c2fd88ef06a2081c1c7835302d200ec12d86e930421d0c4888e051c3a1c543ab875d234e5d7cc124e1d86661084bac88f9071e013490697731bdd3816141820d299238143ab97491c3960a61ef87f708420cccbe9975912da6084c1482832d92532491087570eba272c914982b2ebf19443258e011c1a3794baf939ab05718847045829b04260a41fd8b6cb05360845d1582787be1fdc21083332fa65d644b688f911de60841cc96c106a620541c78111098616dcab35825a442272c91458238bfe0532c10c7d307be10843fb8333029a17fcbac896d26fd607e1da83fcb03b128c2f8493988421d7432a94c90e3224e2befc33308425f7ac0dc28d060d1dbe39087270f210b0e404876f0dc10ade15b82c30e6560663b186e2a7430e649d056f585220caa3f5c7410fd65bd2c0bd6b9263d5fe627197f8a7131dd49c454b58ede52d2bf8c7632fe16056117838cb02723bc1a853d58e8a4f528f3c76323cd4f5602380412f924f52c08d71b0dcd4efe0e893bea6d707349b5580f84ee4652c06c49d08c1602e02a805303b945463a086fb22a1602621497dcb00f24cc00b580585065322c01c239121223e41c65151a2a21b8ac00c17d02c15fc63a097f0afff13542b754dd87ee465c39194dcaffb0f7c41b57fb84de093abfcc7670aca5e4c58e850ea41b10943af828724195fde070877523ea1cc418457f5819e0c32bf9d14712e15fc637d8790afdf1ca416957ed86625f4abf5c74705a15fa639e962288df11bc23054bba246451ca5d531d8e8e0b4a4dfc3eb05061cf44df51e78fea17dc2b9894712da170498e91e6afcf1ec434e918f06e95f6e5eb97bd87ca30ca488c7e30d7d19a64888668af6f201c3e554a58e865292bb6d39b1c615d2e3ae968cae5b0e943f897d6ae0f011c0219032adeb5d3cb96554186be1f2aa1cc76510b54dd6140831126e948f63af968c89b71d7426d923ca3831cf4b6d5011a3d24d526f8c17b2de936e60a585ea9b5b10545e04cdb882a106466d4da588325f726aec75713193506bf38b72829b5ef40a64d238ea247043c486be906b1f9c41a4d1b8df64e6a67fc4a327361e1c2a6495b81c20c0a0a6c14d17d11e863a191348c031d0ca1c42e5aeda348c1f78dbc829b0b9467f83ed029a48743008bc1065e30d420a87f107be208c6108a09141a2dcc2ba87a105220aa4617966d0ec62fe48dc865f09be48b442083db138606244ad4cffaf6e2ea2300c14d2f6e5f6c61a42e597825edc80e921d1a3655043f884150c022ea419783f9029a5d2c4e28985236e4764322875d2e0a37c46f482e51bf11806aa08bc1082a1fc440e8d1b243a1d3c41197b7203a0eac3e98f511e9e2ea41979011122e271422691b701fa1d7c3ae8cff0aea5c1c9ae97b52d5e00f412a804f0c0133fe67f8df109c65c3a68dd7b7203a1f4caa087f11a3610546a097d5065e36b46d287a11b72) (ReplayFast.packedGroup 6 0xa2c3fb809c83ef17ec9bf409da6fe5eec4d189a1120e23b447a921906a64a0c1c7809d03ee238aad2c5770e1155868da94970dc11eae3ea87ab132e23cc4d183512e3e204aa6cc7cf26fe268c980c90710d64864386882a94c34c049504427884e298218dc255063553363e397e6a927209cb8753d9897a5e229ccc29b2e254e261f29750a5671d049594857900e215a9b0c7452f914d5e39c9398a42f0fe490b4127824e5ab29a4c1fd2b49471641391c49207096c481439d8dd60e7497b4d0f8e8a1e4267ec6fb25ad33de67e8d0f091a33da727c33330064a526fdc7ad13a1379e269856e9bcb2014bd74d05aafa4844be44d018aca152a67fd4212e4532163a4974e98d31bec3604a53810e15ba4b9c08b26911d56070914888ef026c9c4428b88ee1d54145814c8eab1d5442e87432ff9237e08893d88eab05343148119185511de0a6862905160f946144393850e0eea14ac3e5188d0a2e31483330fee10241cf9391134223d41c789a3120e17fc3e9829503da5eec1dd816b05164f0214ac7d311bd046623b8393023248a421087f7236e1d54c0491d9052a0ccc0a686290cae19445298743073e5f549c889a31342241c47a9285071a08bc6348c8512e620ca643c809303932163d687e70dce128c69f4c699a0231a466280e1051a29b6190830694a704649148477029a10843fb91b70eba188223bc47708421fdc08c91b70eba1d548ec922906660e7c5298a6d1c2e382432d8e031a362024251939b1c2a1b9c37487d1045e2994b614a6d8fee192c3288e0d1c02346c40484a31c161b9c3e8822f2ebe2996b9a838c94a70a54387839292e7191432b864b0ca230945a98b8d1826038467f44778726046491484210fee46dc3ae829508ee1c3e3f287a08c43192c5fb44779bca192c6f343bd8986167a1c9c39308421fdc08c91b70e1e4764914883b0666208442f84770d0633347288e3d250a528c910830f0c425fc43d587d11c9d0e764b98a52872711dc3fb8119301210848ec92291076217c6fd839d0fa20e4c325865b1ca2321c72743939c8a34141c98e42873b046491484210fee0ccc1da839d0c965f6c31097d2873b11dc614439386425fc208cc29508421fdc19989c5138623e44b68907073a04641cf9285071a08bc1c988790fa65b0c374839f2e421fdc5ba8b6f0d2a1bacba4971118490e4e1ce82950f42271447c842106661fdc1cf838d071e270c483928502320e741c989cb10de25b447787cd0fca1f9cb61937f190a130c12d816f077904661ce82950ea204643e691348233271408c86d192da4e440a64119938a25b4b6186e902321b7447c842106661fdc1cf838d045e1b4460396c30dd24dfc1cf85fb1812300c97b9749181504664e2896d26fe0ccc3fb842111f20e7c1c786d114da5f4c2db89c3120e4d8408c96c3098606ac7f1838d045e0a849ab8a6494db0f845d14a65a6fe17ecb6186e914da2994ba483e117494d5e1ce829510f10ef61f083bd089a5f4c1a9811901fa5192990c3e106a129b61cf932125ee34ec5368e16a64334e470a8a6d87c22992368c39d0ea20a5489046bd8ea244821cec39d08ef0f9435e439d86661fdc21089c511f20e4c4e5886f1386241c4b6839f250a0e3423b86d12ea229b465a920d089a0e743e9825701fa5b0c9bf84c310e91b464e2896d11f2108419987f7073e0e3411784770da20e7c61c8c0f0fa24bdcb9096c3187e30748e9c6e92e911b4623b94cd138a25b436e86e92d861f4c60744779386241c9428b7b138a23e421083330fee0e7c1c6822f185211dc61c87d112da5b0c374839f0fee0ccc4108c390d2a4bdc4cc93210aee307223bc3330fee10844e288f9073e0e3c0a594cd12da0a5436e86e9102e17cc23b8c1d0b7a4fb437d8c3e88ef44fc514934b008e1b74374847708e21d34111869d0fda15f49ab92e729261f0cb3a91d30bda0a4c61f86d12b2a0b529abd3eb2ac246549ab54d5851e0922a66c29510760eac1cf942f10be434aa17c3e117614f1e22a847c96031fa458053918fa617fc9bf4b0b8e8e1da45855389837e4f029bec7670a9d4c86ba48c3ea5a7155ca6a52b38ec65f2a653c62d0c72329a8a8c7930a1e1ba4a6651438fd24b5c23c86e92642169a802c76726f93f8e0b791428727013c026839298eb1fb42d385ab08e631d2717c7450ad611cc3c984d70b5138760fc96929c0b1f54b604df992da5d626fbc823271133d626785ae990f1becbb64c75827e024a551c4630b5d294e3e887370d59293e3a8939091cf1dd45514295852a0f7c35e92ab149e0f7c21083330fee31d4bac88f90d7a483414a81a911ce294c32592291386272c483886f234e09fc1cf8b97071a11343ba80e1045e4f1a473c295149e0f7c21083330fee31d4bac896d128e23e435e920d256648a44e189cb120e21bc9b0839f071e0e34226811504ae07c46148b97190e239ca904c87845e17ec65e8817090a1b2437496b5187d320e0fa8e1c98eb0a541ef86bd18653126261887694c34b4c89c96d494a70f7c21083330fee5d6447c86bd241a0a546828cc9073e5bcc3ba80e1051a0e34489822f278e1132527c295076a0a8420149df873e0e3a49cc28d0ed20c84182490da442272c486886d0aee196c42287138e26189a472c8092339238ebcd942a8d7b1fdc3e797de8b6b))))) (q (q (q (ReplayFast.packedGroup 6 0x62462d09884b11f145408481a2a51f4a3c950588d96fa083461d588b9d026226abe8306b10f3c5c7a482a71d05621626796529aa31f1c3d883790d3a1a7c7e38f171ed63b141a68d50b107046c96158818d3a1a8c15f987f84e2089ab79ce771de203dc0b896f28c7705c407b88772416460c441889b0c7602e4c3ec00b2da161ee1548400b0f3146c07458779e1a3ec43548f9eaa8b048caa24e1b9c3630c2c3ac4d5231535466aa8d4f0dd63542c39cc4518761bac62058718e461ca43c84e1b829a386ac37c4d30c3d48e62699238b0db0534618586b8e7a50eabc8d79107ad61a60a68af2b0cf0fcc4f258658d1e1a3488a5735ae6a2682c31d823102961862be8618a41f1d9c02c805309c6483aba8c75d2ea1617e03c807d0c395dfe3b588052efd61763b387210a621e3ac2dc4c91536175401884a4b0b31ff420a9282b0af015402c85f0aef708bcbbd58558dd64fda970d2e101ad1386270862689ff13fc27a871ab0a7031c06687472b296146224844521e9613e1c2823eac4f0164b13584d8ea244d2c25c1cb28815fd611797f4b09305f4abb56af881e0f9a438c9ad10e25b8a47ec32f0fc20e5cb5746cf91fa1b3ac1dc75b3075611e21298458ebe1e6a486c7fb1219610e3ab82830e7e2632c20c3ab21b560fe1fb96f6a607038c981936eaeb323bcbac49118df62442c1ec4c709515b6e3cf882aa3571ffc8d54c878ae61fecbe94aa79002393a3b6c69f1012128c3b68c870f961b9c0928aa689d713ac06f8554a943102c85b495f8d2a1cd44af92a0a3171a7c34e8704920b1f5cb6d479b920a1e6c3cf918a8f3746dc3cd890488b71b9c370845b294160ee20e9295047249fc17158398fce5084124826d06e960de13a8226b06b0d0414d83dcb0675654062583189ca5dcac17c37504da5022948d05d0366402a828d00103664142389d12312b215dc32d87132521605e42e9448a1c7123487151ab8eb246aa9c1c3f52e7e0cec9c192e7227e5d02b5ec0a300695ae620796b9302e5af4415570d852a2f822b3c7e7008a010c1bc40db8ace036a6f0cde91bc133fe3f38083008a010c040970c86db1f9c1ba836d06f51b9637d86e519fe1b82c16c4851979590e3ac96429be7191c3278df29a03138c680582b886650e2c14c62918d539163148e44a2c70a441fa9162b04f1fcc3fb8d84b04b4aa433b5821809e4912c0ec3e529b1604e2bb818b0c4d1fb63fa848d0eb24c223f3c7ed0fce59fa91bc7f5246d438634a90e0ad7f1d1cb5f580983f60a7ac01c7310a1d49c61cf9270affb42e4354907ea6131bac98453e7882a4f9cb61574b882a5d2abf3c75d07595f2e3f883e52f95438639c90e0afbf139ca47442d885a10a45a357cba54226c4891840f10815f2608c8bc898bb31743168c56af7710544c257af981a18a4613539388324e4abcdd1af1085337e66f842119d935c642188410e2a35c2bc4c31105595a0e3a396830f29469e32f91eca29f2074199914f234d48c63399230a0234044994532fa7361e1c99754e18eda5382bc1c4d50e095dce3a29492aedb1d7432f883caed72f541458bbeaed31324254555f89aa557a80dd01b036641a2bb3c3a50faa204abafc5fb22555d463f8883cae9f0cbc3f08996ae6b448c6d254c78ffa531ab91c3df2d995c863c987970e86217a173c26b03fe0b9c124524584aa4912a27c8a5119a513ab8fc09701a95c46162968eae1f133c0238053020a068ab6ad0c32052165485c5323a5ee1bac99156c18faa23bc4b68e3b2e3e381235ec3f90d795ab62098c50a71f111486d534d8e8a217c3c85343829a48063148c2aa0af138c2b2850e8ef71decaca4a2f887a465a49ac8671166064248bc7452e121f1c91694928f570a5c8be47a7b02626da38cc5650ece4802303c29726850c5e09785ae813b04641da839f013a0a5442f83170232311cb6087cf2da90c5e1d5905685131d0cb66927b25ae44f423c94910f0e08742c0976a813b5ab404e8119073e30d45be9285121225b40f6828918561fdc3e88c3b062e18ac5f94317a5ae1ba43468816851307bc1cf83330fee1024942890911f20e34117838f12da528c18b8319023228bc51588212ed24dfc37484c30bf6482c60f88a72e9254846208117271d0276b568119013a1f545d983fb0d790276b888119145628bc61a8dd317660a2404e8c2a85130e7c204833305161fdc484914711de23e44b6891306a60d441c7937f089a05c4088813304ba18140f8934c813b04646e98bb3186a28bc51597110ea20a84b5687e5073e102419988210fee5d9c94a92190f4e062c5cc827f0e2a1c645af8321013a245c3d58c3a813b48641449767031e063420487a7073e0ccc14588210fee0e34b5788f70af223b404e886706a6181ca9c491797321da45178a2b073e08bcb8788e7060e245c49a8c01019e113432481ef03e2095c29597138ab221d2b88c7512d5a0f7c890570f8d2a0e7c3fb896d13325b0c97b85770dd23104ba48c1eade737d4a9847ab8c4a1eaab6acb7d11c6311ab60c2a102320a541cf840906661fdc5158a2f188e1f3ca6c930111ee24544d1838f071a1134b61816b04ae03f437484c310ea1b74b6f8c3a80073f8c001859ead6b0f8c5be56ad82320a2c608564f82225192980c3e52601238ebc19284813b0f841cf84090666) (ReplayFast.packedGroup 6 0x396c7818a730ace0fdc5ed8dc3194a104c2088c5319e2312c63998811a9d31ce396869f18e63dc43c496cb1ece626c8ce917298e71c943968dff0611312e72d82a91e0629cc1fb8bcb073e371a539c2a914e62f2c14a8411190129ce72d8bcb052a2c643e38a731b26349467c96ac94e71a8c154869d0456396c796872d0f8e0a5420383dd17962c642098c732df629cc6258a71237531ce34e8b3319f231ca796cbcb16321a746e196fb19493c0e5e58295080e2c6439687c70d3a1a8c1ea8dc3194a10446788f0304565bec6924f038e4a1cb43e387b1299a0dd4c5d83049cb70a5472bc4091795354666b89af08052e667b384411e892e46a8c8eb0852b2f2c5cc8295172235447818e569aa33cb472b8f71052a620472d8b1924763dac6a88f2f073e010c1c291891a2948ee7968e571ee20a54c408e5b16321f1c3d898bd010a3dac797839f1a3e0e1468a837923133b8467c93789ee31a7c351826b049933e667c80570e4a1cb4217923b19f13cb65c8885e9e070c842014e5797222c6442f8fe49bff55f4c4f4cf98f8e33e26c9c5671561355e3748d0c9a9f1cb439292bd0f8a1f1c34f86a30d4245741b78307060a10ec06e81d5039e4fc2686c85f0e4a1c7c3c84cd780861a8c35080a9023a00d266ad78f16bd3206640869d1a1a2c64351822b2df6335a5ccce5b17312e465c8839f18892e4614a8d4f07ee2c64392869d0e3e3d5466a8d571b263d9c3c8878f31022e448b98dc3013a395a6c9ccd51aae0fdc644843916321c94395872d1e063a44183878b317a3d6c265854f1eb214846c9809d1bfd3c0e1798fe49aaf0fdc21c82a916321c94396869d0d4661cc7b3983719121e246ab4cd587ee0aa4652809d19a9353e34e82a90d4608ac6a78bb316323c0c154869d3119355ec44989e9aab07540964d4f872e353a644c69f0d461a9e137824c852b396c58c82951ea23dc435387b105522c643e38d1f2d6a0dd2353cb191ea21a9c1cb8b1919123d446a7c39f1aa932263e3872d07b63d44796869f0f62159c1ba83772376457493546a7ae1a1a9c7698b191ea23cb434e869f0d4610ec0d481cb03aa3bb4a96989d013626740788f1f01aa22344618c891a9e355c692916d0fae3c1c47193e499131f1c34e86a30f62159c1ba837727c6620a353d70d16323d4439687c70d3a1c7c34f86a30f620e1478f824d22ba09bc8c483751e0e3e246448d4f1aae349435388e2ae1b2c641cb8f509e5b015402b8f2c852b0a54b8682a92e4d5c36bca8c46a7bb3b2c76f86c91dad0a5651887c71cb61cb49ee83db052a20a4b8642958f8e1cb472d93dd07b61ec458c8375052a372415496b5b17654b29eed3dd311e0a56b5a82a90529623e58c87c70ace1cb4c478cf107aa46ec21e588f96321f1c2b387b106ee04748df80a90d3e0dd48ae87250e5a0c1cc5d82a9188d4f7658c87c70f620ddc55683f117325afc5be526ba6f23cb272dc69f0d460b64128926b08723c8458c8e5b1ea949ae34f93dd24d5396e1cf8e5aadf70e5c1068f02a4d71a7c35182d904a22c6478d83970f8e1cb4b7d83db07be1a746208c3b17661d6c1fa83f716fa311c93598b511b95bee34f86a305b2094458c96fb1e363c841e384471e3d5bee34f93dd84723102796ced3070a3c7a72ec8010eb61074b7d4e5b9cb6362411c8d14996f3b0473f94671db92c669fe83ab196e594c58c869d0d4211f4b6683f7188a2cfe5e5809d17c12c6665b98cd27ba1a7c58c8b3f1cba394cc478f2d099a1314a02869116532ca47d558b38a364672796ccb72ca64f7458c8b3f311e1f143d885ab0302217c796588f808e1a7435084cf08fa1c94395871f3186623c3c94b19a7ba1c9438f8b1910be1e3a58cc69d0d4232dcc5984cf08fa2c6402393dd31871c942b681a3269962ce65b93dd31660ec49fe98c32ca5501ea0384c309823ed2a03d4071f7d634e25b84b51f7d2ca67dc86c91e4d2c66594862d1631634625e84c31f45633e78595631e45633634f86a32979632e392872b0e3e15b43be8792b1933e7c3548f0c996f32dcc39c69d0d3e61cac45d4e90f25543e0c283b10122187a796c7250e3e53a43c84d6fa26a217a65bd3dd0e3e1ec47e38cb7030a0ec4048885f0c3e632489a4cb7996e632a67cd1bb2e1132de9ee82771e8a32dc2248f88996f4f741368f2d04ee3d141398f151f4e3efc392872d0d3e6334a8798c71d86165465b8d6f054e622c67c58cda7ba3f1c154885eb1974f747df87c50f620ec40c085ad0d1a386ac64c7c50f6216bc1b383aab18f0d9c9d758c58d523c428ddc199033646fa711c1d307b535be71182391add3136671841318992a3639687c70d461a845458ce3151a102467891bb07b9630e3e287b1030216aabf9d3572fe60f9ac60c4d7317962fe13d9874b17b09e48c54b918f1a2e42c5dc69d0d4661fac5cce7709f63e82c5bc3a52d0d62d643592a0b1671c9434e86a1012209dc9a6847cb1631a7434f827b09a21c12c57c22706ca0b4ac56c7f32cc962ae0d98e88b15309bc12558a79dc63b9c1538e669f1b3e342238f670f123daac52c4d72315628e041807f06553e367c487891f19628604580892315627e7988f03054e39bac4ece91088e3a52c4dcf1b0d923d62c4cc50908f9625e3478faab12b1a7c35085d50951624e77f86a91e45)) (q (ReplayFast.packedGroup 6 0x5cc905804f1e4600547ab869d18e60df4785834d13c531ce09787c70d3e1ec48ae837898a312bc25f84b31aa23e8a2d8c09901f202e2068c0151eae112c6aa4015802a49240688cd91e7603f4726817118a2230444b844508923e4c7ba83c718e6594495d82a105523c2c20083470b6200440984c7398a2336479d84491eea11147c983c701fa05c400a889724921cb438f8e771aae02e4a0e800b068e31cc16883fc9ea30994ade4e4d8216041c73b8e971aae025c05c4dff810207240ae4dc985e6560266cccd901a1355666c8f3a98a33bc40898015112e05c4b0340d1802a2304097803b0f8a1f1c35186a1319a3c8c0278d0d18a23cec12b8171088a3e4c6e482d905ba3a5c0298dff01a2010408180a1006a355407140d19bfe63347918c511e76095c02780d1007639dc6ab96f29bff314479d98cd1e4600ec02780151182343412b81711f4211147c98dc905ba3a5c02982d9112e1a8c35081cf2b0202a4975808b00fe021c01a851b021e3234b6896131f4537260688877111a1cac38f88750542355c73b957d1d2e5a14778850f2e05355e34e86a305420a9c7268f0a98a3355c74b8dc91cee025c00a88c1319a3c8c686804f01a23e84924803b02e23144785963504aa21dc45c888d1ea206e46ff8f929ea3035c2ab81f29bff06a46ff81ad1daa4bf47784dc99aae3a5c13b8015118263347918d0d009e034401d869d0d464f8c0848f0b04aa3724162971106563bc416c809b02e206b443b888d01a93726351869d27c63c2c13b98cd1e4600544608897025e1f1c3d88f7506f60d3ca9d82a1291e028c7788113026205a44c98ed498a7044c6294d57802a2304c668f231a1a225c0298d571e1605c46e48041014246fc0878c811eea3c0e1a781309b9363347918015118234346ab80d102e2492473b8dc9054262e405f4dc99e160954082827706564f5c16c8f931b920e247968ed49aaf014c13b801524921a7435180450d26089c9f18347054239dca0e952f02d23bc4aa28ed49a1b3e8434e86a3020203d407d8f3b1d2e39dc64093e31a1a3dd478582a12a7503462578f50802b6334451803b1e46013c6ab8ed502d23c0c8b98873002a03fc7d04015802a3c8c6ab8ed502d23c0c01d804f114645cc439811123120b6407688a31256134c26384d51f463e7c7d395750b7a1b240d480d1092a61e474b40159e46355c76a81691e0600ec02788a322e621cc07f8fa11146355c8b98ed51e46232c495918909a6131c26a8fa31f3e3e9c2de94730d92005424951899e46355c76a81691e0600ec02788a322e621cc08887b90f8e1efc34f87b124763e8ca8692cd1f3e50cc8c49574a4773c8c6ab8ed502d23c0c01d804f114645cc43981852c5604440b489a702a646261c48f931bfe03f479d51739daa1a7c35084af1ea262fc7d384b71f3e129c25485350a7216cc7d28e97038e269a7a8c69d0d3e3d426abcd571e5a3cea6abc0fd1e46095c791804f00761a7434f817110e612bc6ab95a31f4d3d46ad195229e93111479d4f2d82fa53a2781c25704b63cec6928fa69d1f16cc34f86a10b7616fc7d197691f3d37fe0d98e97020a0bccac081ab1de13296027825b10e523fe75c8f711e461f1c34f87b1072a23fc6a782391e160de41a68bac91ff05dc65288ff1bfe0964027869d0d463724c5d93e3054239dc01c887310d24924464823b1cb7003405c4dc9809e3c2ca9281f525e523fe6ff88ff00860964027872b0e5a1a74351838507023b547c9805502364de48df81a903aa072c0598e971de24f8c0bb8dc92aa254949b34dff9f521e243c695229b9303c407b8e971cee075417980a101da038a6e1c6eb1f4d23fe1ca8d4f11fe0e1476a8eb91e1607d40b9950904b2013c652839f1f52370c43480731192255c11e87891f4e1b247cf8dc9098e13247d08fa30d22164c3074dc98d3e1a8425498950b6617847d18fa50d0e58ea6e1cd571b271e247d34d57895e634425b8d51b12a3e7a6a7c7c70f6262041bb916c91ff3ae40b9950904b208bc0278f0b03ea0d3411d88cb1192230447f98cf074e329469288690de63e9a692c7891f51329607e8ca51e753436050948e99b31e347d44ca5888e03c407b8f751d2e39dc640c0a1018931cea7986931d720d1c629c17102613146c5d82a10171313604b869f0d42563caee8fa10a36149cb2f8f9e9897105466c4b99b0f60ff258cc0f101fa3a3a546d5472a9e3d42539c26f30e9292e0d581ad1d0d104e766811b1d5d0a56539829519123dc46864295852a101c392872d18a62a34626830d18e62e645e58b190f8e104c6258a4b18a20f741cb95451d9e0e2478d4c738e4a1cb4029805706192a3614a8bcb151a2e645398b19081234946e483ef072e10047a84a8d98a60a542038a8d173229cc39687c707aa33e44ba840498a72f2c208829497332f2c14a841117320a542038a8d18992e6614a84070e4a1cb434f8b9922ba0c1419098ba97332c645398295080e1c943968c5306420c146448d571731314e58c87c70f620de41ba8a73052a101c392872d18a6015c7b8830919ae0f742014c5396321f1c3d8837906ea29cc14a84070e4a1cb4182830d00a63542625c4130812314a539ca7317960a54625838108823cbc7b88f48989729cc58c8f6a94e70aa45e58295080e2c643e3869d0d3e) (q (ReplayFast.packedGroup 6 0x6cc97e8ede9f3f01440278f249f273ee427d8e809eeb05e40bb8f5e9eaf3de42238f589e9300f401c8e689e77012c008869f035a3c8c0f982d9116a22ec92a855f0a36467479d920b007a3c3cac58f0c9e77094c7e6927c9e4706b4bb896849e1703fcaa14ef18d3e1a8c439927d151a2674a964ee99d0a3aec75e8ed58a42498a75cc03b007a3aaa752ce170dd6385274bc7250e56531407181db0a953a3e7df954b1f6139de76f84b71dad394677b8efb101e3ba2726cbbd02322f4a722c1151fc538862078bda9bff09ec8ca4ddb8a7246726e5c9f1144204644f54dc388420a526c9c16911bd35ee34f8d578aca46726aac1692c9d224646888909a4b188c2df93c09a1b16cca6d4b938f8a1a7435087b109022e4c23e4be397c6033431982a917fd336639a87d723b5222607a80cf0e4a1cac34f919d2422146c2a8855d0bc224ec525888899af1a7435084cd313132a621282948ccb376c3324c519d4a31442dc85bb1dad31467d685bf1db5313602a81231aa12e4e26785aa93c71f1434e86a10f6216acafe498daca6023c0a149018b7a57822aac7b90f8a015402c85ec89e332b46538ca8874f35ec7288e451c410a8e0c195be80230a8c1d38fa9109a00442aa87b913222e62008c2a3074e3ea44268f9300221e247a440119f520a8c00883a7109a3e4c3c68f488023004475c8fa709e23e8c4078f5703021c9438f988a89e30a8c1d38fa9109a1ee427884d313221554395871f120113c60088eb903060a8c1d3861d0ce213c2480c50f140113c61518fa90aaa2174697862d2555110608d91be854724044f182950aaa1cac34e871f0d461ec45c982a9106260dc3c487871e163cec7d0850f0d1e1a7434f8c2d185e2fa45b987d10e6e1d5c99184f1054611044c64b938e561c7c500850f0f0e3ea2480c9e30aaa1a7434f8fa7120234bc3168c390dd630fa480cfa713c61554395869d0e3e1a7c480851717d618ac5c94beb8d3a1a7c5f5490185521c9448097312d565c82480c2a900223ae438f87b1106244d4395850f319624024f1c9e31f512e666188b058c5a310a500ce37186618ac5f849e38aaa004475c872b0e3e1ec4618885f055244d43158bef0a1e145c2b689018f1a457c79d8029089656747ab48ff876e0e245da464187c62f522aacc210e561c7c2aa8641016a145c340cc290c722f9a320c3a70aaa59fc3228c290c722f9c50280111d72010c73b8aad1de21a74611869f184a1cb43e386a30d4219040618035023604f476a8ba703562d4c1f78f7525422e644d883dd0866448c90a82948c8339dc0088eb9140a2ab4778957d1d2e06b45a98b710d3a308c61487d71cee004475c8a05155a1f1c1f897611eea2e34b8484028aab0e9c0088eb90e3e1ec441482a9106244d4346868f1f463e84965818309a63e7c2aa8e772afa5aac0858e9709de457c07880292b6e28040a1959d04a616247ab864102ee112c4b18f3b2b7a364a2aac68d1f461a3c7d084d30e3e1ec489a82a9074e004475c80430e5602d428b8a0517ce59c431a8c050aaa04f41fb8367258606847ab81d308863e4a2aacb710d3a308c3518ba70456083478543a79f4a0e9cb3e8ef0874f1cac3e28fa500223ae43dc8725023a16c41d38e77155a028c02a8059255a615c0d28ed50aaa47847478de916090e9e0088eb90b6202d41d3872b0e3e145c74b8fa50e4a3e842a898b90d0214946e543a780223ae42d88e9701de3e941d3810d1e7606ec3418c4d1116495492488b51c9a07cc0bb8f56874f004475c83a709a61cac38f80b50a2e16c474b80ef012e3e94392856f0a361554c4a8ed5038e035c92a88b50cff1a0c0b581f2874f3e940088eb90f721f143d88fa30b4e0e9c33f952b0bd630522d8c05319ad0e9e2d985b91f3e034634f86a13079005630498230c19004600880151eae04bc131825f1e76353c785401181a23e8400a8f5702e6004476a81110b6239dc47f813111360e9c4628cd891ff00547ab869d0d460d1c1a6834b1e163dd4164822a8b63004476a811101a23e8400a8f5702e604bc392871f01f60e9c0988347069a3c2c6a794ff0f250e9e088804d1f4200547ab817300761a7c35088951136228490584af2a4612cc7cf84a90b66054c1c28c891e4500460688fa1002a3d5c0b9812f00761f1c34f87b100aa31444f18901113603fc2d88e97009621cc4608d0d1e160de41a6957302623bc40878011041e084c6a88e77054e3cec5d688ff074e34946e14d518d461a8402096bc9a1b03447d080ff0076314400a8f5702e616c474b804b10e649244f1889b00aa04bc392869d0e3e1a8c35080451a9e34341a38131021e002c08980351de2028c73b80b9054260dc3c94d0d802a04bc6a78f3b00963d5c0b9803b0d3a1a8c1be822b1e460a84a6945b181a23e8407f89e31136314402a80151eae05cc01d869d0d46343479d8d511e160114aa28ef1022604c41a3834b06fa53fc1158f751e463e9c15082c9194a39dc92485b09aa3278c44d8d0d1e7603447d080ff18a2015400a8f5702e600ec1a6957302623bc400380112a8a21cc02088c11cee0a9c1074d0d80aa00547ab8173025e353c785834d2ae604c4778810f1bfe55124f1c0d11f4223144f18cd9820203d46868f3b1d2e3c8c639c26b05de3f324f1c03b01a23e8462880151eae) (ReplayFast.packedGroup 6 0xb540088481099a594c34e86a108fa04ec0238c7517d639467b882d502f21a7435080110902133423e84ef0f8a1ec4b2985ab0b1204ec34f803901ee37d4a8692111f9a3e7c439918324920a8405d9635317602647d285b11df61a347284df581ee05e40088047023605ec220815d012a06a405d9249116e354634681f296532ca47a2460f8c1e37d263ac7c50d3a1a8c129927d18ea08a2697c0390d3a460c43b82a1054e220c8c795eb1dc52fae7408b298d1a546a58ec69d0d42133423e869f00a2012c6ab8e988c1f130c3078ea0931b00e434e88772306220c15082a72c6a463c74548bd84ca09741318f1529e63d9a307c69d0d420044266847d09de1a7c7e684c3233a14d428d860f1f850b5624082d50f1622f47a0490184f633ea45ec011089662c47af42d58f8a1ec40088481099a594c2d5869d0d4211f4277813b1cfa03dc4c69249117a00e47df89011f9a501479482d51949263605d963501323a742d88ef685ab39f4396871f0d3e3afc7ba836729e60b547c08f1105562dda480c481027639f445e8fcd1f7e3eb402880f700721a743508011099a11f427787c50f62594c2d5804700ae263474e81070b6231cc77b8f410132099405d8fa711061ad44808c74931b03dc01c869f0d4658d4441824d1203094c1368f752b7922f634e86a10022133423e84ef0d3e46746ed85350a363a747de860f83764f6a240c13b00221cac34e871f0d42145423e84d1117a12047df8b1d1cf9120645e80110d3a1a8438f813b0e56145423e84c509a212bc04884810b122e4ca8081790c1e18244a9892f01fe158c27d869d0d4639e4028898d2475183e0bc88bd00221a74350871f02761cac28a847d098a13442578091011e12042c48b932a021a7c2d9860f1f623a3c7c98df117da06a424692628c1f1c7c39585150c1e099c1308901163b13ec4f1cbeb17dd240673494f31cdd183e2d989010d3a1a8c30780391e922636a79822906de39bc2238e729203570ca8f460f82f203fca80920b12a6183ca808d2e917b004434e86a10e3e04ec395851508fa131426884af011e01f42408589172654040238fb51cf63ee47d58179007203dc02888bd131a167c2d985bd0b72240476c8fb72aee4b0a4c6c26704c23d6ca798f0e920316cc2de85b91db23edc0eb8df0917b047408d89011de904ee00880470f8a1f1c34e86a30f62335c45e80ed01fe03f47858fb51e7e014c05093e3237e03147878f7d131a04ec2d58ebd06f6164c1a78ba28277335cabe82a900a6011c05091bf18e61a7434f813b163a2ca41d3413b827644da4c6c69d0d4257f44f18279027633ea45ec01119ae54043e2869d0d3e1ec445e9407131a2e4c2d584ef2ca62c7403e8edb1f7e3ee47d88ec30b26302c6a88e8f091a31342ae8efb127e2264acd4d518b26559cab5810f1aa23bea76dc01119ae5404a8d4ed583ae058a5f1c1ad1da9263676d88bd0022335c4c69417189a2ab42c4950509de155402c80570d3a1a7c50c8a1313fe50145948e8f0dd6446a4c6c98d17c60eaa728c69f1dee3b8c763803d04c201342cf85b30b7a48447794be38e3e1ec44c68367226a0d1ca7987c50e56004466b88bd280e540402387250f2609dc0848eed1ca205e47d48fb500aa54ac220919518ea02842628e9d0a9e3eb42908be317ed3946392871f0022335c3c9810904ee1f1c396836707b61ec489a834729e63cec91f8e5100a6573c8ca84732cfd39467458e8d1ca23a5291fc2772a0d3bb613b87c70e5a0f6c34f86a31dee3b8c77681791ca209347724e51807a013c92283f107c62f7a220c055088126360088cd7117a540491f8f750022335ca0387250f8e1a7438f86a30f621e4c9f18375018a0b1401480a12e62263427785891ca148fe45e8edb002205240a091378052335c02387250e5a1a7438f86a30f2644dc06293e3291e11ccaa651378052008c392871f0f26523c084832701253b6e0088cd7117a501ca8080470f8a1a7435186a10f62023c0468079010e059cb29847d18ea16242d5813b09de4bbc89b8229006a0284728ce511df63cec7504e51a80e394479d8e9b1d3a3a44407911a9ca33bdc77a8e51223522f600884d1117a02348c548bd8d3a1a8400884d108fa13bcafe858913c6335ca80869f1db605e445e8059233a4844556851b0b6648fc77a95e118423b6431185e11f6d48fe25f855d247e182245ec01109a222f48c5827b04f24bce7ac844b1e7922f676d801113c6335ca80801109a2335c45e918b04f609e495ed5031eb522f625a805102f21a74350801109a211f427795fd0b121a7c2b1893f1286254445e87050b4a18240f982530b6616f40d488771be200f47644edb802213444f18cd72a0249ac5568ef71db64af47d64edb80221a7c90885b3184257843118edb0bc23ef295ec01113c6335ca8084d10d3a1a8423e926b155a3bdc7da84ef0e5612cc2b1893b24aa4aec74e810319f6593413d8f4108963d7a95dc1ad2b1549ae03d918a9203240476c523b9e923a0473e8e6902f21a34130859ea31306ac722517381fa03dc7364fa79f523e9c439924901761a3473e4fcdb1a63eb42618fb09f5305e40b58eda9f4f482c43988bb249207cc05d8e650356399a7d2cf492a3e3a8474e8e8b1cc23a1c74c84c302f21a3413080f71f4716f42cf4fa18352)))) (q (q (ReplayFast.packedGroup 6 0x39ba31ec71f002204ecc488b930e56122428a810d099e011c133826104b618f473795d91cd518f6008813b0e3e62445c9872b091214543c584ef2c6a02fc15098bb24fa31cc745454b802204ec38f989117261cac24485150f1662142c480470d3e1a0c44480531bb631ccb878d4f24fa152cb4b95451f863ebc25b8cb68a97004409d871f31222e4c39584890a2a1e2c4448c732e1e353c93e869f1bb63e7c2a5878d02e2004409d871f31222e4c39584890a2a1e2cc4285891f8e3a0c77e8fb301ee18f2444c54b0912004409d9891172613bcc42858914964b2c44988891cc23a24546c0f72b364eccaf5488980221c7c09d989117261cac2448515099e1e2c58e854b02e2043427798850b12011c078888900aa05fc9618093021e094c099946511362214b1a8e81096e39e2525c6830e3e004409d989117261cac24485150f1a3f12449c54b002204ec267871f31222e4c39584890a2a1e2c08698850b12011c96593a5111239847508e991d0e12dca33826704b63a44aec8e8c9113152c008813b0e3e62445c9872b091214543c584ef310a162407888892c6a220c44c942b0f1a3b82444d51f1d0239e473284b71aaa096c7b88e6a8a971c7c008813b31222e4c39584890a2a1e347624489802204ecc488cd70912152c3478ebc8a971224347801119ae152c785817109122a34b8886a30d3a4f8c09d98850b123c3c74d8ef50d06012c7db8fbb25961e24c4b8fb904c218f625b82d48a9705c42448a8d2e2204240088cd7027662142c484cf3122011c3e287c700a6028463991bf021e04b40bf989501263e7cc4b825304f2152ca3284b3096e3ee22a5c1f109132a34b88801119ae04ecc488b9309de62142c480470f8a1f1c24480ff1e163af477a80530142566c8df889f025a25940bf863d0c463edc2e88ed489132a34b88801119ae04ecc488b9309de122475e8ea90a963a140d68a4b112649544a188b503e601bc2ae88890a423aea525c1ad002204ecc48869f2576157cc598eba8a971a8c34e93e3002204ecc4884891d56335c75e8a8d2e223ae45c984ef099e011c3e287c700a60284639970f237e3ab4758812d009e09540bb98951d7612cc86e4489951a5c44084801119ae04ecc428589099e624402387250e561f143e3848900a602848df810f025a46640bf9895035203942a585d102c51226546971102121a8c34e93e30022335c09d98850b12133c0238a970346292c5548b291d8e1a8c34e93e3002204ecc488109008e133c0d18a8d2e22122466b8ef50f8e1ec41bc87250e561a7c0bf98950126153c13c826b1dca3bcc77d85211a612ca608981ad23312aa60b88011027662142c484cf1d223a2474d8e8b1d0e097cc4a8e9900a212cc16a4a4b802204ecc4285890296292a54bc171002204ecc42858900aa01646448a97149704448cc8a4b31552a5e008813b31222e4c2778ed71d0e3b1c2598be2951b0424351869d27c6004466b813b099e624402387250e561f1c3d8837b16522a34b8781a31e16015402b80590a9e2aa46448df51dae3a1c7648ed30a420d3c54b4df5802204ecc488b9309de62142c481112856466444d889f036623144b28e8b1d1a3a54a9d83f10c8532267858011027662142c48e9b1db206ccae94aa98e561c9402c854f00aa05c4008813b31221ec43e3837b0d3e625c3478f0f1efa3a6c76c834f0366237c554848d152d2a36546868f191134be259920a99132ca40b886a30d3a4f8c008813b312254a4c428589026e2a340f8889b1d72335c7ad8f0f0d06097c7db8fbb25961e247b88f9f1f563ee45f5c4b724152a360088cd7151a03fc63a4a8d802204ecc428589165205c4351869d27c66244a948137112e226466b869f151a267463a8beb0dd23e3263acf5b088e3df25f5cbeb002204ecc488eb9172613bc2608ca51de251c4a714bebaa663d9a594c0110276624408484cf008e3ad4594805503465522594c0110276624475a8ea72a9205ac008813b3122335c75e868f02122e4c27784cf008e5c3c0d18e8500b206cc75d84b31dd1263634e86a328224f8c93e46938e5a1a7438f86a31e0262bc349496f820a3722376c1a925f51b3643992492bd5183e0d494da890363347cf42d58226519209dc0110902133409d860f05aa462c3c58e6d04f61b2e2258e6e85ab04ec240860f0f1645cc64482d500721ba40bc8011099a594c2c4869d0d4211f438f869f0f621e1c2b28831233a3e7c3468bc1185a2fe46198c2f10021d6439a87d70d5625c44b786cd1c661b2c11984b50b3d183e34e86a100221204266847d0ada0b540bc869d0d42004424084cd08fa13bc3e287b12ca616ac09d869f0d461bb48b98c75049a094c5f58b290c1e54349088fcd2a3e34bc2d8898c8c1f04ec240869d0d420044266847d05aa1ec463a8beb0d3e45747a486a3049a094c04682510dda45cc0bc84ef0f8a594c2d58047023611040ae809501ba02ec58e860e98eb1bb416a813b17d6504409d917305aa05e434e86a100221204266847d09de1f143d896530b561624023869f0d4600e46fa950d24223f347cf88732306492415080bb2c6a025404c8c75237e04f408e822b314d31d634e86a300f6014c1138fa48ddb0b5409d869d0d3e3dc463a805500b2155450c8a1313fe4f7474785bd0dda394473c4c759ee2) (q (ReplayFast.packedGroup 6 0x1a7435186830912292c12986cb151a1a4c05f8883113204dca158347112608a43c3927d319a4fd2349c25304ca099c13086931e611b2e38f8011027662445c9872b0a2a012473682650d95122631e81e9002204ecc488b9309de62142c48489151a39fc9658e788913004409d98910c7a1224451871f17261cac28a81e909de62142c4869f152e2a1c088942b0366226ca9088850b6658d49088e78950f004409d84cf150e3ebcc4a8edc950f4b2c76b93a51de5292e2408683002204ecc48863d09121c7c5c9872b0a2a07a40b8803b09de62142c48051090a21cc25b86cb151a02fc44188992856224c3c38efb1f864e9473b48939f8a3b849d28efc817f004409d98850b1262445c984ef03d21c7c395851509021b2c546868300921a743519635017e0a844448787306e621a444cefb1d425a5c7e146cb9d061e1c740463d890207a40248011027662142c484cf19ae2224c4a8c4d312e1b2c028959b11361a3c31e8f3e9113004466b888911361204024813b0d1e1a0c79f8ed91f6e013496598970c7b18f40f4817100760044c588fb911262faa444c48103d2004409d98850b121a3ca158ed88913004409d98850b1207a444b959b090262445c984ef149650ac2448cd70d9631343478ed88d9712043478ef48913120409d8e671cca1a0c9d28e7e890307a40b8803b0092004409d9891172613bcc4285890912335c8b98889163a120445b88b9149639b47a88e788903004409d98910912335c024917303d205c45c984ef310a16240f981a90902225c525813328561b2c08792fb1cc912060f481710022122466b804922e62c7444486e900761a7434f8a87319a5044240887318621bcc3778e4a963b1224008813b312235ec5c94a878022122466b86cb02760124444917303d205c401d989117261a7c6188565233a2a1c7988f5904ca014425b8872950f07a40248011027662445c984ef310a1624133844b074a3cf425b946e8d9701243658e6c911312240248889150e2aa63c38fe4950f222402492029113004409d98910912335c024917303d205c45c984ef310a162426787b90f8a0614c5f8e8111122a342428efb149622dc0f981a91f423a8497e96970be21872525d249112e61f405d489380921a7c3518253049a5042444c1e9002204ecc428589099e3ec4965989511251226392871f00921e4c00898b10a9607a40b8803b002204ecc428589099e1a7434f85a50e0a01ec129826f091246747cf8889113221dc52584b31eb65a247874a4b83d2004409d98850b123c34b448f589113152c0248011027662445c984ef127e22242b184b325e5222602492bc8c7b112c7ad454b809203fc07e8f3e89130124008813b31222e4c277851b091224fc2ad92bc89131c7c008813b31222e4c395851503d205c4c428589008e1c9444c854b0912153a2a5c8990e3e004409d989117261cac28a81e902e262142c480470e4a4b2c2a88489814246fc087813283d30124008813b31223abc0f498b1091107a6008813b0d3e07a4c48919d00922e4c392871f2fc107a6008813b31223aec0f480491d5e1c7c392844b1d6262c43c941e98092004409d98911d5e07a476198bf0913112c75841e9802204ecc488cd71cc600e402880491d5e03f45c984ef0e4a1cb434f8265096e152c75898cd09123ab408386c9060e3a14b1a82dd110621fc683887724aa07a4b8f454b8092004409d98912a3112260248011027662447578cd71cc6133c023872d0e3e1a7c0c291791d5a1b242448e8500a648e480b82731d560a9c5bb4489802204ecc4884cf030a011c8bc8ead0d92398c0248eaf172613bc392872d0d3e033cb1a82dd060e220c54388cd012651cc13981f51d550126008813b31222e4c26780470e561c7c2448515021a1e2c2a58ec311123aec024826704b63ac4aec8eac8093152c008813b3122012475881770912398c07b80390e3e2e4c39585150f163b0c08684ef2b7a220c22196352bd63adc7428dc91d5101262448011027662442a58e6301ee00e4267871f17261cac28a878b1d86043427780472e1e068c742805500920164b1a8ea71d76220c0b5943e8a97152c008813b0e3e62445c9872b091214543c587c70d3e1ec431e80f701e23a047308ddb18e65c3c73c8e6b1a9e0de473786c91cd20d346a5463d82e2004409d84cf0e3e62445c9872b091214543c5810d310a1624023863d1106226409b942b068e45b452593f51dbe01540d14a4b802204ecc4285890c7a220c44c888902e204dc1a3916d31222e4c01d871f0e56122428a878d1f663c5c13095bc9113004409d871f31222e4c39584891af6145231ec71f002204ecc488b930e56122428a869f1496222431e8d571cf118f652588890c7a05c4008813b099e1c7cc488b930e56122428a878b09de62142c48047151a58d405d8095000a002ca328a972bd22aa402a9895237e048c7794aa98d3e39dc6ed8e86952f04ec008869f1552376c54b8ef295533a649658e9e952f1a7c6ed96971f5d292e008813b0e3e62445c9872b091214543c584ef310a16240238e81151a58d477d8ea100a65a5caa288939f8657a476f488980a205c401d871f002204ecc488b930e56122428a810d09de62142c484cf008e12dc31e8d5510e6519444b800b026e02ec1a38e6522da015473481a32d12) (ReplayFast.packedGroup 6 0x46fc6408f7d01da1f1439687c71dea0f6c096848111fe3e5a240c279014201043dc87c50d3e1a8417980e31d2e076cafd9171030617aa034c0ff03d2004435180490d3a4f8c787846b0d523ee47858c731e4e07d40298041014246fc0878c8100d203b43dc872d0f8e22fc462889b09023b642448f9705e61e24ac080e301ce48c41ed849889033df4020854a88d703fc35180490d3a4f8c0f48f0f1e1631cc79381f500a6010405091bf021e32047be806908d63e5c24088bf118a226c2448ed90a9711047818ebc891301a403580ed071251aa240c1f500d60844150948e88d70124235827701fe1a8c34e93e303d23c3c7858c731e4e07d40298041014246fc087806900d603b43e287c705e619a49eb958101c63a5c76c812d054206a40ed919504223edc26488bf1f6a22842dd815088d707a407f80491e16320463a41e981e207a4024878d1d450a560fa806d00d62344463896b047e558c1cc86f8817f01a403680be83d307a4120c5390c7907a638f804903d25c443d891350022118c0298aad0f8a16bcb4b8c4d0312010405091bf021e31cc3c586a30d3a4f8c07880690f721a7c2f882410a360a542358ea71d823aac7568ebb0d521b242df8e3488d701a403680110d3a165c0998895113624a449184811c16387c319846a8903004423198c92b06624a14acedf1e2a22247618f891f6206dc2df834f11bd090602480a101da039c190968e83d3014c02080a1237e0124639878b0d461a749f1805b01da1ee43e3869f03d2090490980e705b20bcc4d784810c7a1224a7c854b2f4a3bfc7868f09052a1b247104489821e004434f8ec71d923b2c76b93dd03ea1144a398bdb0912232a31ec69f0d42597a2a5c01109021aa405080ed0482039c024921300a601048df8c730f721a7434f844129f2056cbd280d1052a152c7608ead0c7a3aea2a5c0a124261ee407680e72f4a0a5400886a90352014c02091bf021e31cc34e869f0a960d3c6408f851e3e3de431ecded0d9239022a5c06900d61a740988895113622b4462956304263b94795800d1bda064a240c0490f161202120c0490f160904240c78d1f8d090635180490d3a4f8c3c580a100a601048df810f03d2146c29d8539090203b42a581b10481152e63980110f721c9439687c70d3e3b947718ec71de6560c0fa86690d9224c442d83dd1dde2f6c4688295084a51ca120c6a300921a749f1878b0142014c02091bf021e07a428d853b0a7212043e387b918e601ac076801108c61c94396869f0c7a19a442d83dd0a960a5407182d90d26624c35498c92b063c24364893117b6234421082408d271a74633864b18dd19a60ea82f301c518f6008869d0d3e3b249ee86a90c4639022a5c0e10092146c29d85390f8e1ee4392872d10b60f7414a854b0f1a3eca2a5c053008202848df810f009231cc351869d27c6016c2a5878d1e5d152e00884510d3e1b24ac18bdb12561224784842508423372244c011007e1a7434f81f50d52218c0c78e4089031f1c0248c7300b603b4008803f0e5a1a7434f8f2b1e263be476e8faf1f8607d424084510d521b24ac18c711c8224ac0ea886307ba063c6e04481835206bc07182f31f3507a60f481a9035606dc932853b1df107a602480a100a601048df80c50d461a749f1810f18e601a403680ed002207a4073851b0a7614e42408f2b1e4a11442df80bf817e0542240c7c50f8e052c096810f009201a407684812a42053c62883852c5209dc7b185bf1eb11206024806d00d622a445188a7118e22bc496848109123ebc7868f790c4607d40ca83e307c2083a244c01108a2123cac185bf0f163f0a240c0111df25734779441388a2123a0f4c0490142014c02091bf0f8a1f1c0a5812d05e607a4087804918e6014c03480ed2a42053c2d980d108260e241c28f951eaa55d413b818124723e62209c10f1e423c941c195751e363ca413b962883d3012417982d9014203140298c730d461a749f1806b115223440f484131e4210fc78f44138d461a749f1804100d603b41c483851e123d540fa82770f16060411e80931f3a131c3648f9483d323440f4843f1e1258bc79041e99e3e58bc783413b919e053a05fc8a7125a123a024c0fd163245cc07f8f3f009204ec0298041014246fc0878069002202fc2cb8eaf155a3b9c0f4851b0a7614e47a18f3d0d06188c2df866902a107a607e80ff1e7e004405f85911e82134c2cb8eaf22e62c640298aad01da012405087250e5a1a7c350926501ce129c0f48f4303b63ce418298cd08863cc20f4cf3d0f8a3b9c0a587b90c8a1a0c31185bf0be2389205fc0fd22e62c6402980ff1e7e010405091bf0022118c3e287b1017e16bc556813d1dce55f40f4967d1e8507a602080a101da1a7429d926501ce076c67c987b2db104ee0d481b724ca14ec7a140bf81fa2c648b980ff1e7e01240f881eb18b2014c02080a1237e02fc79c81cf03b63b9c7a18623180902fe2218f351e6202fcc638eae817f052c3e287c7025e549c096840903322f42024c053008202848df801108c61f143d884131d9a04bc62694f91dce3d0c0d880492b36225445685af0c46315c0ca81d51ad2102479c404980a6010405091bf0826165c008c011009202fc8b98cd70a9502fe008813b312218f438f8b930e56145424081e902e2012427798850b12))) (q (ReplayFast.packedGroup 6 0x5bba3ecc8ff14921f640408043008e02145258a3d0c5a290247fc7e50fb202040218047010a23fc51e97a3086a18742d687bb132123fe3f286930fb2010c0238a87148e291447f86950fa228d4519857d0b5d28ce5208a3b0bf615dcbd88a32950f02040218047010a292a524c7d90102010c02380851492292ebd1861d0b5128fe51b8aab072e2b0a51bc39f074a2a3a504c043008e1f9c2b389af8f9216ba4c5c3e5285d23fe3b9808100fe010c00c80470106021414b84310b5223fc8e893850c3a19b42e680e52e2a0c243c486df22b123fe0218047117f1eb43dd85ae8fb307b4504453f8a7e1f6445f48dfa06a165c86f48cb874a40ca44ec0e12d165b2a3ecc53f0fb2006c00c81a48fb314fc040801f010a1f6444e8afb0c3e2bcc4658a392f4610d4a248af1245619cc2fd8af90952237c571489d913a30c40a6889d8102021430f889c91bf1234888489d913a17fc040808311be2acc1d8839f21d9237e1458629157522763148b148fb314fc44e88df15a625d442e8a6b16721f644718ac291bf14fc44e885d30d218dc562828b15a9233e568869315a9227644e84351472232e0f68af2913b2b2c16c8ab915f60204021804501061fdc1cf833308120ec4841902d20da217457f83e529b21f3c980817511c623dc4d19415071a227412a8c828a7f232c29f93b710ba233a29fc431052e237c42e853e919f23fc29fc9750a7e4e148f787bd19fe101229fc2970862237c3b9801b003200740418085108e233c1868309049a541c3c1878920de1b7c29f9775033d23fe218829712ea0f62334c3f90cd1237e3b9808100fe020c042922b10b24564467830c91ab1cd439e8a66919f006c9df48cb96064d0c59d48bf958e2c0c59d828b15ad224e3e89308855f1a544c588d5055d1b2e3658b110caa2b92444cadd0c962b6a406cab11542192c54e46cb8c96197c57446938fc63212334c28d0ea254d2333c3e12fd918f602b80530e621c9c18645f78bee198c3338ae68bef28dc32f8a3e828b0244047846508ce1624352948b0289131626293c68b63039c016802b015602b48c89779094d12660cc83432e1111ae9e587e72b6909062cd85a30f9507a6c368c0681a32f5c2358be10a962f5c0688bdf0fca0edc5e840d189322f3c5eb846b1052034412086e90c722f3442f871881a311ac5f08bdd01a22f4c24c8bcf242a2f6c68d81e917b109062358be117ba1fc43f38b9d0f9a27144b682411025152e3258bd481a32f742358be10fce2e743e6854b17b21a542d88bdf0fca03445e845b188d607a45f0454b97ae1f8c3f48bdf0c6e2f4224ccbdd09322f5c2358be10caa1f9c5ce87cd0fe25d444e2896d0482205224ccbdd17ae608c5e887e509132f7c240c62d17a911ae2358bd117ba1f945ef87cd0fce2e741f787e917b21cd441589b712da1204b618bb489032f5c2358bd117ba12042fd8bd30fca2f7c3f38b9d074a1fa45ec87cd07de1cd441589b712da4bdc5ed88f90eca1eb4374880d0dc208bc2448b492d6e2ed42039282891307b45eb448188d62f443f28bdf17ba1f9c5ce87e917b21f341f78735105626dc4b6937f176911ae5eb83b78c522f52120c3991769034640e857301a107a63f38b9d07de1fc41d287cd0f5a59949508bdb136e23e44b688130dd249cc1179859176903462fb97b5176901a6c5f8aa880b71654a9340498e561c7c28b401780da03b400880f701e20124034951d1cc21e2c6398e811cd6090473c84510d92005c732805b1cce04540d580d10926515ca9040d1848239e400884630e5616fc2de8e7f1cfa14ec269955a80b700441208e7908a216c4b4b8e631cfe06dc2df960d134d005e07b8069009254743c58e8101e239846398e6b048239e4364805b00a6551400b405b80221a7434f804501a22caa00bc06901ee01240788e6118e639aca8e878b1d02090473c86c900a600443dc87c50e5a1f1c34e869f1cce005c021817b00b639cc1ed8bdb076e39d417981d52b925a8c2f38e7f247206c41388c7101a31aa4734405b802e010c220806901ee01240788e6118e639aca8e878b1d02090473c86c900221a7434f98811cd21aa402d81d503d631c202dce670f721c9439687c70d3a1a7c73a83dd035e2f6c63881d701ba216c6548d08802f03dc0348e67009203c47308c731cd654743c58e81048239e436480ed00221ee4392872d0f8e1a7434f80d1310239a435480170cd239d41ee81af17b631c40eb885b1b86360200bc06901ee01240788e6118e639ac73481f5002254743c58e810d52398c08982411cf21b24228805b00da00fc34e869f005202540f48e75035e005c4338c71126622cc0eb95830926064c32c8e7e83d300443c58e811cd21aa473187c70d3a1ec417981d52d464bec73f8e6f06f206c41a68c4e81a3399c6398e6b0f163a0439687c70f6239cc1ed80d1005207a473a82f303aa5a8c97d8e7f1a9e0dd4a9481b1168907a634f83b7035e2f6c5a486c901be18f473c40d198e639ac3c58e8100a61a7c3348e75076e06bc4f78bdb169246fc364815b01a239e2034c04901fe03b40f48f0b1902014c0508c731efa3c9c034848108d619a421f8f9689031a8c34e93e31e1e2ab475e953b05425a3a235c0ff03d23b6402480110d461a749f18f0f08d61aa47dc8f0b18e63c9c02980410142) (q (ReplayFast.packedGroup 6 0x1cec2c789750d821b1444483e5281522263a3888907be54d414883ef152122262c786c50d821d7c4ba83e90e764c7c406c7f10ffa2b0a362c7d70fb626d2360c3e9066a14fe3198a8087d3163c19a853f11121b143608a7b1526296420c8ad914762b7c39a833514f61d7c020804507d22b2414882d107de0c3c6f78ab48d832034360897588321e9e19a89da8d831b1419a8045008e25d439a89fb14fe2bd436087a70dd22be48ec89c712fa4a8c55c49fb9476283a4bac975154218b454e4975808201143ed89fb12ea270c435882b07be5d5c9ea49fb8fe227ea444c53f008a011c3629459101a5bbc1ef83f511121c34383873515a253245604889866a222451b828713b5203652f862d14c51b2e14398448a7f163c406853f14761f9c39e83350086011451e914106760f7c2b383950d9629ec56f831108324a3a365c3350082011c9b086cb13b61d7cb1189fa947b222439e83eb050628dec238a368f3710943cd4a37866a01040238a7b25264d843cd875d14f9280e5418a7914ee1f5c8e04889959e18b4566453f8fce2b6429f8af50fae0cd453f83f1062210644df928f15960e5419d8566901b163c19a880d14fe2a643af83f3062237bc55c480d90760cd451d888914ea2a943af83f108322034bcd92a0911328ec19a87db07e622245419329041a26dc4778e3b14ed222689d89b12246477c44449fb947a2bea444c3f30e7a0cd44fd8ae114f61d7c444962293f744ec4d891230082011c9b08a3d156e1b2cba849b5953228ec55249878e821e9a4bac3350082011cbee91b714f61d749b08a7c8f4f01140238c688e3708e4c2c46c58e8a1d1c52c458f8c62280a2c6c32f1465162e2ea86168a7f0114023874b0d890f068928842875f01346aa43358a7e1c6c1d78a1d0f9e163c19a83c1157204645658737153244ec1f9820d07320cbc3d343c187820ebc3188aba8783163c1d7808100fe020c04283c130ce1cdc50e853f023227ba1e0ca1d073e287419a83af0a7e4a844db896d103a1fc42c7869507821f3c40a858b13320cb42c685670c622a722c6c08101060ec22c5c0810086011c041858d0b160ec481743c1a2760fcc1cc832f07811b4657a8ac105162b42334c7410d810cd629f83af143a163c3e79329137a21bc4db896d11f20fc439e87f105b200dc334839f082a5b0c9bf8a4923b6130c0bc826506321bdc19a8987009a01ca334c045008e2b043a086c128b21ba451b88128b1f25d44da43af943a163c3688669075e26d638d8a5b14be2276314986c8da31c6c1d786d1113a26d44ba8a56936b14fc08c97d5157122764ba8a508da3163c1d7853f2dde0fdc1fd8a8714ad163e1d7897514dd0ebe29f83af16721c6c57f82a10b1e2b54bea88ff155d163e1d7858f0e6e2aba2c7c3af16721c6c57f82a10102020c1a383ed076610141d287d30a7e207402180471e9e432c8158ac50b2a163cbda43af875e227450e808301021b441a383b3041a1c6c0218045008e0e9484290210b2e27ea368c6950e3614fc3688afb15561f74b7783f707be2b4c1418b150aea2b0c3fe914e8da31c6c4da96ef15321b4454949b58a7e26d454983f71592046455a49b58e3626d45208a4b0da314fc3f88041008e2a3c20a9361152a1d748db86d11389292e1fb89ee94832a641fb8aca936b0f7c1508283303e1c6c29f8cff02320104023832d081e0eec910936113962adc46a9868913b1a4c50743af944a0ebc31a986c875f1a4c38d853f01020104022804701062bec57a8ab902322b2c39b8a99075e0e644ba8a5b041a3f2c27e90848f33103c685471b8e361e644f9471b8e36280a3ecc399065e0d4239bc33b19fd1c6e52587370fb21f4429f87f10d2a1e6440e8019003e13743158aa90be6227436584ed15d21d74ba88633138e271459287690e861c6c4b6882304fe204439986eb0d3e2c8244ec081010a292c3ec862b155218742be85f30e6e1f4429f87f1156220444d489a124d225f489186ad0c662c943f2889d16421a7c4048abd12ea04645318acf041a4cf4550489d8a7e48548ec96cf136a19143318407090a08bc44e8a4095631ba4375939b16412aa602180470b512a5e3f292b4950f046452a47d98f3230c457087d90c722ce2525ca4b14762c6a525ca3b0f322b7c31c87d91661292620a839f0899235632a97508f3314fc41d87d910be1f64022913d0102011c0418a49147a1e645988ac5076249c23ccc53f147a1fc4022913d0082011c3e7879916361cd44ba9361150e298c574865f0eba0fc4b1147998a7e28f43e787f1008a44f4525862d12ea2a1c46a8a6715da0fc432a8798950f1cd429f89750d962b9452f83f10f331d743cc4a4b8082011c9b04a3d8fb228f2524c53f0fb225d451e8041008e4d843ec8045227a292446a8a4b15d2298c3ae8a470fce2a8436583f32c45292e022913d0fb20104023936114921f3c3f88043149620442f985a89497010402393611342448c31686cb2ea22b92524c7f10086011c5928b3114de2bbc3e886552ea2271c4e2926912da4d5c4089237155e17cc58787e7256928f66188b390c5a2c523ecc0810086011c04287e5147914fe29f87d914921f9459e8b170c5a2c9a524c53f148f02040218047010a28f62d4948d0b5d28ee02280470fd228d63a086c494671a5492d48ff8806) (ReplayFast.packedGroup 6 0x1d54275824723ba4b1c0ad85f08cd35184659851105a21ae4b48463b81ee57aa29fc17f0b961872279c1830b3611aa19ac581033d0b3600c87c3245a47e2158c32f073213d2125c44b271d03660839430817312ec232408581520692041c1cb25f9020601e93b880ff05bc0a84047859a0b4c0fd8228808b112480082dd2129010e00c8055249d010607a852101b100de2ea8a9b006212a200fc3832a79007601f84f909724c3200dd295243644ba00cc3350036006400e89ee8033007434980190102011c04183e50816007c9a5803719fe0ec41968393244226f49508a090da100de00f804700324d2c59686932dbe2b0a00fc01d00320ac447f401d8e6e00664f082b100320cd4040807f010602141d9801d15162cf459d83a507de0104374801f166a13cc9508a7113621d1c8a389ad15ae00dc187978b251d010600c8b3b074a010c59989870082007a021c2b100322cf41f787db254226dc4b696c3158d010600c82b10086011c04180850e0a28ec581885f11bd00de0208045253d007e02280470cd10076041808107661a4c50e83ef0fb6020c04283a5003a1a9439a92a1137226dc93488ef12da007c374870510264d5cb7886ab10321e943fa820b09760d4c2ca824b0f121e1c0ba80370172010401b8fcf1fae03f434889cf0b3d02e607b863b000a001c05c93b32da1092e02080371fb64caca33863b20b601444e685e121c9007e1d2801d07de4a844db896d25ee1b1450b401d808a011c29f86690a7e0e941f78765066a020400e801f0106021458d86c10d8a092c59587f30dc212a430e8b090bf6426487546e1866a2a0cbba8ad11582102c72746c18dc22c6a29fc08100fe020c04286c10a7e28ec58f46c1866a18dc3608a83147629fa360c6e90c6e020404286c10c3a1dac02180470b522bd2360c6e90c6e1d9436097750e761dae51d898715724a1c57c473b95a22b044d693411c091b0631b86c1130e1b860f68a448d83020c0428705147607b451c469385622892279c335008a0a84188820d314641e2155d0b31fa60aac83f42b1856223c442e84f2856313cc42e82b08a7f61a459142b18a7e0fdc2798335003a007c04282b10ed62014995922b0d824db2158c2b10d26020c04287048d97102455342b18a7e0cd41fd98a3056213ca362c335003a020c12489608b1f20c43a883fc8a7f14fc2798335003a007c042858f0ed620149b6885d13222744360c437246219c4252458f8a7e020c04083b307be13cc3498829010a1c143a1885d0eca1e441878a3f0d82163c4678ad315222acc5ed86eb250d163e51f858f2d0e2a3a360c0850d26020c382833515062a2454286eb21e1163e204926d2529159e143983a8a7f13cc42e808301020ecc19a83f931460214349853f0e0a28fc8788041008a159c4eb8fdb054e422a2b3c045008e42a483c86a9141d14fe0418335003a09241fc98a301020ecc2798693003e1dac402932b26da1b8437487430f2a56ac02180470b520cd451f970714fe2bd454c88d914b513d63ef938689e7006451643e9847246aa159c7ad29490ac63a187650f210abe3f3914080eb0cc4906401980ea1e9c00c8311055e28743f88da5139621bc1588aaf2dde0f7c5248ac485631a4c50782af010201fc041808505620f7cb7789e485631e9c20c8075143a1fc46d289c70d2a1ce4898874305020c4446d82b109b20104023851709ea27ca157c07505420cd4c5187a706221064140875f0032207402283ed2e5a0acc3fc8b3910461a4c3a18b2d166e1ce4438820d0d3e1d8c1578ad320f641f426c83c50e650ace3d380752e5a00646d289c711b65b8c59c8693165901d63d3801900ea0acc3a183e909e654d414889ee89e701d400c87a705665bbc021804714a229ac3f88da5138a25b489585f314c6608c2fd8a5b152e29721f4c9d700ea5d54b7789e1061e1e9c03a96ef147e5a1a159ca6f16725d543a3830f2a6a5bbc1488aaf316e2b5203ac0750032289203ac3df0102021403a89d707f20acc4168a470c3e0fa404180810766010c0238ad31522232c56542b387f20f7c3d382b3061e0fa45698a910fe20e9420c91252fb90ace3a192750dd20acc1f4c9e10f4e0cc4406920c85671e9c00c8ad3119e2a443f887d1074a5cd4409407587be1e9c3af83fb07ee295c14394c914a9006e040807f01060214a67401987d21cec2c783350d820064362801b0d4a28ec4da8afb14fe296c1f987f10ebe4c7c2148ab880371e9c36089d70032163c00d89b5227626c489191df1581006e040807f01060214c3382810ebe0fa440e808100fe020c04292a112be26e4934801b09e644cc4f2401ba54226c489191df1372236c1f482810e760acc1068a8e80331b041f484ef066a006429f801b1406293200dc6c107d213bc00c853f0e761d7c00d8a6715a20a041f5879a80371b041f484ef003214fc39d87d70036295c1f292a480371f5c4df89ee803301d400d8019003e28ec3f5453f87d20cd429f8a0f08321d7c19d8567072a1f9c021804522820f7c41383e90e76163c3eb8cd9251e4c7c18887fb14b629a4a7b8a5c8d83010c02286c10fce1b2c1fa91408d971b04023934b07d21cec19a88890d9629e4568875f08321f5c98f87fd15651b2e023934b07d21cec19a92930d962a0c4828a7691130f7cb7746c187d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb363e382cc918b1f9caa048858c5658d210bc053155d0856004889b110a231410b821500d6396a306c115097e3914c11860c989f1ed43e485a6989b099c01d81732b792f8e35c96732b212e4e08584cd2be12a360bc925088ff11fc23e858909de2a3259ec6b926921f2c2be8ae0967712e464f855c9673041c029818510e12cde4998886966b0bbc96742b783f20bc402b84d10d72463c15b8a792b59057e091815e96670444acf49b586620f843ed89b4966305ac0bc85c2965b200c5e5420184020932595c71f10612ca6047814115c52a7e54f8c14964f2c9c325865119712c9e665864719852c960178140964707740f080e10ce92c860828092963f2f5c0c58c20963b1ae4a564b1b80ae09bc0494b19a232445a214c429170525de27a897722652c5e58b86570ca619347164b17962e31b43238c62962f19443258c5e962b1a2434391149627455c1024b118ffa0e32332cde90cc92c3e82281b31fe92c26048808d0c2d19963328de11c7d2c1e17d91cd0e652c0e3f3833b07ee595a57fc7f12ecd2bee19e822691fb15d447e4af986620f841dd4af584ca167a579c7cb0b4e2bc6231801095df0d0c0cc83d68fa71f4cc31439987321fdc40a4aeda31e2b948ae4aeb84ea09ec1bc4ae9866228ca573c6510c9638aa572c6fb2c052b8e67a85aa95c3134422c847e95bf0a34a6a4add86ea0cf41244adb8a1211ea56cc10b05762b5eaca962c95ab00e407c920a95a71a340bc96008c1b05bc3068e1900fd2b4607d95ea959f1fc4325883c959b0f6ca3b87c706862a92565c115037e064a09dc03b02e203f4434400d84ae513c44680d50016003409d4ac983061684af74ac7822a16ecb054ac584e20dd2294c9c91296489424685289587131c29c966e9393192c4e48985275a2f1a1f3cb79175e0f9c5ee4ac1aeee222a55fc8230ec61d0c3994abdab2a032255dc6d722b92ae602981031bfd2ade272846092f700c4019846114ee050a065c0cb019a00a49ce45c59c6625ec8de4387870e171255ac74d05220fd4b9f822327065cca0e0c11503820642559c2df0af12ac61c293c48883093c12880910066129a00cc01908812abe00c92389557006467c4aa9803246ea553c0192c4d245e00c8916954b0064802428980320a22551c0192f812a8600c9810953b0064b8d4a9980325baa54bc0192cc52a5600c9674834700640d14a938032454a548c01926692a3e00c8e54951700648a24a8980324dea543c01927512a1600c92c6950700648e24a8180324b2253fc019238529f600c922c94f700648ee4a798032472253bc01923c529d600c917894e300648bf4a6f803245c201ac0190069024e00c809294d705bc7d14a6997060c445b44a679fba0a9c8484a638eca5e6252fccdf085210946af4a5d8f8a2a8c0084a5b9c0a27ee4fd89a094b32094bdb4a5780321f0c1a183410522401252ac01909a6488a528c1b9249929360b6814e8443024428495890442120a372c7630dc9273e02889ce817b097405e446b830611aa33fc0f70cfd257e40d895e945b00f4c1047ed8fa21fb24efc7f713bd1f063b38a2c89d719bc27544f38f8213ca303c8270c0d116e393845a81b7138c06d4a038fc6280a004c1690011292e089953e8e77041c39d44138962104a523c3f130d500de26480368af303c4b4244e18af21382522c6a13061160e2c1980c948703bcb8f4a418fce4d4251fc7e726790dd63f3837486f71f9c1bd43778fce0dda51ec7e728491ebe3d787b10f661eb42d195a094771d148a84a398faa5ed2481c4b7120528deb3c91a4945b138cbc94a258e8a5fe250ec801243d285eb29917a941f2024a704a0986624c82501cd23274d27ee3ea94a893ef1f549cb49f389aa49e24f7c03f2b4d27863f3949e91a7096c469401dab1e1a2492b877480130444098400589f2002444180bb000a003c00e46438c861624a2e49db8d6e1b6496646b78fce1ada4ebc2c12d1d273e07f8d2e939b13e431d43578886434a18bc74d0fd211e489e820704360d5c18b89bf803211e42c091e32392030c28b49b58ff65ae24c3c74f22f917de5028a0d0bee18ac4fb45f7a41e17da3d1c597022205a4a3a45f78cf628c42fb898714862c4c57584df136a47b44e289c312da472c3d1805900aa06cc832852120cd1e8e5898a4300b2015c02980551ff63fb40d586270f3a1e8c2bb8b070bd217cc6189363157d26d60298055037206d47f6498783da274a4bac4d108f21c12482c719255209e42b287450ece138cba6850f0212118c00891d529260caa2a1c5490a861cca1bcc7e706f123fe04d80f10362225444b9255115a22dc2af81930c921dd246fc5d126bd23669298014919f233cc118c310bea3182467cc5918aa17ec62d48cb82f23542294c75d0caa15dc26f85c10d1614a2444c6ff234103a68e680e901ca15bc05587692cd521c600c955e90332804610480d8b7e578205ec2a7017a003410842418306090423546cd80721b323fcc0f116511fae0788f228faf0fbc1f88b628f4f114425884688f4b0604987479b897200fc07f817710e51dd60dd81f28ed700e407788688eab586c2d4473b8a72039239bc3a5026d1b862d0818324091b4629786ae8d8b151493246c1904e0ceca7b4693891a32f22f8c0e10eea10bc98344eb80321dd440484a30dce) (ReplayFast.packedGroup 6 0x2b2a6c4ceb922bd34565738e488f871f0c3e38e8494571fa49c049ed9456279c08c89ec94bf0be48c3441d94be34546e3841d1b11345652f8d149c83372c5184df79c8242b422290d899734994a9b95cf2afa138c6fb431fad66077a18ec31f063a024a54fc05503be274a4d2c9a5186a32e460f49a5953e32e44d24ee7977e04645ea4ee5a842094419e83749dc70dcc1164ee18a2e1cc41028a789dbb06ec0db8fee9db722fc30a4ed9a81e077a76bc0f701752c1e58391649dab0f1c68343af81f203ec85f4173875e05cc82d4ecd9d9a06141bb4ecd86ee4bfc1bd458f8b1e1f94200458f8b1e1002765c4d30a213b2613b92b09c7f0d8c13a942886930d2471f4ec7a09e06d485b4df590a237d2762d2670d01161e22e85869d83066c1a080349d7f2d6c5a78b4705162d2275ed38916ce0fc45ef4ebb83fe092275cc753057a1cca364c6c9218d0d2e22190ae86930d2c8128349203d1b2684986c921753ade56f942105a13ad61c4838521b50e06831904d0702416a758c3972d0d0bce17992269a0f341c9608447215d3abe2d18e849d5b1a3cb0c4b4b96962d4a755d0290b2e42e2754c2c52e613a867508ff70366411a753d7fd218d3a8e016802b2bae5b1a750c1ad03563fba58acb1520d53a7e93f91ac9d3b0f642014b5d96ba2d4a74dc6373051353e1e4829d0536353a74cc4e324dd3a5ea108378801b05b400640c981460322059c4e701653a56a2183769d23457410083789d1b05ac6e04e8b853a039a634c71f0e56143a1b9c37306ed1f5e3eb8b7b07da2ec2633ca7918ce38b257dd48915de31a21b9cafb06e51a065008681184139ae41281291cd65d8a744ca9506ed0d2e71f834f069641e2006c38500193a1e0c194169d0b09041b08e509cfb09e45334b4b8c562d2a73ccb4b16a618ac5aa4e7796a62d545aec62d16b939d60518334858f0ae416387329cd710cc0cf4e69814604740d24e63812656ec95691e10349396e38e97ee9cab13242554e5183064ba2727c0ad01d53916ae881e49c83112c22190b49c7f41ec853834d204d0b2e16596329c6b1c84bbe4e2d806a29dc2304e258c5a18e46ec4e219c4a388481b834d211938ae0bf95d082e705cca324e259c420d2c1a4902285ab05c416a4e21a10e40c41a790cc9c3f05ac4f74e198e924d1a6fac3d10f9537b680e8c309bd3132493c4a5d8f6229726f0cde121aa417c1c2909e9bc3378482a8381209537861c18389212d26be3da89ae9bbf1a0c7db4ddb8e46600a580d49716020df26e4c1bb1fcd15462a8854d09d212a26c0c04d1b01370e474877325e119fe0db867e9b8300fc43b888309fa56c4007930c8d5300f435484bd26ed3606028804f209135ee27b8dde9ad303fcb0b4d5f80ae09ac0494d57abbe157c7e44b199ffe06cc8274b158356413a528ca51201e06cc83145ed962a2c622f3c5e70bd9355682181b520ed2c8604b958e952f12e42344a6780a62c824e6d06b1fa6273485c41b994ce2a5c0dc81b51fcd2b8e2d78ae32d02024a692c1c31a49354653d91489a9f29dc2d7812d18cd352e0298103012534c634690bc9a5f09c413b83789a471a3c85f4d099ffe40a43fc906a9a0f0c3c22492c099ff1424ac84cf99012457267ac1ad2bbd054e088815294d701345354beb80a22faa66fc2fd284133760e591e499b317840b24cd78c5a30aa661c74520ad32e63288647185532de30e861f0b661624654c9a7278650aa64fc4c92c2132260bf861c990b16cc290958b28f6104a2abc0fb10d221dc92a88832bbe155c05d4c838b4254aa640c7e706c61f2a63ad09b04ae42ba639d4450f4d31c6b98915f0e965652637c2672f0d179e0e685e698db09ac1244c69a6de00d21d0c8090bd90e3e1d0838f02de205262fd3e1173a0f8c5b14a97a07e06cc7f94a67835e06b40d58fea801b0b740064817835a06ac0d88fec89b72d140f68ba8837f06fca93442b9ffe148485d42ab84be098c83f400589720012152c2ab054a299a1afcdd306be1ed4a58435f86be108c19e833f06760cb442e88171b9610ac5b28bc1178e0a0c1f187f1077648844e588d523b221045dc8bc50c8a194453d932f177910ae19d835f102e372c19e833f065a02743fe8b7918620f8c94284db300a48349108bef0eba2e544e58a7917fa48a421585650c8a47d45ad49a58c96304a40bcbcb0a97027462244db8676372c1af842305060f8c39f92852992136c910875717fa272c61e8a9724521914328932f18350d7e19d8c5f17be1d0c3da94a5226a2f841af833b176a2f7462f8bdf073e2f5c3fb84230f921ef4196854b138e27144be88f912da277c1c6814b045e205c2f985fb17a617b424289a517b21f4497b96c323a62f6a4d2c743122246d45ed86e91349205e1cf87f726fe205c3e886e9236a2f6262fc33b18be2f5a633c46d0069152e3fe97dd130a10ac5c186511692152c5e94c5f867612022a5d7a30a962f82211c33b08462ed43de8407082a2f844c88bd517ae18b45ef44238846317c2048c63978231863168bbe88471ef421184071321317e2048bc8970b1d64a534b438c562e12211c409081e2f2a20fcb430846107c5c04b43968610745a34c5b86ba45d262cc80513210fae1f582830e7a5b6c1dd4c578bf628e262acaab0c0d314653c91b8955f53943b887b923a9)) (q (ReplayFast.packedGroup 6 0x32bc22490c089130fb45d183498c522e9a0a4c2912dce2b64169404585761aec3878743106e1e843ee87b510f219d42448a250d1a1d0ca7d8837076a21e4467883928ee5e140ed822b075601140a483590d1e3cd42da8e210f1a0d22022c08d2e8a5ac41ac8045157a42c2467c1d31e6a2b34b7083ed2f711f7658b8679119d1bf620c841716bd1aee15d8d9f190e1aec6da86291b411aee3008c870fba1aec3148d948d77321c3ee86bb10f2332c3148c951a42366c6ce820d07da17ec1d2908f0dfa433a665d84d0f9a18a46ce85fb170e35623eec6bb10f236bc6d18d970fba17d46d88b871ab5321e6438ccb199f18a46084ccb9c26333c1f083e31a92374c6654ccf9e4a19d471e86350aca3772643c879190e1d3c89a87ad0f9a1f9c6678d270c52359a693c40f1392252c32587fb0aee21044e289c312da34ac3148d391a7a32f491b84850dd21bacb228d3a999f34fc20787fb0ca221044e289c312da333c2b98d2b1a8e350c91b91e70dd63512667cd352ebe383a643cdcf0c0221e46438ccf0c5637346ea87dd1a51333e207864b0ff615dc3158841138a270c4838d2d15d2349a643cccf190e389a667c40f0ff6194442089c3120e381c643cccf190d373ec268dd30f9a321c3158d299b9e37346eb97d51a51373e325840f0ff615dc42089c31a4e34ae19883e12f99349e3148d26990f34ac6438d3f9c0234fcbea8e28990f103c3fd8651108227144b68dcf06620f84baf8c871c1d373e31a8d349a57373c6ec97d51a55367e38782ba95d320845744d2d9b3e34b2703cd431b3f5abc5ba4d679c0e02746b348cf83da233c87f84491c72199264ecc9d2ebd32d665a83e31b3d0fae20789b31386241c43583ea83f745740fd8303053d199634186649e4b1a0c79e4e538ada15ac0494a53811e294a2fec7790bf938f6346868f21f52b36346868f21e643ec222878d21612af622390aa920b1a0ca2a46658d1a1a3c88944898cf2122433a45fd8f02042c55e4489904e0a443a38775159a074c99f42bb89120aec34085fd0cca1a0442f8c31120a3c92332c827052259b4332867510be440a15dc5fd09121a04b3f8c33104e0fc41f78b73184230d45d48c15134a1fec15d973f0aee2fe40c484df257e5db22fece53091217f442f868328aa19e431683f107de2dc46ed8ba69c731e348604ddbae7e074c99b45fd90be17f424494550cea24143404d1589b2189a15dc747198659b4ba6846d08e60aec1498ae7952a38f41bd45fd95ce345471c44898bfa12242fe8ddb1ca53cf634690fe9a2b191c68a4e3d827a04fc01a83292661376e2fe8e3d183a1a0c623898b2cfe1fec2078841138a25b434093891bb644fc2fd8c390fa253c2729c85f1c6138f62fe862d17aa217c1f28e318d1a44026a6c713136117f642f97db2202217c61889a5220619e40d486750d0213bc28d8179182a17f4931856521f926d61f28bd685cb30c417289b51c6236f46a68e3d1ca61fd42bb87d50662103cbe949b5982a2ea45eb89b518693cee0838de69e3f1de478f4f0d8e421c9c3ca46a980221aa44f78f0c9e1f1d9c2b28f0f255136b66d68c349e730bcc96887949e6b2e7c3158ba69b7f2fbc3158c269aff36fc04e8d7e9dcf3b9c6134f2faf92311a795cc3514d32f0408c8bd68b6b29a418885b49e531de4b974f25986a2fe43ae8c3316e61884bf48c349bb72e6461345178e8a1cc414e8ddb0a2e15b48af4f238a2a1de43994f21802213f427b8e7a9bf31fc420783311bf244aa074c10701d13c7e3c087329e2f40f40d98ff08dff135c26987928dbf1d8c37f86de84870c0c3b4824704864bc278ac4d32ce13c4e26b84d30f2d3b2e2678eca9e23004425e84b11f613c3eb30854e9e174884b2a4f0986860f2455244dd8eca5dd2192c4dd30850c8e191832501250ca6193832901253c1e65987929e071d14bf14f0188160e4a77fc51509ca5d9277ec6110c2656da77cc68f0d06445a77bd2b705b60b7c7fe4dd1986205346e84ef598022ff45e7811917713b7604d801c9d7711442588492918b2314adc4dc98d1207ca587c92909250bde17b8eba902f205c58781b71b913a6e45a88b711424924ad4815097c704545f146638c9a3a6a32bcedd203519363268c350cc63082326c64d0cae30aa52bcb5b16be2d2408c8b468a7b06e429d85390a791f0e3e182408eeb1f1c52b40fb81e21dd2002c0fb0009007607f801c91271fcc4494cdd99ba4daa3e1c7b50f853b969ac8ee49d8306647604d01903e5e72563c0f72bc11e960bc8ac6823f047c3d24be382d6582a3b5c04b0ed5297e12a93de815702ac52f415382d2054a488c74312212b6e13a8be2957f133456d4a838d3e2afa237c4e508dd160e3b38d0089e71eec27944e989d2160a3b6c3d11505000e0b780028e9b19bc3b646698e9a19a2366c0f70d9901162258044954720245514aa190122a820e2d0b720d607148624e9b96a62d7c3258b5498cb319462ece9b18b93bce34195e29b1356546c44ef196a618a45aa4eef81364f02595c7b116553bb65bc8b6702322d92774c66f100e5f0c0ea853c9d7307742e881e29d0b42dc8278383215d0d2e0e5824b84960d2c85b44418db21102724c66f0a99371e2e785d703c918866e38e490c423002724c6490caa30aa6e3cc3517f2197c6104acb8136) (q (ReplayFast.packedGroup 6 0x2aa63a78c54951f163cabf43998bf60e62212c4251e160e4a541c43329ca1ef4bdf48d791ae268a519c7d5073126fe18587dc9373485c0e993c893330e7c4cc482b905634641cf8d469333104422648e98472104419783972df112b672a922f09591d66208875b26e914b63ac848d126e25f429697f5235520ae1d28d7485670acc4e8438788120e1a3e2c7cf10211c2620c8c4a8b6f15cc2db43878f9e0e1a32cd13d2286086c18b45b790420cc43f08c8e8a9b4614255438786660e1cc0e43178ea626fa172c2e5182a0c5c33985b717ae10ccae0885d182a0b9418b85b717ae30842bb881f086607a461897ab185e2f044748c330f9e15345c7839f08224044b9e8b73065e4cdc5d445b7978219cc2db8c3103d20e7c42e8743265651244198c2f171e0f7c36545b797820ccc6198c31303a1f3c20483878e124c042db88f713bd0c5e17281e91b3a2fe460a82e51466308426f86590f8a30bc246843303d230c42bb881f18661f3c18b863317d22f041cf838727ee1cd46d147c5886630c43fa81e9184215dc40f8a0d0d3e201462c8c33062e1f3c3198be919fa30b434a92a1136e26c44cc8959065a189c0c487c5147e5e421c3c48d0ffe20ac4dc89b712fa251cbae8387235528ce5eb82e5146636740f44a33986630546188c210f9e36824c4c433121f0acc4c8474b8aee137c48789888a9b53943dd87ad0ce610ccae080e123661e342d392110a991c4e9b092110b050fae3a58d04862f5f6499b8d4085cb0b945b08743062e53ec5d4431796c20b9460a8c3511d226940f48c210e86208c50687e518620e943ea8d6716e60fb4b968b8f15560a5c24c949309b20c5c3ab875d185e2fe42f88247151d0c5e2bb87fb107a27144e188ef2396189c0c49709065a5e7c8f842e598420b9418b833b186a30543fd83eb16e628cc4d891230e2636940c49709171d28ce61989b3948e30c21f5c31705ca283447483ea90334b5c61643eb87ea011218bcc33182a30d45eb831716e626941f5431797ae0b946198c15186a269461097bd081e26cc31886331386301c5f4886b227e3562172cc33186a30543fd8ba910320b946cb831716e630cc5d487db080a5e145c78cdb24790c5e3ed8c35182a1fec40e8a0d1b5a2f0419789a51842210431986310aee27145f48c0711de28cc18b8c2c903330cc5d48c35182a0624610881916e6353489d4819982a0b946108577134a283455488271032062461a82912cda2a0c5fc4daf97d218cc61049bb9376291a31ecaab085e5dcc31e89169b3f0e5cbeb4d9b955612642179773291218f453c4d0588f21fa49a34c5589c63152578d10120ba16ec88147b98e8a4abc68285828e071ee438148e98c2a2bc46ce8c1515e2367c6108577103e30c430a85f3186623a4322867317f2366c6178daf1c6d366ec2f8af11b3e30842f9881f182a15dc474867317f2137c3228c3118661f3c219863317d22f049bf89a32396189c0c489171b3523a66188c330f9e10cc4748bc1185e4dfc34b89a3147221ac5d48a47266e2dca6cfcaf10c2a36745eb8c310be6367c6194daf8eb21234b2191271b4752746164da1ab4a2f026cfd81d178136763f294a49b370c2c98b861d02fe077475180e68a1b03348af8abd0a1a1d14053850e89db00cc3a0821d0e6644f42764d99873e1b2a578c615186217cc61a8d990e862694795912107ee2ea43ea8af09b3330d461885f318661f3c4d28af1970e2f02162c74310463aa406282c524f6029c3c6877b15e2143a6bfc2972de92cbe5978d7e9b2f5f64b9f8d409b2b3b2c0c1861c9ad71da419096fc9acf0fe4c264d5b86ae43d26acd2a11859355672281e281e71f243e2400d81e600326a4c7210e4e1e3a6a2ca7b1c5920ce3f288329a8706b49ed4d3f84b2098c84947c595220f72116cee306d608b2381c7b10f8e1f1457947018e061c040494d3d899a4cb269dc4cd2e550f3ea3b83cf053a04b401a4d398e421c9c3c94d37a6364634aac4d358e8a3c1a698c5650ece576ca594d2d8e7600b4b1045fdac7e17f2695c7230e521e4a694c1132c825dba693d851216610fc85b4d219a4206bc0d5905e9a4341d40da90409a2b2b2c96a958699970e0c5264cb1a0c23552657c11d0069321e92b855e96c33cac6184b27ac8e30ca58bc5f518352b6656c8c0c8bff17fc56cc5fb18052af60858abd2d552b365bc85fb16dd2af699994368fbb1a3c3ee4a8389be526237ec7bb0b4d107e20f86fc944b393460d46fd8dfa2e0a467c7fb0ffa2ef241cc68d21e51f76698868d21460b7480a47cd8216503a333c68d0ccd1e663478fe08ef71deca4746bb8e665654c0446678d1e441a32dc7d5057516d65ef8f2f18851226391830685771fc45b08812808b01143d8871f226a1f143e387bf0f722bccb3f41498d1a3f02022c2bb008a367c0a4848910f21d0c3d08e1b30da5c2ca7d87cd103a38247018d371c2a32c42bb83ed0d2a53b46b5448990f26134b9c8dd305221ed40c4933f1862386cc36970b080e38247018d371c2a15dc389865b074a268442092f71386385c8e58d15150505263878149309a374c3e68e1b30da5c2c7048d991c0634dc2bb840f0ccd052643c87a11862386c3f3814d1b3234dc70a87991961011615d86bb0e1e208c3a1883729f6011479286650ef21e340a48489164e) (ReplayFast.packedGroup 6 0x155e69887968a2f0a4428b4027805a009a173c2e71c4515561f08df888af1d1c3ba40a7814e115a294c5011a75129eadb8e628893012c2ab43a7879a353a1c7c7f7071d0b3e0bc88d8804f009c4bd42a982e21cda0a4c4cb13b5051625a8a6a80d312bc0a2405980a62a7a024c59115a500663ff8528802f29a4618401180321a7434f8011142628843758a18802300640348ef70b12015400b8eb700b2015c00884631dbe3ec40b583a709de01244c689ee81872c3c4344069803201e403e8a5d0c3e155200cc01108c60aa4634804902921cb43e3871f0f6201a422482a3155a546c34184a7226a0f6c16785d100323e140618ebc859f129c34f82a90e3e1cac350801108c601a40248449029231a426981830c3e1624085809304a6330c707801709de0b3c74e8f40859f547c3968aad0f8e0f6c3d8871f226a134c08581830126094c00b94f31e361aa4167816b1d7a3b4a253c69f05521c7c39586a10022118c03480490892052463484d30306187c2c4810b0126094ca8d8cc31c1e1ba427786a314223d42224c1490022118c1548c6909a6297430f81850d3e01a434e8ea52cfe2cacbd7878d2a26165c5c84069802e004423182a918d20124085814909a613bc22481830546187c049858904a601a434184a71f864b2c2e88fb11c3e3b7a253c0170022118c1548c6909de1cac38f869f0d421e1cc5f8cc31ed6383c0bb89ef1f6501a60088463055201240a484ef18d2134c2248aad054601a42d980171df63084af086231dbe17447e140698022118c154814918d263040344449802e004452e93650c3e62940bf8ec31dbe165caf487a31f864b2c7d842a982920e9c2538a5d05520a8c2d986370022546c34189e30c5613f47418e7f0f1a3c547268e6d1cc239940b581b308923bbc739844b1cce565c73742a9874e0aa479089e285531ba4392871f0d020aa4b988792894f1a7434f84a6874f05241d3858914ba1c0c3df80170546004431b8e8109fa27d45f486831f8e3f0c3c692cb0ba23d147888edf117a3a3231bc6372d551efe381878716561a02381c149074e00443818fb909ee1a3c5f44703b14a094c34e869f09ae568c52e818331422c6c00b858900221c0c3df868f1bbe3c9c7ad8e7b2596013c0bb8f491b811efe7908be88e076284066863785521a021d3c14926ca62941d38fb909a6187c0c2854116561e3490143a7802213dc3478dd08293004423187bf0d3a1c7c34f87b10e06052475289ff009229cc31b86290b223c941d391350d46631461143a78d3a1a7c72383a70dd6390a539c7bf0e060524a898c0c93ff1a7c3df87030d3a0524253cea513c618d43158c0d1c161bac706414982921efc3818f3d03d1052600884630d3e1a844ff84ef18d215ac66187870f1662fc53984a702923dd478c8c31029a3ecc00b89ee93ff1efc38189ff0f0e2cac0a48b2693ff1efc38195011ba23c8459398a11e0d15562aa8eb700b2015434e869f13fe28845098a190dd63a3a78dc10d09a6068a78ccf311e32098c78d47f98b2a1fe27aad4e906e93c9679280109e93004425884b91f551a8e34e86a305923d22508c01108c61a74028987714213d4600b81ef0d513d261b7822a9e87043c0b04f4193de3d5a798c25904ae3cc279fcc3907ca2f6279ec68d1f7d3cbe33b84330ce93c962c895149e3f0764a6d4f17882a2eea785c27506e904d62ca81349e0f0aa406646bb85961aea752cc31029a3a9277bc02300f2050a771c74329953b661d88d069d9f465c9f58d7e9d97214421e4e4d8e4a1c7c7264eb780fa49aa74ec16b02ee3b3a745c68d21cd154e2018e9d06765c24745454f82fe327cadf854e8a331464a2285529d6b1f9ca584b2f965e30c26ecc1d3269d0e061c083831bb13aa62f194b69c471c8c7114e4d8ba2393269fc18528a20ec263acd3f18e91dfe3bb877f2b29393e39985431c9d1d063a093469d4706d40d7903c9c9b1bfc6444e458ece1ccc29887949c7b3c5c0d681ab1fd138e62988f1e9c5300ac010802905262a92713d0a11d6a418a711c1ff1ae9351e3f28d4730c1388613a9603045534ae69586d526f9386e044808d2a2d385e33b96690cf538569b084e324223c3a709c7650ece19ea707d185094d382654083dc95f72bec0cd80349c0f1fc4a5788149c07573c76c4e0184b62faa6eec3c707f937661c4909a9baf10bc14b92329bab076412543d59c460f526e7c2912665373628495f29b6b2f8c83945ad88f21fa42d642d186e20b42592c24f04a202345924db19dee42dc84982e11ffd36b605680e69aeb35d41244da38e464a026cbc7471b2d3686293855e9b2f356475b8d75911209426b1c4b50976443a6acc1ff2f4133c636c98a895e71d0c4118cf091cb15f457985a711ca17a222bc50508ad35362e78e509a3f0a4498e42f585ea4d4a1dec68d077933c63bc8ad782162b5a671c745104e139c14e8f228e131de455e441d8e1210746b18ce3013a33c257bc64b1a3d1ece0c08af6825b16141a1812c85eb1eb43d985ea85a30a3417a82d0800701340014d4794ba171a2e9c5d325150bd69c5919f06050a7e073829f05e9346620a87fd24ba531a384c40f0e113416348860c99b70a3c5424c8f8b5659fa62cc85d2cfd011e3a9804698ab061430b4c4b874a43a2474c8010eb623a2555c8a7029d)))) (q (q (ReplayFast.packedGroup 6 0x40a41a7907f068e162416b96d50d722c7402387b6837b03946a28b18835f039482781b7218a2c540d78ec683773d3401c89e31fa5059625f84b30972430c85d90b90a8a173498d40e58352039486281bb036206f47ff906b216e048c97d80a91daa0672072c1ed0352399486181650b66178485d9379205200ec11684b500a2398c07285930b3d08b607f80f701e242fc7e994f91ffd03960d481650bb6178c2a4906b26f203947a682530dda42bc63a8267055607e486386b70f961b4c12583d105ee069c46287210d6608b4165931c8ddb039437645499cca05942f090bb0b6606a46ab90c3096a1a34ab5416581ca06a40b241af9bb2341a072ce65218606a40188029021e046c091906b035a06bc7ff90b71cce03942a4853b0a8a42fc85d869100a239aca6d81632052430c7a6808f010e038c17e82fb18ea56142c48a172da939ae86184bf023640a408785b32ad10396091906b035a3ffc08d90290052399486181a901ca021c08390bf0d2212fc0b185b32ad539960d488df1cc9399e07680ff01ca14ec85f4e6582fe06a486281b1248241aa731c16b02e2413c6abd379205135364f18ffe9a8b06a47a689e29a773d34085850915e929be49785628cd309ec53745a38d0603ea107c4ef0312162413c827b215e05dc13a907f007a09bc849804f04a6022406780f11aae083c0668668841f09e413d90af02ee09d483f826f212607d47a6808d0542083c34686831a8a430c862813d0b4634ecafc420f84a640640f98fd3116e386c4608347041d351613c8f4d011201ec34686832ffe430c8628747002216846a68535051e35126abcfff20d6026c8148d09069a18ac69446699fa613f485c85a121861a344658669116a42ec92a8455098a355c28d940c8cd312d40a296190b3e413c0d485b31be10afe89e92d72d9a49ec16482bf0f0e19a26fdcdfb1dc539863a18a9e9caf0df4c0d4e518e8a138c3b392a9146e0b1ca474e4f89f6065a726c5930c1116de04d8111116a22dc92a88a1115a225caa889a703220024a1588030b6d391608a8389029d112604b804b01ee00e422496189c8729cc0cf4e39824a220256ec26b15b932ae029805520a103ae1c380ea991704442cb813287e70fcc27a4b97824a05925cac57d0fca29625c6c3ed2dc64a6c27a4b8b8ce20b92414c8292cfd1c1e26c8afa877b19c41da8f2a871f130c1674315995a32ac645838719210c4e1cb83ef0fb637bc226870729ae2452075c3e5050e48648a38913121225b447c8333081626643e7981d05165b0c1c7831506260ef2056d339015a03aa5c4c7630df655825c1cb8317860a2c6044b8397060a2c5cd97f316c92e0e5d197f316d92e065ca8b43170602745c04b43971a2e545c48b8f29d62e2c93d8b4297172e2ca738671100e50e4a73899f29ce101c338880717062e04199949510ba2e545cb8b89260260742be88f70be636e66dc89de9c533af47c84adda8422b72711d22b03b24caa448c8911485388661a862b18552cb64678b2d183d387e35e8b3e874f1d143bd8a3a855f0a6c1d38227055d12a6bd595e70951141e28385010e6505be0b781112c3e269a66accd517c1385672b8be08aa31d9c2a84e0f8fce5bb245ec74711793836ba2987f1ea9382e382878e9c1329a48e692349bf31fdc9d040ad815a1cca6facbaf013a2e6a08cc1191799377e608934318892e2e5cb8b8b170652545c095a517192e265c48b8305162e025e9cc1b177a300c1458bd29ba315f4bd3415782ae00d26e0c10725b500460088e289b13004471c4ad780222b5a3bfc0110efd35d60088e149a9f00447274d4d802239122e9c0110ba50a7e008829e9a7700446a64ce38022338a579c01115e51c26008870889db0044276450d80221432116c011045917f600885fc99030044640477b80221dea69bc0111e1d0b1e00882c6957b004455e47c380221f0a35dc0110d7534c60088f0898e300447914c6d80223aba634c0111b11231600888c498a30044b9b4b0780222c1a301c0110c052fb600894829723004473542cb80220b2a59ec0111ca12cd60088c50965700446384b2780222cd215bc011056d2c3e0088b3c8da3004436845438022150a303c0110c0d2bee008977281d300440744a5980222962279c01109e50906008824088d700442354af58022614a569c01130650db6008836c834f00440d34aa580222a92556c01123a92a7e008949294e70044b3c4a6b802251fa534c0112c7d1676008859c94bb0044b364a3f802228fa51bc0112b2914ce008853285d700441754a3580225752094c01102510dae008836a94230044ad046af80221aba4ffc011298127d6008939e824b004409249e1802227824f1c0112901276e0089446931b0044a13497b802250da3b6c0110ed9250600891648243004409048d9802246e22ecc0110bb1171e00885c6917b00448c047ff802228da399c0110e651f2e00887ca8f8f1f9c10e8a348f7f1f9c19d8e088f63114424947a38832526a08ccbb702322fba214c42108511dd63f887fd178d1cde39187290f1d1cb64a096388e5700444128df48e4b2fb45db871b173d1c7ea448afa8e07204c57a88148d5300444138a3f25d11a8e8e883588d434d0c608469f881e2ed2112ce2104491a766368d74884b1d7c212454da23a153231bd74d1a6d) (q (ReplayFast.packedGroup 6 0x404c277850b1a1e22243b494c51ffe03c411d965f0a9a113c2d984670092247c86188730baa05ac827423ba18e42ec36484510dee5a9c23340c9a15e00dc0fa81a90a3609cc13d90b9038a41fc01e80890122023453a9093009e431c12992a90ece506c0648241277a41ac7ff855f111a246c43b958302d605e485d904f193e430a0facb930ece34ea0e2d0c7098212f425b90bf217242ec5c984550aad00de857827320fe00f40448091011a29d4849804f04f6431c7e98037038a07d486281d903a6076c827906b1ffe08ec26084c3097a12dc85f90c3217242ec2e6815e847703dc1298089012221a4b0a86cd24aa42fc2778cf50a3615ba0fad0af1fa603dc139907f007a0224048808d14ea424c027827b218e094c0d4859f218607d425e84b7217242ec3708455205208ec835847f022646d4341921d233108ee3709029006e023404881a9039632dc82741f58352094c857827b011202440468a752126013c139907f007a3f4c07b8037038a1a0cb0c41c580de05ac0bc8171209e430c81481d90106075408d86e1218a41aca5b8a9b1ffe42e42d990bb0d9212cc2938b37092900de7e980f704e641fc01e80890122023453a909303ea013c13d90c704a606a485b848f1ffe00dc11d904f03ae0724862906b0132167c86185cb047e05c481486e121723a9c259888310fe230c4569563068e45342c494530389172e26084bd096e42fc85c90bb0a7211542ea95d6847f123c7ff80f72126013c43486cd2c3223242778689082208fc85f8ac30d91167e0bc84c30d0e586211dc1a904a60224048808d14ea09ec139907f212607d401e8fd3216e123c7ff80f7218e05ac1c4823b218655bc45381551c8a15262dd906b03a2431211dc16b216e3f4c07b827b218e0224048808d14ea424c1398253047632dc814423ba0fe00f402786e1217212f49058873114e2304722969f20d6565c1524037a16e3f4c07b827320fe00f40448091011a29d484981f5009e09ec8638253035200dc827816b071208ec46488d110d222a426184bd2a7a430c85c86e1205100de0d48253011202440468a7504f609cc83f909303ea00f47e990b7091e3ffc0e4906b006e05e40b890c320521b8408d90b90966220c466823d15361b22259cfd3013203dcad840378352094c0448091011a29d413d827320fe424c0fa803d216e123c7ff81c920d6075c86280f7218e00dc45c888303e618ec343868909de430c85f8de71586146c07095c1303242ec36488d30ca2344201bc04f119a21dcade823d098642ec36380372185123e07b9093009e431c04b82e12b1a22344669485047a0e2436386c9209e00dc86181791891120e29d80e882eb40a425784d3099a131c86190b92daa42ec0ba84510a4e16e424794631255071683590c5038a188c0c944238bae172c50843d181e2321c07d434f89aa2c6a17dc04703e50bde1338bea848303dc0788fd3277a3ffa116c1711db9085627795ce837b146cac341bb8b121684a159028835f07840ef94c505f60c044bd40bb875e026427d93bb017505be098906a82bf14d498d4147916a22dc4508897134e5064a154131826205bc6918683218a057c07281851e9a1f9c0a381d3216e108c2e395be828f057c0b78d2309a603940c2804713a6051c7e980a32e32042cb0d934b012621c45ab82731d4d051e023816f1a461a0c86296971ffe03c40af93a5209e051c0728f4d012e06bc4458a4305b206ec4418899001240a4acb8c5b04823b2c69341bb910a2d4a0d7d249112e56c400490b9283e40a20b7c1af02be051c07280471e9a2ea417287e70b6605bc8148d93209e020c2e585d7216e108c3e5416f830a3d3408e974112f2316cb1e941f28b65aa47538c2c82bf051c07280471e9a430c346815f209e06ec0de90c50b762ea4172816f0fce40a4acb974118b620d447292a90d0106f60dd815f209e430c3468179028e039402381d303a23ffc07881f3116e225c00490292b2e349a0ddd0c30d1a06be0238b5482bf430c346814701ca011c7a6808302be42dc2d98ba90fce108c4ff90bb096a2d54861868d008e07247ff80f1059d067607f80f1217e085c7ff415f85ca057a0a3c34702630eac072c047215e05dc12580e5068e04c40e781cb03a63ffc82790c50b4622d44508d07072e0f1ca9e8a4d0b1e40a40878146826303948578047074a2d6a072c24b1a0e4d3c1258d07078e42bc0bb8047039e072c0e98fff209e43142d18683116a22dc44b8009205203945e081d3265651240e5904f078e0e14849945f04a1039692a843905b2290c7348fd2808f07b40de8fd3035e06a40728b15163206ec82781b7218a5a5c85f81650152399c0268ec71cc613ec0989029008e482cb92889b0a360024b4a834727f5011e07281a9162a3b1c9a780e51d8e2c640d7904f0352398c58a804d036e43140548e6703da06f4098902902223f4cb4b90bf09f605940238a6f11365b42098cfd32d2e42fc27d81bb02ca02a408e95972e8225e4977819d21660cd483f87e70e5604c412a93d1212504c643b918312c60a941f88642808f08b4863902902223f4c2c480470262226c53784ef09f20bdc85c907f054a134424186a504290bde27784f90f6e42e2116c26104b608b483f4047a166094c814834f20fe011c863825b045b337c8494047a166) (ReplayFast.packedGroup 6 0x12c06781a91e8e052c0ee8407041e22d445b88bb24aa2284456889701ae2f8c06481910ec2200c2db8333038a0a1c52596f8841f40a40898171013603c40d481f3024e223445880d70322064c10788a3112e18a4acd420f81b20a1c3b08189019e052c0ee8407022605c401d809b01e2012c0d48be30192200c1998eb118a6226c0e291ad2df2237422394d0838b16cc28d8231046a482c43384af090e113c0ddc4a52175049e814817103522264452959b2ede2f8c06485890bea0d1c1cb85b3218642bc0c292610c2d03660c480cf03523d2c7a38579111a222c44c88a5115e03641178127209e07740b58be30192101c40181bb2052566cbb788fd159506ee08f90af0af2222c92480d9088e42cc0d782ab20fe049c82781a9111a2294064837f17c6200c0c480cf03ba101c0ef8645022a05ac457809b01e2012c3f58acb03220e5c2bb816c835f0dbca4b82a1059254c47e9416d8b66230c01e899b10ee0eec2fc89092186251c56485c1096242e208fc00f023e03941b483671c1d049e2bc9255116a3d340b681af03b243140dd90af023e049c86181790d0e03ea093c11b0f5e049cb5987ca8377495445a81770b4506be0b6857924aa22d40c480f1019e078c125811b035260042e888cb218505b606c8579111a226481481712ede0d1c0b6946d049505b62bc902902e2223444c959b0b121fac0ec90c5045a1a1c85f90c309a6260206cc579111622bc44688990136033c00781a921262e04181843502da40a40b881132ede1fac0c9834701b2413c0ec8993218a2bdc85740d9835240a40b8888d11325dbc44588af022606441f0959b0fc2064c2ba88a51e963d1ca9e838b01b24d720b6c00f02da05cea8590ae82db424c0678b81060615e444688a5031206a40bb84470fd642cc0b2904f03b2046c7a6952b120a0c7c6364165870a0322072c181001e0ea206cc88b115e223444c81a91e963d1c81481710226566cbb795730322064c2ba83e12e9e1024ba940c982d6500205fd42120fd00de2dd86850c1900760fc95fe801f003c8358037072a0392007c0c9017e003c048801d0a16036434686832186431429a85cd111212aa06cc0c9017e007428490b9007e03647ff80f100ba00dc0bb800f04a606a417296190b6612ecaf090c30baa413a00ec0d91ffe00dc0bb800f217e348c17285b301e2026c00e95e1218a178482740d9806e05dc06480bf001e0e54129808903523d34abe875301b242fc0b68165298a151c6348d0682db03fc28290b90d1e00fc25c8a0b2c31059601b83951e9a276c180824a81b302842818a6901b1032605f84ef006e0e540d48fd3013203240bb863b032e220c43f88a5115a092c0ea81db209e431408a95210c8e064a064cfff00ba3f4c05f84ef001e00dc129808d012206a40bb8d43032e1b3428d8559217e1d14444919d095642e44cf84bd0976188486390c313e6431205fc00f006e022404881a9017e3ffc0bb80c90ade146c29a90c50d060f42064c0f102ee094c0448091217e03240b681650a36157c92a88b51ad105b62248fd282cb42fc0bb809b019a031c01684a50b66059482785e10baa431486185ed2b1e496400a416581e20454a9088a7088e50d485982c920fd032625c90b91d8a131205fc00f158642fcae78fd3006e094c046808900f606a40648689218a075c05f40c9ab9e05dc5618fd3075e00e485f819703e6282c27c88b918de42e48638701098902fe82781652c29003e0648fd301ee00e4098803702ee41ac00790bb04a60234044807b012206a405f8fff02e642fc2b7851b1a86157cb25888d217256f4863820f0e0252aa05fc0c91fa604c48358099006e05dc85d80bf209e349422190c503b642da05fc037072a02fa064c131001e42ec064816d209d05ce6b492572b1505b6835805104a6022404880cd2b9e031c3408fff005a5ce45278a8f01e211ec8a690b91d5640a425882d48193052c01b8177026241ac00790bb072a022404881a90d02499c70180cd2b9e031c4dc8a4f1ffe00b45478e1b019211f47558d090c563012007d0bb006e0e54007816d069641aa0b6c03702ee13bc1ca825302da05cc3418dd5218905ce0d4819703e63f4c45a88bb24aa24bc0b990b903ea42fcac595b31ffe075c862417380a200fc258961882db03c47ff80bf83aa092a007c4ef217600dc0d48f4d209e05b4098906b022a05cc86286830b7e34940cb880d001e3f4c07f80bf217e146c0d74173835200dc1ca84ef209e05b4098906b01923ffc0ed824a8193413c12980f101922f8c6bc84772bc2228c28d8d230c5249244f7863b21722e4c7e940c9a09e045402882530b6616f48618b090b1227bc85c81bb0b422254814925502e6121c2af403784a602340448091035242bc53a827304f600dc0e280c9047608fc36490bf01fe41fc01e9093009e348cb0c816b02f205c482790c32052046c37087af1d4e5cbc36186e31c9508fe85f80ff04f60714139907f007a0224048808d14ea424c02782531a4658640b5817902e2413c861902902361b843d790b91d4e1b0c6bd423ba15e032485f80ff04f600dc0e2827320fe00f40448091011a29d4849804f04a606a4756816b02f205c482790c32b8a40a2064d0af04f600dc0e2827320fe00f40448091011a29d4849804f04a607d485c8ea70192))) (q (ReplayFast.packedGroup 6 0x3c0d481f30d0e43140e881db20d642dc69380c9013210249fc81c1024e22c200fc0bf1ffe007c03490bf0d1243140ed8013209e07448358115035205ac05088a3029e3a140079442814302fc7ff801f00d242fc34490c503b6003c48f80bb030604ac0818d4b154e133c26b90bb2172431c22880a11a4d04ae05d9249017e3ffc00f8069217e1a2486281d10dc2273205dc8af112e4924009904f017e3ffc00f8069217e1a2486281d120d604540d490292b36314c1a380bb1fa60264568862f032502ee05f8fff003e01a485f8689218a076c85b8443215e061400792611a95028605081032b9e45a427793d920fd01a600f80bf1ffe003c10b8185049602fc7ff81db0d06431200fc013209e02fc7ff800f03523d3403490bf042e060c0c29029215e02ec00f953d216e0e1484982fd0256269c0ed90bb0b7e4312095c107158614e43a285b0817740a485788a31142225c45a80bb01ee3f4c0fa812b20d63aacacd412b817e3ffc0e7824a8177004c82780bf1ffe110c36d90b7039e41aa034c013209e05ac0d480ff00d240a405d8e11134d047e45a81f28177004c8278069205203fc05f8fff023e073c85b8443215e061405d90c502d606a42df90bb05f613240a3411f81764314009904f00d240a408880ff035241aca5f91992ada2034af08589217616cc2648c55072e42ba05dc069205203fc05f8fff001e06a40e881db20d642dca5f8443068e4ac4857406981fe004c82780bf1ffe01a486281d120d60394af0406982de060c009904f02d606a40348fd3158e065c2d984f9159242e2034c013209e02fc7ff800f0206352c55384cf217642e42df95cb0093515c5f14013817e3ffc00781a903ae431408f902902f601240ce8217217e1a2400981031a962a9c25784cf09ae42ec85c851f08a213dc59d855d24c63a9c49f8177124242bc1b48068802702fc7ff81d7218a072483581d5023e40a4024817b001e085c85f86890c46067485b81a91fa6393c27d80bb00de18ec009888310fe221c3708921115a250c4b290b9032a157431f843f08ce0ee4291851d12bd012605f8fff03ae43140e4906b0352430c0bc8687009242fc0958e4f1fa504ae86180bf1ffe075c8628687023e40a40ea90b703aa0724172957d0d6a215cb9f8b2e8093012405f8fff03ae4314343811f205205ec029800f0352041c04984af098e42ec2dc82ce809302fc7ff81d7218a047c814817b00a6003c07680ff01ee024c85f8fd3098e133485d90b90b72114410a8048823f02fc7ff81d7218a04bc08f80ff01ee42fc7e980a103ea04ac86196d50d0e1d54603412b801e05fc0ce411f823e02fc7ff817103ae43140ea800f035207cc12586870d1205f48618217217d047e05f8fff039241ac45b8897048202fc7ff81c920d6225cacd81d7218a003c0bf8217217e1a24c3640bf817e05ba072c5b305c90366b2e866a817f02fc107904f02ea036416c809b01e2003c0d480e5116222cc452888f17c6032406b81730a3616cc0078395070a341c849836f049241fc0199435095e121c0dd40e5817e0d1c0c480cf041e077c322904f022a05ac0f1840702ea026c078804b03522b2c0c881c503e603946bc855f1232200c2bb888d0666047c8578d07088e0e6c1b7816d20fd03960d4820f209e05ac07881c503e6045404d819102ea003c0b980d90ec202fc3f38347041e413c08a8189019e077c0f1840702ea03c40d48f4d072a03942238d07114e0d841b7907f055650d42ac90bf047604ac30290c30b8e0a8a11dc287070a3a7c90c41c581b2083c8278115013606a40c88287017e05ac0f1840702ea03c402588b51176495445080d717c603243b0833301ca200c3b090af2df20da40e2803d20fd02fe11d80d9017e1d840f1820f209e04540b5840702ea0b6404d80f1001e06a498890af047e2b2c0c88287088e039445088b503e60b2446e82e3070a18a45dd42c9850e241c3149219135a345a11fc16b001e06a445888b3115e229445b8be302ca07cc8498249284200bc83f971d286a17e4861423b82ea078c11d8433001e4c442c78d0681cb03241998165088e46b493f8392817f078c107904f0312033c0ef8645022a05ac203817501b20b6404d80f1009606a46bc855f123234542bb888d1116495440188a5115e22d40c881f301ca3ac419990af02ca111c1cd909302da02fa11dc1e3041e413c0c480cf03be08fc08a80d905b2026c07881a90cea146c2af823b111508fe0c480cf041e077c827811503c6036416c809b035216cc3388be3114608ee4578191076a10e2107c1e303b259f486241e382ea062406781e303ba036485b82e121260b6400794b70ce20924c1a841c82eb036404d81a9205205c4089820f209e05d444a88ff115a43140c881d9294105d6107904f2052044c0b880f10352566cbb78589068e08ec2af823f24aa076445a90c503e608b434390bf218605d44c0423ba05205c4bb783472b361624107904f01e206a411d81f3047e0764862822d0a4e1a1c85f90bb2186131c0bf858a847f003c4c9824a8477146c814959b0b120624107904f019e08ec20381e3047e10ac85f95930483500c861423f8bc219d498d8e231caa5b5211dc1a9013640a408988b5115a064c107904f216e076431190c4841f40a408981710076062406c809b01e2) (q (ReplayFast.packedGroup 6 0x35f46b681f503821724332421599c236143ad86971b0e609c6b08583090a1d142718713242235cc35d85fb1126360c89e945903ea35b2107d2af09c61dc4412871910b24aa495c827927ae0b1c38941eb841e1eb4a528c6303d5079e0f38d64841f19cc63189d103d507d64108d871a3a354c92f89ad07c25d6a0e7c6732656217463181cf03d735946be81e78c5635da0e7c673265621746318d7d1b0e160c5bf84851ae6073c4a38cbd1aed073e339932b10ba318c5bf8d730b06127c24292af01be5eac6be8d8719c210cc6b0977f100a24244d68d1d0fce2a540f18d8303ce35dc65e89450fa226840e741e79afa2dfc2b286150cc9078e67e86e4839f201441287f50bf648dc40a86e9072a49cca1083790b3a330c340419d8eb606720d7c4e3035d07163e88c3883831f9c54a87ca83771d4c1478732835f1d4c39941a18ea61ccc1498cda833b200411c86ce832f19cc21997ab0ee25dd43408aaf0f710656c118b1682eb262c5ef83ef07ca2e720b9c90b138e35c20b7c5f3262905b65ad83a5168904c60988d9d14ae3674098843b10461f940b785c706be173c2e887431c26367433d816d1d920b5c29e879282db208c3f2816f0b8e0d7c2e785d10e86367433d81310372150c10185890b660d14090816d03da37b20b6cea302d905be3f2935326f236740988a571b3a19ec0988017087606e4658853b0d1634820b6d02d20a641b40d58ca8826336742be87e510462c0c09887cb0b8e17642f19657002e05b41ee8743087a0eac33d86070a86138c73c8e3d1e6a0e946df416dae72005c33d83c5052e107c33387c10a7606e473c41318e1e05b4010813082db19ec411816d2d9a0f2452e416d8f7a5ce4581867b0afa05b40b7870f02630d041a1867b079204c20b7c7e500f601dc03c86a915c505b61a083430fca208c3a4926710f24d1c23883c9006a36242fb414d8d1a435a00bc017234607a20a3c74d23ae4e6c19e9312816f0384337842f0932522438f849d1aa1005e00b8743224207a200bc85d186a005c05b814705ca16cc0d4882d07be208c1fb83f907962f045d48b73065e0e5c0a68c35082a30c40f4986d0faa15f43e58809185e1d5c9f38def1a32381c37886ef0632000a0a6cb9503d102de0a382e5029a02dc26e8c34816f05341fb8ba9028e0b945e0839707f22dcc610881f0b6606a44178a0d104610543fe97d7171e245c3b4842f18620eac5f4860320da3d4c7ea862514b628e405b838e829b20b4a528b60828f21745aa81e9029a3084326870f186a30c41ef842717ae2c0c1fc8ba916e6051c20d93270356271447c8df91781053642e8b5503420624610864d03d21f9435e8b730f42051e6188c350fe205345058a0707be0fdc5d4841b264e5cb43ea83a5138a270c4e5835912da472c4378e6103d6079c40a9767089a136426191290e0504c64118743154904be1fb93ce825738e42eb935e824f1fa401a84710e8103261728b54817f1ae41b18c810b3a2b8205dc11b0846058205cc7ad0df902866398132810b1d9c809406986d2525a02dc2fd03f24c4a007c00f02dd011e0c28cb6806f220c01b88a5019100de4418899072e314a007c037001e011c7784037801e3d3401b80f701e201a201bc00f008e2d5401b90c300b6348c1518683218a00dc861805b030602842d090b9010a3ffc04d800f1cc6011c2d985d10b9a413c85d811502a24f0422884b1114618ac97240a1806e430c603986f1a45021602d8085217e00dc861800f1cc6011c6918e4f180e3f4c2d092652172146c25c84f724c5021601b90c3008e003c7a684d309063bcc862405b808e40a4089959b2332225492a88ad00b501a66a68fd280b700dc8618047001e3d34691868309a643142418fff013615e40c882d908160ed421b90b6806f011c007801f8d1a2d52009d47d0abd003e0b780bf1ffe00dc85f8107001e3f4c07b803900d222bc924801f2186004c827816b009a06a408a80990c7606442778ac3217612d42de9575158e229c343920b218a076c29d96711a4e42dcbff84cd0812431c85c805b0102096c814907f035e424a01bc00f00d2492400f90c30026413c05f8fff0352021483589cd1a0a00dc2d985bd218a555485d4085803e430c25f8691001e3f4c07b8013209e02fc7ff81a903a243142dd82ce801f007c861800f217e1a44042400f817e3ffc00785b3003e430c009904f0b7643142de90bb2aaa42e4034891f15865884277844f0b2202e2042c0e5001f003c4558957003e430c009904f02d606a4098906b1a0a42fc0fa90b909761a3400a400f817e3ffc081801f2186004c827800f03520284093807f134e2f8c85b8e850712043c814906b212656748b7870b15be55f2034c01f2186004c82780bf1ffe06a44518069020602ec095807f134e2f8c087902920d6503c8ba916f010a458cabe412b9146028485b8013209e049c1c4909300d222dc00f90c302d602fc7ff81a91e9a16ec2de90c521761514a6282f905fe04ac85f80ff2c4904ae4bd8ac2824f007c8618013209e05ac05f8fff035203242a481548177228c12580a1803e430c009904f017e3ffc0e781db20d61e948624069916e3f4c07b8069003e430c009904f02d602fc7ff81a903e6092c34381db218901a67e980f7114622dc00f90c30026413c0b580bf1ffe) (ReplayFast.packedGroup 6 0x1f4219842f07f20fdc5188b8113b22794b968a2080430394011802122c2288402a89d300a6205c072817514622134750417581b628a44e9817507ee372a0bac07900ee014c02a807b00fa27941d983a51c79039607280230042069402980550372602c4e940e581ca274c06d8a292cb201dc03e807900f62794b8b864501b628a451087d513d628344878a310d1a2e1a072c05300aa06e40d492ac81b728343168a04815707d40088215039e19cc0fa819728921dc442c88530f7a006c95c8011104a0e7c5c08747254e314420380ab01ca036c3658239179a2f7c121830f1b2e426a06dcc19187e0e1c5ed40ab970202ac1ef8ee501b60ccc07292e71e7e28741f28c3e81cb506ca21890505c9036e1ef8bcd17b608e484d941b1c1e081c111839d1e7d02ae1d58401049605d486940118ce6004442e820e80235d3405586730b06483c00d84e30ee2236441281bb035e29ac3a3801105960af41638f030996036c661921108aa201c57381a081b72094402849f13c22a62055c01b09c61dc446c8825035e036cba682bd02ea02aa06fc6fb12c1036e12581ce815719cc2b283ab09de06a428d883b21a24334120855b1276259c072866a8037073c33981a90ee2146c412883b003613bc06d91f7255e15943a28a5d0b06037c11f885d032e02ac14f98090066080c11d81fb07fe317c12590952102013c12a803d04820a1c5bf82e4850f43348688241191a156c867893b2ed2259c2d9866a84970e7c1cb8bae8483434434490cc8477006c8fb8673255e037c412877101b6160c3a2823f10ba065c14f80332d8a4ff411d8f02847f006c339820fa656083a11dc4a924120ba20fdd80908060dd2047c5fb0c8e15dc5198f6113f5006e339808f03f6006c1ef8dfa83f7023c3399816803707ec339808f0036073c3b8885d265621642198bdd073e2f6c007915b2e8a53a484d8239170107ee00d81cf03f6201412581cf0812006c1cf844d122a241c94a8b8083f719cc4e8808e828f217495c408f8036073c412819703f6023cbd18807047e317c9f983e5073e0a2c65a8147047508fe04788072f46073c0fd84090ce6006c11f8287228e244c226839f04810a1e2049285252a0a3a11fc08f25725e8c0fd801b039e08fc251939b0f0e39247748540847f08fca518d130ace3962125cb430ace30f211fcc7f0ace334211dc3e507c631fc72e8cd0811f023c0e781fb08120ccc0cb801b042a0e7ca51823f1d7a090c2268c7f122a241c78042158482310a047c6730ee25f1421a9449100a023a0fdc197039e07ec11d824b050e325c10a82e4850f19cc0e7819703f608ec12582870f9e0e7c00d877107e2404412184072b825eac0478ce7042a33aa047c0e11aaa023c04685510f1a4bc2143cd8b042a3632125c1fb04761f3c0e7839f032e006caf397a3080e092c67290111921092e1cf8ebd048711348f4912e847707ec0cb82ab1b1d08563e7823b0bf64dfc4d1886b148e44bc11f41fb832e36446de862b1b6507aea28830b0655006e0f597ab2bce07d40cb830f039e006c0fd8ca319a633046688ccd08120e7c2fd821518fe3af436542158ce65eacaf380e112b6370c12194bd28a2435a0fdc01b0ce607acae097ab2bce07d40cb830f039e1dc44128311042a36f46d58cef1b8a17ec070830912b6370cbfb839f04861cc414c81fb297a51442fe9089054e3f6210ac6732af21fbc0e78333250a102448488f9042a0e7c1c6822f12b62e0210acde3186218ac723401b839e006c10a88e30f9e09067128c30842b006c18883f103d607d40cb830f042a5eac5ed86732af21eb4af381cf0ee2339c6d480e106120dc41818dc3073e5a2c8e7848530aa369a10ac6732af21eb4bd595e7039e1dc410a8ced01c2370c0468d54842b2f6c1cf87cf148e26dc4b696c325ee4dfc37485fb19d636dc070830906e21afc14c81fa803707acaf381f5032e08fc00d8214847f0c545f2401b839e10241f283330ce607acabc87ef2bce0c3c11f839f00361f3c1c3930118f623dc0709815060508fe9b48c3083d707d40cb81cf047e090412581eb062a0a1c1c382aa850f073c2d98ca10f9e0a1c89741eb8496090411f8435080e07d40cb8673039e146c0f58ca1192e31dc64887f7073e1f3c8978807136e326c47c896d27224dfcb618c950be61ba42be8c930bd608e41c841eb8496090411f8435039e07ac5f28cbf003631ea0f5c24b048208fc21a840703ea065c33981cf100e0a3cb6f8b751a3607ac31984f0851f0ccc63e87cf303a0a2c98085f318f223dc2be8db88497090411f843503ea065c0e7873d06220a3c9429221137a50ec12542ab8c7230c2147cce50c6633a2143c9b712da4dfc2fd82e4849733cc3198d02848310d41208311170109060fa8cad199218ac666423f83ea065c75e423b87e20f9418a82158c72326a0a3c7e713ea15f40a341f58ce60aca0f5cc99198a366466341e78c564f6a0e7c673039e512463181e710ba35f20f3c673039e512442e81cf18c647dc0f341c187560b945df8b9b177a2f1c32385fb189506860e08a9506da0684c0441cf98c619cc3b88825039e07ac27185650e8a4abc907858301be083c42e81971b0e609c6c28d7d042a579c403849d03aa1454670875b1b0e358424286bb03ea44f42be8d830bd617cc44941f58d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee3fa912912ba251c4b68693197a01ec2428de50dd248dc3e281c4818b17ec059cb05184d02be609862d183901ee61f862d184901e6346879880b3008451f8765104a137402c87be80ab008419d87e70e8a1d94412805523c24e1403d807927d64ff44a092af01662a044fa81e92a1e471c0578021004a01e49fe8055147e02cc19d882513ea1f9c9c281e30b0a1d943a28a810e6629e48f0885b27d6250403d885d018a5d243c38efe818b07a419d87e728420914a0483c7102e3172059c76500aa216c8f08745270a2094012807927d6250495793fd00f628fc42e833b0fce02cc22e84a50dce1b7ca109409078e0312059c745147e4d64b3f802106762a442c0873314f208141b29288815f25ec332407980f601549c2876510b64784012885d104a01e405780b3255e54dc38940b381b628fc3f38745015a037c09080e50166116428b40e58e8a117c39940df94820f1c40b8c6481b7008451f87451522160452e873314f202b49ca80c5902e39da057c02100f201ec02a93850eca216c51f91e106761f9c3a2882508ba02cc52e8733015a02bc273845b14ee2e44a10824525120de440b8c6d027e2d5472986648167008419d87e7053a0a6c1e2803502420dda057c7e70e8a1d9441287330b0e116c0908e9680f30154012885d104a0cec03c407b80aa1d948f0802510ba0cec3f38825172e01e64fa967e80ab00944249337100a201c03d87b900f21eec42e833b0fce1d9441284ad00aa5144a21830b0166465c28680af2922365417283792732089a059cdcf28c102be03d8025100e20943b2885d109201e499b88050f721f9c256805528a2510c18583d90a1a38ac6ca8e9100fa022e3478de080fb31845e44055a66e1eec3f387450b4e16ac23c8473027a015439983d909ce067c33282e480f7201c0f486150cca01e62b58807100a159425580250f0e212499b87bb0fce1d94412805325ae015428380570b4d015601087e7053a0a6c633813d0b56514464482ae80a73164012c765104a0094029805510a647ac8fd83c50a0e015c05c807680af0a8c76d405580a61594a77805510a228fc797857d2cfd015601080530ad615b42b2802507ea53bc3b2833b104a59a493b87bb00f20154049807b0c3a52dc02b83cd282e141c9e9407b95d634bc6874055811a015203cc0532cd2159433b4055a45658143dd87e7104a01e402a8d3f191d01e609f967e80af154c0ee40558f760cec1bc8055079a073428388bf0c2a061a02ac02107ea0cec1ee98350aa60a7411381dd08de055a029c33b0fce209403c80530b8e47ea029c7650e8a1e3c03c879504f200941fa94ef00a60154219805716b9015601087650e8a1e3c26b879504f200944128ad307ea47ac91586152bf2015438289752e8a1f1c289849914f101e6c32805280ab1d14569805480a71d143b287950f1e09e401283f500f20b9460a80c900ae47ac9ad805280f353bc619833b104a201c4fa8c210c625aea02bc82508620f141e393d72e8a29740b18f2f102d0096010833b0fce1d143b28825004a01e402b402580421d9419d87e70e8a20940128079933e201c52c8a8900b31614721402580421d9495487450f221e5426a8825004a47ac93b922b276a52243dd944d14e65a5c03c95a308de00d40cc8e16804b00843b292a90e8a1e443ca84d50ada0cecbd987e7104a10cc79c802522d61f2ca26885100b201e46ff95a30b5a01da03cc02109aa0cec3a2837706ea09d42d28e530e0a4d2c55b8139043a00d455e8a73053a02ca02ccd3f05460dda012c7bb004a47fa02bc02106765ecc3b2874500ae51dcb9f83db0d3a5d14706873129d2037c1ba82710656394c3be85a50f1d015e02b87e70e8a1d944128a7300b220145c84059804220943b2874507a61ccc2728a7306765ecc3f38ee500b25ba459a8327172229fc08e88511d12510c2d58077920a07a202cc0210e8a5d14a74837706ea047413880350656394c10e808b1c15015e3b2898f276a02bc93b87bb291248ac99b91eb06765ecc41280590ce6015a02cc0af266e523ca44833b0e8a35d402bc0211c1a5d1423a94e909560ddc2378cae80a720943b287450e660a742d983c523d648ac02980c500ab35d433b4053a3d616ccc1240258e8a209433b935b255234dc52e8afb053a00941e280c5245635d2012c82514ba0a6c173871909961d9455692a90e8a00944028e511ae9009619d87e7104a4b3406f8e0c80471d94399402181b628a401080230ea220dc01180db1452015c029885d1c820a44012876914d900964f580db145228841cf802310ba390451887fd1702477c4e2896d0fa61af44fe4023804628c44ec89eb0042039403c807700f601f45108e4107620e7c01289e507da5cb465589dd085e274a012c07b00f2036c514802107620d7c06d8a29004a01ec1ba8879044d008e4f580e500f201dc029805500f601f451083b1073e008c426884b109241642538058804701ec03c83b114425dfc50c802101ca101c06d8a2900ee341c8aa832b142610c4771957f0dd627c43f38b828043008401189f107be036c514807900ee01ec03e89eb02ea27641fd89e5072e3904072977f086a28643658b8082eb27ac010802313e20394942890b11c205d4bbf843514321d645c0417580423904011c0e501b628a403c807700f6) (ReplayFast.packedGroup 6 0x21fc43288ad03221382096c28505c608d411b8bc4824f049c3c387dc824f078438487dc81830fdc0ad88090e861f9441887bd07f2208c09383c511ca184c06081410dc22c940178225043a14443c3878d04fa0952060c61107ee056c40487430fca20c43dd83f9104628ac2d7812d08da07040158ce301823bf4128822b058a1dfc13e41c18f7a00d40e0821d03c2492c589421daafa077a0f0cc710a0234d20e0c7bd295a5a64102415b8d6a175ca254127b06a0f7414e851703c246740ad821c81e70fdc00b820d107600b406e835907f21d0c411836101e6202c41d867506b20f7c3b181c128a20c2c19586ff06c632241e281df1b5a1cca079c7432e0a5d343e082c51bd61b54781402d8e86208c3f280f30f960d0412283c306960c7406e820d07ee005c1fc883116520c7c2d585a70282049c04394c5005a039a18fc35910761f2c1a08245068a0d2c59483c30f8616bc1b186131d720d9ca628de9063d0d9e1a083591d720784a6285d5063f00b410e831e805b00b4671847c86c719d41858c892fa103ce41187e5041a0fdc06e8359002e0fe41ef87430afa03cc0d0883106c2297479781c10f861664ad794511e520cac2868e2f19c614fc07381de83830eac41d89a5119e070412590e9223e2b321b0c345063f18ac18f434b8b020d0c3e5431d87ee0fe43f2820d01ba208c18e87cb01e620ec41187e50f9615f44d283590ebe233c2038845138a23e40d08b89002e499c1a2862b0e4a4b5c23c87890eee1e1cbfd85112afa26fc2864345974e2dc4b968c26863b0fdc06e8359041a0fe41a083eb002e0c7c3ba83df0c562dc4415911e824f1ad40ee40dd87ee0fe43a187e5052e1da421784992e1260d43de831d024e2e24b3b80dc863b5c243de842f01e618f424c8e6107ee1f944118b292b5a0c72106c20d170210bcb84863d0f7a264419340dd81ba0c32106c3f707f20f7c106843316fa2ecc5e5831105020e5c19788e9171a310461d891119fa31141038bf30faa1cfc94e420d87ee0fe41ef9835068a49ec1f5885d18762df45d98c450fa2083418882810e720e9494e832f17950d163f294a5064d0ca61258bc704960e945cd43279c422fca191c74322420be218fcb9f176e0c645b4431d935e31b42d343198ffa367a17cd4fd05f20c7418c8ba3181a0c8c18f8c0686471fc43ea83a5035216cc78b8bbb275a0cbc4e288ef11f225b49d19283102632a411786e906a60d54ba496e1040e302c5019510863f1f542ff8b8717750c7617c8c050c96301a17ccc11180a0be442e926707f20c6421984dd003647ac9158c03032a2fd46048c0d0c8a302c2bb96428633301c18bc1ed054d0c562718606860746bc99342bd857a51820cac1e9032a2b62180cbaf135a2f7217fc68f22110bee0838b0684171f9ca5240758fa21fc420783e106620e942aa8d0b00ea52ec163817912262684105844d2ece03f4379887485f3217447842ab8eca0aaa174c7651179024e3b496f706761f9c14b88270e8e22f419096bf2dca4cc404980c52b8e1f2c67c830685cf0fbc9d59297225d0b2e99b984085930fbc530912c858f0cc420783e12eb228220aac16b1c220552159c7290e46041c4a042a79cee05b61538b5f05662d145aa82c917020b2c5a68655085a0b848f68b49138a25b41638b4107f22d6c0b687f10fa62d3cb668b4a85c30cc41f0842485972d6c1538b5f05922e043af928d16aa10b442189c512da0acc5a287f12ece44b43748b5127360a9c5af8b5905922e041598b45085a47644e288f90e362d1a164c2c9054e295a164c2c716820b2c16442cd8ea24e3465c830685970fe48aa82970ed2398419096bf14062bcc65c821b1a724acc353981a85930b1c5a083f905661da473083212d7e50f465c8e56858f0acc5a282a716be0fb41648b570fbe08345a38e3b11d6448c16342c996b61d243f182b3168a0fb41538b5f168e5b044e282c78cc65eea159cb5516960a9cbf28a56855f0f7c30042aba66e5cfc3f388250e8e29cc5c842a79cee21745aa82ab100e2d6c5a88b470bf60e7c15386151d7e43b4a7783aa854f2d5442e82a685571d9442e8855080e529447892670fce0aac5ab8b4502da2d041fe8dbb0d450aae42e82ab07f223c2155c85d1d7e2d54153d27b169502de97a912c8043008405b429f80421962093c021024d0a66010871e851f008478d428980420f3a079c02101e50a1e010980e808b008402242558042394a122c0211a61090e010832284830084194423f80420c7211dc0211d8108e60108ee084470084716421d8042319a10ac0211669083e01089008407008418b41fb8042115a0fac0210599078e0108a54839f008427541c5804221c20ddc0211bfd06e60108aa4835f008414441a38042068a0d2c021152506860108a90830f008467d417580422a2a0abc021150d03960108a8481bf00843b640db80422a02062c02114fd02ce0108a7c8127008453d407b804229e202cc02114ed01560109194806b008401a40538042024a012c825004a01544268847147e1d1402c8053004207a45488a5d05ca19da029c021004a01543a2884d108e28fc02c93370c8a21743b2882500a62a442bf80f30b022974399818914e600d426c84ed015e031405980db225201ec4368b6b13762ffa06dcbbf16e230a452387cf2f8d)) (q (ReplayFast.packedGroup 6 0x1cca15fc69b0d2e0b6a071c0eb1e66038c15f8f8704f6083a16dc23d05b60b747b781d51d250afe12984c300023c74136820f88963d3a000c1a901fa01bc00081639d26075409dc4451edd0006027869b0d2e0b7411e88c9119a21a4446800101a9038e129808d011213340758f330d361a64920815d02c64de47758029021e16cc75980e300763d3c1078a751f0e3c74261804f057e04ec749809b10c10afe34d873b12063dda071ceb300521a5c34a82bf1f0e09d41a78f051e3a0d3418d82d905ba038c74942bf9d663bac0fd8983053f225ca0140eb81d61e347c5424584ee091214cc06f1c990a162d9810d00de05ec14381a500a6357c7a78f8704a609c478e8f05050a3dfc09bc80f09861cb40fd40078076164c7269567129e254c003889724160e8c09b42799d663dfcab58eea81d73dec0758f7f0d22005a0c3c1ad054d03ce34d869902c2058c08781a910c2047a075cf2d1e9e3dec037869b0d3205fc26780eb1f0e09e473e81871d2604240258e710072025c14c8161296e043c75980f30b12186a14cc6990b6617442ea8f831eee2c84a3d95e481d705fc07f806f0d361a6413384c105323c14138805314ce04247498e71009600e4a34809701d63d0c430429984ce00f40758e2b296e3bac759821d27de55ca142c03d0d2e1a5405d80eb052a24c213ec1a9229a16245464245899a043402140bd9182492434a8dcd2be639c427780bc843b1a6c34a834d042507ee34b8695101e099c26186f883171a6434a859508d1059e07f8dc881d717547bb805100de02ec25b961c81a703fc07e8f7b1e6609ac0f140bb8d321a5c2d985d51eee12dc249406f82d63b440b88eb3023605dc7a781791efe01bc0b38e5f0d321a5c34a94b701762a6c2d985890b423ddcabd8f728027149c00940ad8062559200bc017043a09140d480ad1702034c61887cf01d630d4331885f264e2c2c4e286e912da5b0c5e040eb815a2e0406983210e8e1da412281a9104a03ac2189399246a4cdc49c8e0913c65a440a0837d0d6e1becb3b40eb978209145eb840d163e08744da8c310f9e07a4069801706661fdc98093190d02268c39a829f1859034e12281a9043a2dcc0698c350cc630c41818a4681a702b45c080d317ae0a5c5b98769002e087421883d903d230c40c48a47136225640758c15100e15f451f84050d025ecc3a281f481d730840568b81048a087432e863322521c1c5f440d396e63084122821d081a062c4ca9221137a26ca056c0eb17ae091420b80ad186a1d7c10e8c310f9e1fc4b468b730522005c42f882705b206a461086630c662fa452e867b221902b63b280eb17ae209c16c82450352087461887cf01a630545e0839f20222dcc3a388bd03f62ea41d582e717d24d6c0e08c2117f202b4ba341fb843a00946d740d3986203ac5eb880703d215f451f8ba9074a08741f787cf0eca209c122841705b206a45e083ab20222dcc3a3829104fa216c06981fb141e296461787e9315a30b2069c0eb17ae209c16c824503522fe405680d3200e40041e381b11fe109f616c81a90cda353c5fc80d32006213480440eb843a281c50580eb186109166108b55019209f43378bf9171630d432285b3043a206c618986d0fe20ef4ba8863317ae27144e18be911f225b44358bc1050a2ea47028a330dd2130c12292a10b1a0f7c2bd8d9b1fc610a49d042858cde2fe43228b8b186a08746189751138621ac1de8bd71bb6291c5b9427d8192087413e8c35050a2f043fe841503d230c43e782990d8230bc3ab93e72d1a1ba43758b730dba30b214ccbc118620e7c10e827d002e217c61a841518422ea41d5831321de0c3c31092a91c6d0a165b0827d81922d5410e8a071416201c26e97a518622f5c5c080eb81d62f02122cbe9103207a211bc3f722ee00b211ad7a3054d08ae3238bf6844b10545e3421d802e30ca106d3ff042508262c9942a82db30540578a25183e21745e9927b02d9027e39c87d107c6103c14187570dd647646ae883f27da270c2298971120e4c2c35693450776104c104809f0672601a0f0c7670aca138c74c82c5147507063b88aac82db05b460a419195de0a620b6c16d17c905be1fb972882db18ac60940b5988a30d45e587f7073e05b45be8191176602d46ef832f07da30ec3f2897709ea118c47989ab225a44ac0b78c1e832331145e5809d29fa2f820b6cc451c3e377a05acc35016a0afc0b640b590f20f7c5d98c45074a2df41fe81910e4e1d8c3b487790eee32cc620835923e646d405a87f30622304410382ad11ae1f4a0c8c87907fa06445be83df0fc62ecc6228c2b03823864bd692dd15ca07e410386e90f0e1e2462085110fe602d4abe9767060e26a41ac88db2f11070661a8479199d064661a851708f205b69008c1082830c8414697ea825b21ec4d087d2824f10241cb978c81e7219ca9c40dd8cba604a060cb63074a2de203cc16d03da005a016c2f906460fe41fb8017041a03741ac802d068a03cc1b080790cde5c1203cc3f702b60eac40487ef0f761ef43f288230182173c6a385d90b4e01e414e83c503ba5314b3d946080f30fdc5928d8106b21d7c00b87e50c9620f44e191cb138e23843a1883107f206a41da882307ba101c0ed8127061e0b143c697450282043c03c812d03221a343479014832300e404b88851106) (q (ReplayFast.packedGroup 6 0x228492a892512d6231c026806f0096021c0c08f4f03f63e1c027807304be09641318f051e3a3ccc0fc86d919e2267416c82ef1ede3a4c0da8ccb00160352035c5bd1d75013e34d869500d603f407b8f331ce259444eb82a104223c12025c03f123a249c0208eeb123e253c231804b009e39c405185890be60004768806f189e4f4c34680591cea5664304829b0b760f547c1404f807e2474493804100963bac4908883123e22dc03780f70be6118c34695b127a607cc04a81a90669012ea0b8eea808322840008ed1009a01bc34d869917c606ac08a87a50b6616f44308f831eee025404d80991d2639c42a2810324ca039c0ed8f6f1c8a3c7417791931e663e1c07e826500e50076493892500023b44026806f0d2e1a542648aa704a601cc07a81011d263ccc73e8d5f034609c47c38f1d1e9e0a5478240138b1261ba000c0011ee600fc34d8699003a06a40208eb300263e0c0eb81d9039a3a4c7b78eeb009603c404d8113126a218c445840b2aa1010600e81a900023dcc72f86990d2e1a5408d94b70b66004c7c185d103ae07640e68ea90bb617847bf8e931ede3bac7bb84bb01e2026c3d8892b1236247c44684692aa22accac6858905b23ccc78e914d14222b72009c683003a004c77581cb039a3dbc7c1804f1d6652dc06b85b300823dda027c01d00263bac0e68f8303923a4c0008f73009e3dfc25d806f0316247c45b80fa802700047b9804f1efe12ec0098eb30b2a58240c5401380023dcc0278f7f0976007434c86970d2a52dc2d980131d2607547b780d71eee1ec4495891f01b3164423440d7a96e035c07e80ff1e663dec263828481af52dc2d980011ee6013c7bf84bb003a397c13e87e713fe0d742218f4e802752dc2d980d71f0600047b9804f1efe12ec00e81a9007e01bc72f869b0d321a5402580f104fa0d1c3f380131eee17942ee89ff19020d747828f4f04be083206bc0011ee6013c7bf84bb003a01bc34b81d71d261fe475994b70b66178400a8f77129a24a43d8404f803a00047b9803f00de05fc02795d11dd6035c7c181d71d26012c078809b01e5035e0bf804f2ba23baca5b8eb302c2043c018801d035200047b9806f01ae3ddcc2d84c90a360f4474981d501c23dbc57784a90839035e03786950b2e0282027c01d035200047b986990d2e1a542d985d10baa3e0c7bb84b10f6224ac48d891f111a25a423384ef00823bac0278e932c623ddc28d851f1e763dea027c0f11b4101060008f7309621a5c3d8891b12d200740d481c903963a4c7b7852701b1007600e811f1efd007600e93791d6600047b9806f097616540c5891f124e253c44f86092b3616cc8f28eea803b4de475980011ee61a5c00e8f7f09761a1c2ca818b1f0624744938929113e566cb688eeb021e479466c85b30f623dda00ed3791d66013c7bd80011ee601bc34a817f09a622049af85d5021e3ddcb0980a0800300047bd8041003a013e34886891efe237c7c1401d803a3bac02093791d6603ac799804f1136314c225834707563d3a027c04100023dec34c892d009e4d7c46f85b30baa3e0caf28f76809f24b402080011ef603ac79986990d2e3dfc25f804f1eee112c2498d0d1e9d013e0008f7b1efe12fc497801d00824de40758f33020209e42d9931b0a36158200ec04126f23acc01d80eb1e6600047bd810100de4bf4a2091e51e9e3dfc2d9869104c612fc14c895512a6231c4b589cf241608740fd8f77009e3c147c3801d1e3901060758f330082072c09d404181d63ccc1718eeb00023dec0208f7f0d0a12fc0d480eb1e66040403780bb03aa3a4c116852501363acc06b94b7111a16cc4a88014817704ec799404180823bac05d80e2808306a40008f7b01d63ccc34c93a50246612c71581c91f062a6c7b785b31d263ddc16f95e528f6010205dc0eb1e6602ec04d81628177044c01d81a901d63ccc0008f7b020201bc34d869901763a4c0eb8f830d12059c8cc88b50b122184028849b1eed02ee0008f7b01d63ccc11682e2800300047bf80bb023f510446f8eeb1f0606c415340bb80023dfc26680bb191200047bf85d10d063e0a05dc0011efe02ec071cc831d6502ee0d480e31eee01440758f3301fa00047bf817f00de00ec0f988b51252232408f85892b263e0c05d81612ba203cc0188eeb157e026473840bb82fe1a6434b85b30176124c24b8f8700e2149c15f8e931e3a09bc10b411f80de06a40f988b7112e22d4494817f0d321a5c8cc959b021e3bac0b093a5039216cc7c18e930a4e125a071c0011efe05fc266960e800313340758f3301c6047c000818702fa083a061c6990d2e12d4061418780a649040838eeb030e3a4a08fc03b00723acc738817b017f042c029400180023e1c26180eb1e6609940d480e301fa13341738f7708aa504c7c18687017e056402981071d26012c2cf40bf80de5884749804b2c3100060758f331cbe047c0008f1d03fe3ddc05f82e704c609747a78f0502fa07e451e8abb161e2fb205fce5f0d2e00ec01e8a1505b63acc78286d7006602fcb4942e780a203f403786990d2e21a449484930b720b8e7c181d902750b6e01e80391e0a33fc73841ff88aa14dc35881fe8003095c000411f835203ac79980fd00de397c03884b51eee1154a0985370d623e0c34381ff1e3a0afc464811e83ff57fc36c81ff0a5e) (ReplayFast.packedGroup 6 0x3dfc02c807f11460004768800b1d66225c00482091efd00260048f73009e133472f80151d260074074804f002a3a4c00b86831f063e2c0ed878d0175007602780151d2600cc7bb80011da2002c75986990d2e146c29d8f830b7e125c49988ab1665005634c869b00023b440058eb30222015402680151ce2025c43188a3111621840198f77009e01bc00e8049134e54f452185b3090e0b643b5825304623c74124942100563c14025825f1e660a3c7a74049801a013a00ec0011da2002c759811100aa013400a8e71012e03bc027800d003900ce00a8e7100023b440058eb30222015402780091ee6013434d869908aa56ac7c180332bae16cc0248e93012e071c923404980b600247b98455002a39c402795ab1f0600ccaeb85b300023b4408396d309de01240d481c31b823baa02dc0151ce2013c0048f7308aa56ac7c180331cbe03b407c80ef2da63ccc74985012aae1aba024c0011da201bc74d867e80670004768800b1d66044402a804f009a146c29c8e9301de025c0e3801c802b00247b9804f099a397c284810b010a2bd2005c0091ee6002c2d0818330de013a005cf7f00160054738400b80b6016402780091ee6000476885091b9a1f347bb8eeb096a0124005401580b60054782806100b60054782806300123dcc0008ed11cbe1a6c34b8f4f00ca3e1ca1686b90066116422a8e3f147a3ddc3e584b500162aec4988f1d11a2613a032c05900de1a3409b406380123dcc72f80611e9e099c13182591f0e3ccc78e942d00620ada030c369275d00560048f73009e133400a825d04be3ccc7a7810d050d0056346805900de01847c384c3026e3d3c03189530029018e02a80091ee6013c26680011da20134037920b15aa03b41438f3280c301847a7805900aa013c0048f7300023b44026806f1cbe003407b80c302aa3ddc1c281ff1e39018602d805900aa00247b9804f099a0004768804d00de06040dd81a501da3ccc00680c303e63ddc05e88b680b7016402780091ee60004768806f1cbe1a6c34b86950b120184738800d0d1a03dc02d8a8d03e63ddc03884c3116a22dc74d84551f0e07fc46488c109de564478e8f0514be084c7a783470f6501860048f730b12016402780011da214243e680611dd501662d9805880c31a34af0806d2311016e25a80610015016602780091ee6000402d8ed080ab013c0048f7300023b4401d803d0072019403380631d663c14738800d00b23dfc02a85890d1a000c2d9805b8b7616f47c1815f1eed01560048f73009e00ec759803d1e0a00e473880591efe042c2848697142a13340008ed11b9a088469e87b71eee01541d08f870b7a3d3c4078b0c80b3042c26681830b420884029404f9ef601063478016803b1a6c34c92e080171a6434b85bd0925002634c86950012002c7bf84bb01b1004eaba945700d5002e0098f7b00160036000800d1da1002e0058eb300263dec26980011da200740238f4e803b002c759800900023b4434c86950b2e11a43d39527195212f47bb83850b663e1c8c98f1c80271a6434a800900163acc2cb8a96801700240378e5f0d321a540c1800b1f0e12f4233846909de16240098f4f30de3dec27c80ff1ce2050c9e5846b019600bc014834706d20a84063955d1e0a28b40448809049a3c72009c00b1f0e099c34a8699001212f4234858908ce13bc0c1803f00023b44026869b1d0e050c775810f30de3dec27c879b1ce2218cae7809b1d25002e0c1800b003a3dec34a86990012004c234401d803a3ddc34a86990012002c234858908ce13bc0c180011da213e473894171dd6573c0d58e93190a57d200ec6950d32002400584690b12060c72f942308d5002e03884b909623dec7bb80011da2002c006c1ab036606dc7758e932d2e3e0a005c183034a3ccc0058e931672083a005c183034a3ccc26b80011da2002c0dd8b1b1e9e003478e400b8d361a5c0858e7100163c7416e88910479002e2b4969b006657fa004c03f00023b44492891d124e234492a889f001612bc03884bb097212f42588f7f1ef63e1c7bb801d1e6600247598041020e042c7498e710366290caef82d905ba146c2208f1c801322840008ed1009a1a6c34c8111001221840d481b3012a1cec749404180023b4434d8697030606ec58d8f4f309e3c72004c0011da254f40048347072e0b5c7a7401d801612f47c384b91ef612ec7bf8927113e0004768806f034a060c6458eb2801724744508925118e249c01f80011da2002c7bf804100b23acc0c1801d01da03f407f80d3009e3ccc7bd8f1d1dd60a3c0b28f4e803b0164759803f124e002c7bf80011da201340378073003a3ccc131825704ca09747a78f1d1f0e3c14538836927f500760008ed1009a01bc493803f00e6094c0058f7f00b23acc0c1891f03c63dec00e8e9314ce135c7c38ca504c23c7478282ef284100760058f7f00b23acc0c1892111062474494803f00b63ddc00e81091ce2025caf6405b8d321a5c290849080b3249c44f80011da201bc645404b9cbe098c12b826504ba3d3c78e8f871e0a0b5c0fc86b72bee2aec1ad80590f9501060008ed1009a01bc0d581b3036a3bac7498f6f12de3ccc07e807304ae099412e8f1d1f0e016c782400b924e227c0008ed100163acc08885952da1002e34b80011da22474494806b1eee00fc49380411dd6)))) (q (q (ReplayFast.packedGroup 6 0x14242cb90f6802b13bc002905d000640e4088816902a2228445a88a3249258d400a400f801216cc002905d000640e40068ca90b12003c2a04015a0165a5c33f9102801f00242d9957f09a6000c81c800520ba187c0c290d3001a3fe46c9400d800a417494881b72d2e440a004c03b2d2e134c0029291054e074c87a80090b1231541ab4009a1ea001482e80032072549c1c190d3051e349a003c2f305fa001c0074003807601242c4802b00aa000c2d9800921fa003487b85a122024b1425f8a8c801b002487e8003007600ac0248589001a44042e690f90d1e13dc228804e8013000c2d9803b0056012c0248589000a41740b5804d0216005487b803f001a002488081830b9a184402990f904a627bc43484ef11421f346da4015800601540258049007616845c991010cde007a004c4bb096244042e690f88007012401d80032202060c2d090f7002a1a3c87e8009097a12c488289f321f1002600191010306012c02480150d1e43f408584d300a6094c2d090f7007e00ec0158589000a41740b5804d10ee01cc446892700b213bc004846521f2113cad540598006440400a868f21fa134c01d802b0096001482e95cf0f9a404c80581bd20e5005602a80c88007015401d802b009601242c485f3001a43dc022868d002a2d540018673097e2e4c87e4055809600ec002905d1f2206ac9488a3520e5000e002905d16aa000c33985bd263643e200ac00d21ee012c00a805900aa441202cc26504c2096c8599091213a0b040344055801a43dc00a868d009600142688ab925220322006c5f3007600ac02580490b12001482e816b08c612ec00690b30212015402c90d30302016c33481c521f24b142de84512312580483984ef281d016e882826104b6424484e8369160100ae07f80f121fa402c29d802a80b3012c0848f9104ce097c12c91052122427416081f905e22cac8c7400d81fa0154131800d21a5015602580490b1200ec346800520ba05ac0269553117600fc0a281f321f206a43629290801b099412e8257212242741b4800d25dd012e02580492afe162401d80051f22060c2d090f7002e1a3c87e84d300aa06a4241929080ab1a3c87e84d31fba13f4002905d00aa41cc08a80990c76220c43f88a5124222b45f18009032616cc87c863714010156b4b900b2c6a220c49080091bd243e2028c15f21ed013e25c8465123e24f42b140498092012e880868d002d012630a803b1f22173c235403ba20600ce3418016806313bc2848ed71fb900a607b80291fb900ae7c880fd01ee03c48598fdd2016573ca6285030a160baa002c017000a1a0c881400784ae4272002c007000a3c7c87a817d088a53a4859400580920a9c0f68007009e00ec87c8005309241cc307802b0062402c02581710065012e0f988b524aa0152015c007000a6124839860f1e3e43d4027910102f207cc45a92550056402c04d87eb1566563416c90b3213a09dca6f98008057075c1534005807643e4003804f21a605dc0289101005601642a281d72aaa34b49328df121ee5b5c87e8fdd0096017c0024059807643e402891010056001c027805d296e012a028d0d302ee00ec87c8007009e4e94839805103e622d492a8031201601562af851b30b500c626481d72aca00c4ab84051a74a41cc2648007035206b4ab880ad201500ee028803b0352237a01dc03b21a601449d2907300aa40e4089817102fe013ca5f81f323324a6445a88b90b1249546269593220a43f426b82752b16014c225900b020a42ca01dc051274a41cc02a9039022605c401d817f000e013c30781f3233222d445d858924aa564cafb90fd220a562c4e78e0104ca402c129909d2166299c17796a080ab001ca5b4051800e52dc88084b502f20144003804f2072012cc2490730c1e07cc14f88b6802b434c12f80148097440481c85930076434c22590b302f2012c905924311360aa2025d0d304b2097c84e909103f2466c6ad4015802a4242003c0550096174488085e121f2013c34690d32072440425a81790b66001a02ac17d009640e42e891010bc243e425a805102f216cc0278055035207340ec907321ea0b3c0898445258a42cc12281a521ee5b5c88280a105aa1bd46fe40558b6617442f090f9220212d4025903922021a342c99567021e4bea025c11b0bb6178c7c8804f0b66174488085e121f212d40258a110b124de40d4868d1519013e07f80f701e243f47ee94f92015012e0bd811b02ba01260ec8d5a806752dc81c402b897e004ca0990fc80533e4407f80fd01e243f4859900b2b9e55f43a98503057214cc17594c4802b434c7c8825904c6099c84e90b3220a0adc0188014803b0cfc1ba40159c3a50b415b833f027a0dda009c4b5097643e422a90f6801b441455d81f90d6e09bc7c8810f02520494839905d001a00543e5820105ae57fc363910121f206ac009401583f24414137800d04521a9455d8f910d6e049482e898d207200a42318f8f000215c43e4858101ca57dc0a491012dae43e4a4385bd15fa296c699400d9f222aec4c690390d6e049482e8169021e00a40fc8207072a118c1a3835b06d6160407295f702924404b6b90f91ac604d428c84510b7a225444d889f1252248c4ab87b108d20e74305400b904e208c2018e288013114425884648003013c00680011da2002c75981110012) (q (ReplayFast.packedGroup 6 0x134c19d87e7104e060c034806b00a661bc08582a30dc204f42e9806f1a3e01b400583da80db1cc414e829b044501ae19d81830fce209c0358731053a0a6c036986f00e304f42d0822280d70cec0c184d30fce01ac037861c80d7009c0358a2e80df012430f406b867601440c18069004e134c4138769052e5ecc18393cd239a29a4005861e80a309b4134837480171f9cb8c87a110be000c6a0800b06d20a94028406980ce078a013c33b0fce209c034919726e20644398806b0306507c013806d8ba656fa035c06909a60cec3f3837706f6061413982170c3a371c0ab406986763b3403483d309a6060c035874704825b94169821f017d01ae034818307a6066403582a308665ca419d87e7104e58f477287a1040a217c1b4806280d701a4a0f8827067613cc0cc819b0fce00d415185d3156e1e84340406989a60cec3f3882707b651dc398829d1d9a060c30f813d0b42088c2e9861c80cf09dc562406586760dd421780639a0e00c608694c28017000c75e87d714820cec153937900c6002c8cb96f700622942031c3db1d420a5c018400b80063af43eb8a4107a6047400596ff0d5e341a030c4030005011e200804680bf385420a869e80bb2e043d184111795016ea4496f706762e0498198391b61014601d8ca716f501262be8a58807f1c742444007ac06001a011c825004500ee015803b16fa36740248b7a807700ac01f803b16ea4b5c67e8b790dd22ddc3ab805116f606bc01480c10cb5014601d8b7508f2330c5b58b790fe233f45bb92d70dd200ac01f87cf2ea217144e28b6f12da15f48a1403b805600ec01fc6450cbe5c145b5403b9dda01445b58cc308e611b423187c12e9a1d9c2718b790fe21a943a2882715f61ccc01f8a3700122e0414d81a1007602243af8035107a3c0c1a189c70dd21c1436a92690f964c2c3f2873516f501662c4801c80a32de43e880170eba00ac56789c512da2d94346937e807f3944ba6402b80a230ac6138b71007e159427191f318461ce4b8286450e8a016c02c802b17aa0d1418a8b8080b70f7c1f896cd185100ae2b284e323e6308c3a2805917aa53ec0159623185101663e897cb081e30a40b996cd24d2078201fcb7117ee0144615875d007e30a4b66801707be309c46a89c511de25b402c8c13225a016c01440598fe25b341ef8b7100b2016e1fb8bd5300a2efa02cc57d07be2dc401487d522862efc1588c22807f2dc45fb80511856309c3e7803f177d01465b880171b3a30a46138a47136e26c44de88ef12da451c437805080ab100c012840480a32efc1f8928500a200945ea405180521f6c197824b07e60d44103913d186e44b40f69355182e013611a8b808057209c3af87570eba2e046128bf70e8a1eaa014c013009a2e72009cbaf005600a45c0801317422e9c0028bb30fe25db44e289c312da21ac0288bb10f9e1da45238b6306424d343748329102501465d3800517661fc40098ba12eda272c437802b00522e0432f80170c522e8cb6683df17360eac1948a49082a136c187802d093210bc6eb93bf21b1013e315801680532e9c0148049176100a60028bb3174e004c5d0865f09be1d7440e8419234e271c0148ba30d7a2d8c18890e1175621e41ef8329078101360028df480573cd400b4013802e00ac5d880131e690076016807880272e9c00e8013009d00160268004808f262c00140058096005c0028b812cce1eb45d3862d294a2ec2002c017000a2e9402580511742193c5cd880300aa2eb424683e912fe48944a589c122962e7c5d1927b008d01560258017173600145d2922b08662e745d3862b173e2ebc1458387174649ec5d84051a4622014055404b862e005a002c807009a012c5d891fb133e59a45d380510fca15f4002872b0261014600b804f8c522e8a026c017174e21743168bb080972e9c024c62d002d011e5d8802b8c5a2e9a00ec01d174600a61a48016803b00a42b296cd0fca3a641628cc3057a55f405283fd08da007414d802b0069004e27188230e9e5b343b3974d19860b147818013011225d2020cb0b147a050201fc7fd2e9500561e2801480771e0c3bd40378faa1f62018c72f056500ae413834a8053208c4c3401f9506065a00ec7311a5500561e98288802731a4628400f8702389a006c0d12c6e2f62004d3330a19001e1b98143005e61fc00e40058eca20943f289d10e86069c09840038052000c0048e308007002488080032072001c2c980092202001482e8003207204440b48f912ace04cc65484bf0976130c25a8013112a06a487e90f7220a43e435888a10a6e054c0ff909d071243d417d9290800f0024880800520ba000c81c811102d201342d98af10b7a43e400681331136001cac2955300a243f2003c00d000a41740019039022246640049101000a41742de90f915e206a494881ab036a151483990f5000e4baa006c0092202000c2c990388013002402090fc8013134c0049073000a417400190390356005c15380290d06440c00690d3088600dc87a81db2016026c00785970c5218d487b8d152bd600c428d90131fb9003e00490730006005c3419103000a41740d582a7001a434c22190f503b6402c04d903902d206fc1cb839f2cb62e64694400d89a600240019073000a41740d580472071002600485b3000640e4002905d001a32a400780151fba) (ReplayFast.packedGroup 6 0x3d72010c3e106620ed4006834700961f54411802d0ea201ac3fa912d134626844d5890711da23d443789ad170210d43b9828d075601b420480212506049c0a5822f15ae022a036cd9d177501ae1da800d009601960b680618ce21c42016c85d00c9008620489de801b0d1c0258329002e01ac3f887d5001a5d9c4d091231b4a2e0401680610c422694325802127ce2efa030c347009601ac00b87f1001a5d9c4d09123005a0ed46d28b8111aa0ca43ea82bb242a5eec0368021177100b602f8015275900361a3832900d61fc43ea86e9001a0ed404e82c713da27a41038075236a2f0a006c6e9068e012c194801700d61fc400687570ebe1d745c0806d00de12640108bfb17ee39840308629016200b2010c1cf004246cc5e28c2507be0c3c20a864b00b501be5ed939b1de901b600b806b0faa2694036816d176a17ec5c3406d868e2694025806b0ebe2e043ae83290756005c3ea806d177e2ee43158aa9176d01b63af8b8109320a5c2178757002e208c20a8b8721b217ec33a8c190e8606e412385f0801b0d1c0258329002e01ac3f881a90faa01ccc11800d0bf606544d28c13177a20f419789c51a3223bc3158ca917ca5c8c1a9400d868e012c035801700e6608c374832903521f542d9806d00de017c5da801517b64eb419786eb138a346400688ef19525cea037c04b00d6005c03985f3104600b417c819b0fca15f403780710f960d040ba407180de012c016819903360be42d9834700d6005c03985f3065206a43ea87bd00e2127401a829b00fe0cbca638d19138a32a447788f906aa5decc2c407f8dd2005c5df8bc50dd62f0c96b80798c562eda039c7f10faa44ac02889a1177e448c567407182b65a72037c2f90afa1f94025802d03360d1c19483ab002e01ac3f888230c4220f44e2896d225617cc3d08619262a1af41e682370d1e021c745915f14a60ad493d850118e101b61a3804b065201ac3f8882327362024310883d138a23e44b6912b0fa617cc036802d05f21f942be87cb0bce128411d406d80d61fc402f8bb5250608bcba4406b8d420c9c05a927a80d31fd42bb8c9c80cf2e1c5da406587fa317c001406387da00a2030c2c3296a091c54e405ba24a2102029cebd00c1014620a839f1c0d0126868884d219101163b991b0807f205c0ef82a6807700ec5b640279a02271c90a40158c963b9a005c64f0455001e003833b0fce002c3cb8015004e0234024803f027e0dec9a985a9008a009456d4049802a001ca7798652f9d00fe19d80071b460f6c3cb8f0d156a1d1cb7e96831cb64cc43b185a501461c1465d84cb0445009e19d800700161e5c76c80910112009c57540158676001c00587971e2600540c180270112510c0058d06804f014c0dd8f0a802b0cec003800b0f2e2bac74a400b801600540c194ef000e0cec3f38827004e171c0018ef903d218441208d40804f009c005801503060cec03380070fce209c30a830b2bf2166c6bf8aa71a921f2c8cb896f26fa00fc77c8016807f0f54428867c804f0054005833b00ce001c41383db28ee1cc414e8d7f0e6e060c3f389732bf2174c0384015800e619400b400b86760ddc03380070fce002c3b297b3004e0ec49fe9745156a1d1c00a878f22d61c12013c33b06ee019cb9f974280170cec1bb806700165cfc1ed82972e85002e19d837700ce3b3c00387e70016009c9a9986503d1002e005802786760ddc033944280170f4c19d8377000e002c2f682e50bda020c4b7865716a9002e1ea8678800f009c0058007008900c632b82a6804f00943f38ee30d01001e19d87e7000e3b8c01280490a81005619d87e7117a031410c982f2dd1001e003833b00620f6c00a8827004e1abcb73931d043e042c12a940e804f009c0038ab5067600c41ed9197002a002c39380b1007e29041ba811d043e024c21e81cb00d20864a108aa12f0500fea0d83b0800f005419d802700b600fc00383751c1e53a413d876e800f009c02d803f00160cec01883db002a49040379197104e001ca7b852f0bd214c4a7a4007a32e10f4531833b0fce14a45768307034a019ca748006807f209c01886af06760f6c8cb80150016298c21e92410e6601bc01f805100d6383a02dc02729de0cec018800b07aa000c4828d4080630cec3f3829705221c8c02d8375006244d442f8d0680b71f9c00a94e90e461ca41d8827b1ade1e4200ac33b0fce0234043802700da1cc414e829b052e036c072880900b6056403183d31c1e35fcc3885a500ca060400a84e908c259ec2ef81de80cb0a44032406382b20cec3f380db10120a7414d80e5052e0a443988087032201cc1ba803100c501ce0ac88090e62021c04687e728125b14031d8710b4a13a423085df2fa1016e03682970522009c043807300c65b1402d406380da0a5c19d8291004e018c1ba4073a67601b6039833b004e002c03683d500ee04fc17a406d80da28ba039c33b07b6465c041817b148101b619d83db232e009c046800b104e1da4b948e0f00d601b4039817b027201bc18387850da21ffc2f4407380da1da41bb817d00de0c1c3c586af0da217a4c2e94f480df5a5c054873b0bd101b63b491d7058637043c5830680d70cec1ed91970fce209c17681f922ba5fc440482270252024a034d421087a4dcc1ea852f0bd1009e3c087e71add002e19d8ecd004e))) (q (ReplayFast.packedGroup 6 0x47644e388e10eb22e040b78316809f013c411803d06be009ca7b874329f620ec00d8bdd17b604641cf81af27d22f62013c743004e53ec5da4027802e208c01e8bbf0c960d7ca7b8bc5178e27a44f3883b003600241418325176e06bc5e18739004e027a01ec0170026006460282f90c962f44b808021177500e630292de80272274613800d2ed653f401440098012004c00d401d8a5a2524349401b880e017402f801b001a60fc014401b844a3112009c85d0012101c4878009080e017ca6e8013001a0ed400d84151889006e5da8bc729ba003400940098012007461587fb002e16cc4d2801916e2006c613800d005200f4028806b009605bc0d4803917a9014600c8b71185618540158be7061603344d28841138e20740288b8106220a043af8f3709fe3f42028cc27001a00a461589a51082270c48380190e862dc43b4804b02de1bfc5ea8c89268a0624591403d803a16cc4d2801b002e002400c8c2b184e17ec8858679035200340148b71007253f45ea40398bf61fec42089c3120e27144b68947138e236c1f18283004200e41dd401d8036243a004c74300a2003401487e71062014400e885d013a005c2fd8647003616cc00c882300c219d43b3803d00ce0c2c004974d00f1019e3338016807b21742d980170036191c02885fb00c219e40d486750a36006441187090a763624298827f007a40340f38fde807b1d9c028800d005218041ef801d003616cc2a781dd031200f448683be80c3442c17f878d09a64be46fb4051803a0ed400b8647103e006c2d9801916f20f8c141890f165a311438b8173108218ac93489c317de241c1dd80710f3e18a4606927b035e30dc39c805117fa137cbf340518032208cba687670aca138c1d3401d803a014401480170c8e006c5ee85fb121e2f843158629179a2f440d78bd90fa2019a028c00d17b900763a180170c8e006c00e8013001a243c62289c910da18ac5f7805117021da454f829703ea136497183dc80a30064009800d16f2243c6228319178d0076b2c801b8096006c3fd80170ca221044e18907003a18ac00c806d00c21c54314807100760a0c5e68bd1035e2f745ec8bb50bf61f44028403b80762da2038c019005200341f3406d803210bca7e8b8100260ca400697d716f1018600c806107be180462f40618036007400b89c90ff6194442089c711b6012c0d489c3120e27144b6894b003201b40389219077601845e34071802e18ac40e801917ba2f340068cbd005212143e083b7179e2f4426f875d035e0eb434a8bd880db005c00e862b003218a40368bdd17a22d9c5e6800d0e7200a40d78bd880db006c00b801d139218a431587fb0ca221044e388db009606a44e18907138a25b44a5801915f248641dd802900c230345f78b79035e1ce461b40618bf600e200ec01916e2006c00b86510ff621044e18907184e00745c08311139621bc0308999177d018600682af0051007600c8b71009610bc320842f17aa2efc14192188037006c6158c2700322dc400b801d17020c44025843317aa528c5df401d886a0c5a00dc01b031200740308c45001a00a4581843880d700640f54061803600746228189001a00a4030812f19a901862178b3e803b217400e87431d6a006400b800507fa003441997ae803b10cc025401b803a012c21a80170c8e18a40308019170210dc00d806b001a082c014406b978e2f743a58bfc80c3367417c401d802e18a43158bf318225b3401e8be1078e007201ec0170c562fcc3148c112d9a0f7c00c8b7d0aee191c9a282831212459c4a384df18021f04c168c448033374c00b8019005200346df4019803200346e98028803300646228d9d00e100660308c1b002e309c323882300322ff45358b812726270c483803d1ba60c0201ec3f92d9a00f200cc061119e005c6138c1b0aee46f4bd789c51ba61af40148bdd15d2103c61b801919fa30f2030c8231ba601ac3da87bd0f9200a400b800d00e601840368621188a309c5ee82e1170218a460680751b7e16ac2d3812114d20c8403d80a703fa38d203acdd30052003400b8dbf1ba600a4030800d188a005c036862100e62f741708b8117fa309c1f08629181a1844309823f00d61ef43da8823167a103c8f689c3120e2be4386817324d21f2451585af186e118c3ef8a690d5614043748d3880db012c6e9807300d61ed43e488230e9a01b4030c061009501ce03587b51acd01ae6e98029001a01ac5ca8071af5e005a037c433267d01ae6e9882300d61f942be87cb101201b61d5801700520ca40068c45187a309c5e3864b0eae485420a832f138e271449b88f916221c6c117823317020a3400b8c27188a192c150882312720c843b48a69060e1364036843b07f20b32036c0cf1702286c50f88e703b62ff4856852b03de07c4b89406b9ba600a40068c271ba600a4006889d181900f631482f8807307bc0f887a90f3e170c2e0881500d6112c01e8039055a2752035c79f067248dc40a814f05ee229a032c7e7266e037cb9f402188425b2489c8984803f007c00d400d801a012c4c48065074a0d1c006885d0756008400b8bb50bf63da47b68a390aee2f52032c04b001a21744cf816d001a2624025402d8aee1fd434b887d0d25008600b8021009600341da8065304616241d2833110420d1c3ea85b30fea15cc30a812d0756) (q (ReplayFast.packedGroup 6 0x2dc8944015802a01c46134015a25a0b244d1886b0c5a44bc6118be7003e01b2001c0150e8e0fd4001933100ca017a001c01505220fd48cb8321000610cc02f400385220fd48cb800308790086190802080571f3c3ed8bae804f23e447787fd274650ac0424025a9124cfc1a182148007000c15540238016021a010c4310089007e89e821b040628aa00ec00330550066001843324ed004620a89c5139623e44378b11089a08bc18791fc801f0ed4004400b80e60024005800f004a017c00a400f87e2005c3168b7080170fbc014400980160044004800f00ae009c00680790002002c02c80290faa0cc400b8821003201a40b64019802e002c01f864900b200a41d2800d00f2009c00f801d07560122004c0170012002c008803f003e209402c800d004205b4403801d00ae192401185f33046010c2be89f500a60cb419e833f003250e46e885eb090a052c4ef88fb126e07b415397a3039607545c08761033a4b4c020803d2c922a7200cc019003d008e00b805900a6201c412828b008618ac4fa803d067a0cfc3a9913f00f600bc3e8937f13521d940118a6912fa0a4c5c096dd15460102010c0170012002c008803f003e016400685fb0fea193c0108041005600bc3e880350dd225841178053066610241cf8a6503ed00d60058059002e00ac01787d10d2a004401f864f0fea17ec01d8061001a208440889a31342472c4a2805709be15dc65e9129240e0374bd88997091606340c7833710ce2cc4555402b80160164008803f001217ec32780212f2e0102010c7f50fda00bc36e86e91c662e144be879d2f51002600f8009002e002c008803f00ae1924015805500b6008402c800d00a610241cf94a300920c445c097a3086a34fc41c4011806a0a9c00f801100e500d60d4802b8016019a00fc00b00ed0076205840d00990066005867100cd003e023800c8017005c006862d184e002c5df400d802e1204027400b8d1a6072001c807011601f40068003103602244028807001e17ec00c804b0866007c00593370756092c014808f21d230945fb8e5521c5003e007800280330014001400f8c5a309a006c0031052211c0018805100e003c14b801928a201cc002800d12ea2c2a007c85100061ef400783dd05220012007c00f108e21444028807079a006469f94511c56020a00cc847109e209405c98650a0e01ca007c84710a2201440387bd2f6652241eb8cdd04a2003c00383aa800b00ac039400380ce007c00c8851109e19140448805006a000c1e6807500b2010402b803f09be0072001c8470f7a01bc0018007000901d602c804100ae00fc5c083e923521a4a01ac067003e006442388510112201440387bd276201ac02c85fb00ea0eac01a8e5521d901d601280570c5600f2035c39f00b100d686d90e5082201aa00cc0890032194c3238035003e01d200cc089100a019c00f8059003200b6012807280330eac0148019065e1f540208057007e3d9401640898112201c045c2e5009502264038012810f1fc44db89c5264a50ea042c32f2f01020e127800e80ff335c018402b802e01b4316802a800b00143eb4047800a011a03ec00500f901e6002898a80ef00142da4075800a37ca039c0050d0101c60028b9880db0014b3f406b800a33da033c005255501860028a2280bf001442f405b800a100a02cc0051885015e0028c2880ab00145bd4053800a2f22028c0051839013e0028bde808700146074041800a30fa01fc00517fd00f60028bf0807700145134035800a31aa018c005188d00be0028c38804f00142004021800a3af200dc005080900660028d52802b0fd4003400d801a1d1454f84e70ed20a5c52281f5104e330c4bd8015085e10c417d867b085e0a5c413801925120f6c01a812300610066002934f007e005c482812b11021f9c01780410809005614b8769104e25ec3a281f507ba4bb400a800525b20154b4b832105a10056002874519861da414b882703ea0f7497680150cea5a5c91a84050fce171c98a967e802b00143a28a9f19861da414b84e70ad6209c4bd81f507ba4bb400a849900f600643c8830528f209bc6ac81f9080a51643824019800a330c2b687690e8a07d414b83dd0ad64bb454f84e7104e25ec00a849900f60064b5281a906422c9c2028239068e0dbc1b28621214a43bc81d8ab120d1006600282970ed248d40f28dd7061a17bc20280430486091c0bd8e90802b2a7c14b88270ed2382470b80e92e2a0c2413580052732067c20280c5049a047451f88bf1012015c03b4013800a02ba006c7690e8a143c28887951ad65f7a004c053000b005c0048005003218a4315803a8013001400c8b70800b004c00d8c0d0032004c00d82f917a25c041418015182230140048c03001a00143f3835f14b2051c42e857117ea267c33082a68037367400d8029001a0054622401b802a006c5e580210e9e53ec2a58be08043006c00a83268037005c004802106be2e5200ac017003200f400a8029001a006c1fe96cd1b7d006e00a8029001a309c01e801500520034031801710760064325862b17de5b3419483ab00361dd4beb805b00b22e04187804b1bba06646eb93bf1bed005601e801700120054010c16d18260fdcb66862b17c9005600b8027009e0ed41f180150041013e0138823007a0d7c41d801b29ee005c0278bd5184a) (ReplayFast.packedGroup 4 0x2580090006015c00180010062005c002800b00aa192c0068b8106224e4c4e5886f00a6016402f8a4907be001a006c003002e001419d9709085e062402996f707be0a5c00180010062192c20a97bb0c56272401e886d15f6136431387a900d60042002c00b0036000c02a80630052000401880590652014c1d5972d082a43242178b808003000c0058055002e015c40f8005001200a4031801b0002012c26e805100b215dc62b8052800b003c016800c80070024001800480170024001c0330016000c0e080728007209c0058003170229ac03940038016146c00183b505b20ca41d5805f00ba43bc165843d0352074c0ec81db20e2416c804811501e2026c56095868017005c001802906520eac025800b00be1d94174843309ba007426c8019031207440108b8100e600941ef807d0026104400a93050299006614883dd016601ca005c04b0032000c1d583291ed23db400b801f065200a45dc803f13f2002c6008bfd082a0cbc3fb802b004607bc0f894b9004e2e1c477896d1136181401b808115fd007e00c800307560ca47b48f6d002e01fc0f881ef035200a43ba875d107a271447c896d003e014c030805900760cbc68c985913ee1f5415d83991466045c12d8038803f00a4316868d2256309a005c00b007d005600a805700b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40110 : (runProg 6 (evenMask 217) (s40110,get4 s40110 0) p40110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40110 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3014 57),Z6982,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z4858 u14 14) u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2256,(R Z5753 u109 109),Z2256,Z2256⟩⟩,⟨⟨(R u68 Z165 68),Z3373,Z7512,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4222 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1763,Z5072,Z1763,Z1763⟩,⟨(R u46 Z2456 46),Z6022,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u4 Z353 4),Z3585,(R Z7762 u64 64),(R u4 Z353 4)⟩,⟨Z1175,Z4583,Z1175,Z1175⟩,⟨Z1951,(R Z5287 u109 109),Z1951,Z1951⟩,⟨(R u120 Z2704 120),Z6354,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3792,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1346,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1346,Z1346⟩,⟨(R u121 Z2119 121),(R Z5494 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2899 120),Z6550,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3123 53) 57),Z7084,(R u65 Z24 65)⟩,⟨Z903,(R (R (R Z4040 u14 14) u78 78) u124 124),Z903,Z903⟩,⟨Z1566,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1566,Z1566⟩,⟨(R u46 Z2296 46),Z5781,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3422,(R Z7604 u64 64),(R u65 Z202 65)⟩,⟨Z1076,(R Z4286 u112 112),Z1076,Z1076⟩,⟨Z1805,(R Z5112 u124 124),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6094,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3635,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R Z4654 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1984,Z5330,Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z6414,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z3858,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1404,(R (R Z4788 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2177,Z5550,Z2177,Z2177⟩,⟨(R u57 Z2920 57),Z6606,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3234 u64 64),Z7182,(R u68 (R u65 Z62 65) 68)⟩,⟨Z942,(R Z4094 u112 112),Z942,Z942⟩,⟨(R u32 Z1611 32),(R (R Z4897 u14 14) u78 78),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 (R Z2373 u14 14) 46),(R Z5823 u109 109),(R u46 (R Z2373 u14 14) 46),(R u46 (R Z2373 u14 14) 46)⟩⟩,⟨⟨Z258,Z3489,Z7679,Z258⟩,⟨Z1114,(R Z4346 u91 91),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z5163,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,Z6158,Z2609,Z2609⟩⟩,⟨⟨(R Z487 u78 78),Z3692,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4733 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2016,(R (R Z5390 u109 109) u112 112),Z2016,Z2016⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6474,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z717,Z3881,Z717,Z717⟩,⟨Z1473,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1473,Z1473⟩,⟨Z2210,Z5572,Z2210,Z2210⟩,⟨(R u121 Z2940 121),(R Z6686 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3317,Z7260,(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R Z4161 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,(R Z5026 u124 124),Z1706,Z1706⟩,⟨Z2416,Z5954,Z2416,Z2416⟩⟩,⟨⟨Z327,Z3540,Z7713,Z327⟩,⟨Z1146,(R Z4502 u124 124),Z1146,Z1146⟩,⟨(R u53 Z1888 53),(R Z5220 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2661,(R Z6230 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z543 u91 91),Z3741,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1320,(R (R Z4751 u14 14) u78 78),Z1320,Z1320⟩,⟨(R Z2055 u56 56),(R Z5429 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2822 53),Z6521,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z3986 u14 14) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1501 32),(R (R Z4825 u14 14) u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2233,(R Z5691 u112 112),Z2233,Z2233⟩,⟨(R u57 Z2956 57),Z6869,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3039 121),(R Z6991 u64 64),(R u1 Z11 1)⟩,⟨Z871,(R (R (R Z4022 u14 14) u78 78) u112 112),Z871,Z871⟩,⟨(R u32 Z1554 32),(R (R Z4862 u14 14) u78 78),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2264,(R (R Z5761 u109 109) u112 112),Z2264,Z2264⟩⟩,⟨⟨(R u68 Z169 68),Z3382,Z7517,(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z4242 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1771,Z5087,Z1771,Z1771⟩,⟨(R u16 Z2463 16),Z6038,(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨(R u68 Z372 68),Z3593,Z7784,(R u68 Z372 68)⟩,⟨Z1179,Z4598,Z1179,Z1179⟩,⟨Z1963,Z5298,Z1963,Z1963⟩,⟨(R u53 Z2722 53),Z6366,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z599,Z3800,Z599,Z599⟩,⟨Z1358,(R (R Z4774 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2136,(R (R Z5507 u91 91) u124 124),Z2136,Z2136⟩,⟨(R u120 Z2903 120),Z6562,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3158,(R Z7117 u64 64),(R u65 Z28 65)⟩,⟨Z914,(R (R Z4044 u14 14) u78 78),Z914,Z914⟩,⟨Z1571,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1571,Z1571⟩,⟨(R u46 Z2349 46),(R (R Z5793 u109 109) u124 124),(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3428,Z7635,(R u65 Z212 65)⟩,⟨Z1090,Z4296,Z1090,Z1090⟩,⟨Z1815,(R Z5131 u112 112),Z1815,Z1815⟩,⟨Z2576,Z6106,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3642,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R Z4672 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1998,Z5354,Z1998,Z1998⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z705,Z3862,Z705,Z705⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4792 u14 14) u78 78) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2184 u110 110),(R Z5556 u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2928 57),(R Z6626 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨Z88,Z3244,Z7220,Z88⟩,⟨(R Z964 u91 91),Z4114,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z4905,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2403,(R Z5837 u109 109),Z2403,Z2403⟩⟩,⟨⟨Z277,Z3498,Z7688,Z277⟩,⟨Z1119,Z4374,Z1119,Z1119⟩,⟨(R u68 Z1853 68),(R Z5170 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6178,Z2623,Z2623⟩⟩,⟨⟨(R Z492 u78 78),Z3721,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1299,(R (R Z4737 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2023,(R Z5396 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2784 117),(R Z6490 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z742,Z3885,Z742,Z742⟩,⟨Z1478,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1478,Z1478⟩,⟨Z2217,Z5586,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6767,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3327,(R Z7291 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4170,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1736,(R Z5031 u109 109),Z1736,Z1736⟩,⟨Z2423,Z5974,Z2423,Z2423⟩⟩,⟨⟨Z332,Z3550,Z7724,Z332⟩,⟨Z1157,(R Z4526 u112 112),Z1157,Z1157⟩,⟨(R u117 Z1909 117),(R Z5227 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,Z6250,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z548 4),Z3753,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,(R (R Z4756 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u120 Z2066 120),(R (R Z5465 u91 91) u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6529 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u16 Z765 16),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1507,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1507,Z1507⟩,⟨Z2237,(R Z5717 u109 109),Z2237,Z2237⟩,⟨(R u121 Z2980 121),Z6906,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3073 u64 64),(R Z7015 u64 64),(R u1 Z15 1)⟩,⟨Z887,(R (R Z4027 u14 14) u78 78),Z887,Z887⟩,⟨(R u32 Z1558 32),(R (R Z4867 u14 14) u78 78),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2270,(R Z5766 u109 109),Z2270,Z2270⟩⟩,⟨⟨(R u68 Z173 68),Z3388,(R Z7530 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4258,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1788,Z5103,Z1788,Z1788⟩,⟨(R u16 Z2472 16),Z6058,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨(R u1 Z389 1),Z3613,(R Z7826 u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),(R (R Z4622 u109 109) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1972 u110 110),Z5306,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2727 53),Z6382,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3823,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1366,(R (R Z4778 u14 14) u78 78),Z1366,Z1366⟩,⟨(R u46 Z2147 46),Z5530,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u120 Z2907 120),(R Z6568 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3205 u110 110),Z7122,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4048 u14 14) u78 78),Z922,Z922⟩,⟨Z1594,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1594,Z1594⟩,⟨(R u46 Z2354 46),(R Z5800 u112 112),(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3445,Z7647,(R u65 Z219 65)⟩,⟨Z1100,Z4310,Z1100,Z1100⟩,⟨(R u4 Z1822 4),(R Z5150 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6126,Z2598,Z2598⟩⟩,⟨⟨(R Z461 u14 14),Z3649,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1242 57),Z4686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,Z5368,Z2005,Z2005⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u16 Z709 16),Z3873,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4797 u14 14) u78 78),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2188 u110 110),(R (R Z5563 u109 109) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2932 121),Z6646,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3256,Z7238,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),Z4126,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u1 Z1663 1),Z4951,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,(R Z5845 u112 112),Z2407,Z2407⟩⟩,⟨⟨Z289,Z3505,Z7694,Z289⟩,⟨Z1125,Z4398,Z1125,Z1125⟩,⟨(R u68 Z1860 68),Z5185,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z6193,Z2645,Z2645⟩⟩,⟨⟨Z515,Z3727,Z515,Z515⟩,⟨Z1310,(R (R Z4742 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2027,Z5411,Z2027,Z2027⟩,⟨(R u117 Z2788 117),Z6494,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z746,(R Z3963 u124 124),Z746,Z746⟩,⟨Z1485,(R (R Z4816 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2222,(R Z5665 u112 112),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z6820,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3341,(R Z7352 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1746,Z5042,Z1746,Z1746⟩,⟨Z2446,Z5989,Z2446,Z2446⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3568,(R Z7732 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1162,Z4554,Z1162,Z1162⟩,⟨(R u46 Z1926 46),Z5234,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2675,Z6262,Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z3775,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1334,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1334,Z1334⟩,⟨Z2083,(R (R Z5474 u91 91) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z6534,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z3996 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1515 32),(R (R Z4847 u14 14) u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2241,(R (R Z5725 u109 109) u112 112),Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z6921,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3078 u64 64),(R Z7030 u64 64),(R u65 Z20 65)⟩,⟨Z895,(R (R Z4032 u14 14) u78 78),Z895,Z895⟩,⟨(R u32 Z1562 32),(R (R Z4871 u14 14) u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5772 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3415,Z7583,(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z4274,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1796,(R Z5107 u109 109),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6074,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z405 1),Z3619,(R Z7847 u64 64),(R u1 Z405 1)⟩,⟨(R u32 Z1196 32),(R Z4648 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1976 u110 110),(R (R Z5319 u91 91) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z637,Z3837,Z637,Z637⟩,⟨Z1398,(R (R Z4783 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2164,(R Z5544 u112 112),Z2164,Z2164⟩,⟨(R u120 Z2911 120),Z6582,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3209 u110 110),(R Z7136 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,Z4082,Z935,Z935⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z4892 u14 14) u78 78),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2362 46),Z5816,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3471,(R Z7666 u64 64),(R Z249 u14 14)⟩,⟨Z1105,(R Z4330 u91 91),Z1105,Z1105⟩,⟨(R u4 Z1831 4),(R Z5157 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z6138,Z2602,Z2602⟩⟩,⟨⟨Z469,Z3686,Z469,Z469⟩,⟨(R u57 Z1254 57),(R Z4722 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,Z5376,Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z6458,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u16 Z713 16),Z3877,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1461,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1461,Z1461⟩,⟨Z2194,(R Z5567 u112 112),Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z6666,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3261,Z7245,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),Z4142,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R Z5014 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,(R Z5866 u124 124),Z2412,Z2412⟩⟩,⟨⟨Z306,Z3530,Z7702,Z306⟩,⟨Z1129,Z4474,Z1129,Z1129⟩,⟨Z1871,(R Z5208 u91 91),Z1871,Z1871⟩,⟨Z2649,Z6210,Z2649,Z2649⟩⟩,⟨⟨Z526,Z3733,Z526,Z526⟩,⟨Z1314,(R (R Z4746 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2035,(R Z5421 u91 91),Z2035,Z2035⟩,⟨(R u53 Z2818 53),Z6506,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z750,(R (R Z3980 u14 14) u78 78),Z750,Z750⟩,⟨Z1497,(R (R Z4820 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2226,(R (R Z5684 u109 109) u124 124),Z2226,Z2226⟩,⟨(R u57 Z2952 57),Z6834,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3355,Z7501,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4198,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1755,Z5063,Z1755,Z1755⟩,⟨(R (R Z2450 u109 109) u112 112),Z6002,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3575,(R Z7753 u64 64),(R u4 Z346 4)⟩,⟨Z1167,Z4570,Z1167,Z1167⟩,⟨Z1937,Z5276,Z1937,Z1937⟩,⟨Z2690,Z6282,Z2690,Z2690⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z3784,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1338,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1338,Z1338⟩,⟨(R u57 Z2100 57),(R (R Z5488 u91 91) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2893 120),Z6542,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4007 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1535,Z1535⟩,⟨Z2247,(R Z5733 u112 112),Z2247,Z2247⟩,⟨(R u57 Z3010 57),(R Z6958 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3015 57),Z6983,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4859 u14 14) u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2258,(R Z5754 u112 112),Z2258,Z2258⟩⟩,⟨⟨(R u68 Z166 68),Z3375,Z7513,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z4230,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1764,Z5077,Z1764,Z1764⟩,⟨(R u46 (R u16 Z2458 16) 46),(R Z6026 u64 64),(R u46 (R u16 Z2458 16) 46),(R u46 (R u16 Z2458 16) 46)⟩⟩,⟨⟨(R u68 Z361 68),Z3586,(R Z7767 u64 64),(R u68 Z361 68)⟩,⟨Z1176,Z4586,Z1176,Z1176⟩,⟨Z1954,(R (R Z5289 u109 109) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2705 120),Z6358,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3794,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1347,(R (R Z4770 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u121 Z2123 121),(R Z5497 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2900 120),Z6557,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u117 Z3136 117) 121),Z7089,(R u65 Z25 65)⟩,⟨Z908,(R (R Z4041 u14 14) u78 78),Z908,Z908⟩,⟨Z1567,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1567,Z1567⟩,⟨(R u46 Z2299 46),Z5782,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3424,Z7618,(R u65 Z206 65)⟩,⟨Z1077,(R Z4287 u112 112),Z1077,Z1077⟩,⟨Z1808,Z5113,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3637,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1215 120),(R (R Z4662 u112 112) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1985,(R Z5333 u112 112),Z1985,Z1985⟩,⟨(R u117 Z2741 117),Z6418,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z3859,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1405 32),(R (R Z4789 u14 14) u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2178,(R Z5551 u109 109),Z2178,Z2178⟩,⟨(R u57 Z2921 57),Z6610,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3235 u64 64),Z7183,(R u68 (R u65 Z63 65) 68)⟩,⟨Z944,(R Z4096 u112 112),Z944,Z944⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u46 (R Z2374 u14 14) 46),(R Z5826 u109 109),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩⟩,⟨⟨Z264,Z3491,(R Z7681 u64 64),Z264⟩,⟨Z1115,(R (R Z4358 u91 91) u124 124),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z5164,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,Z6162,Z2610,Z2610⟩⟩,⟨⟨(R Z488 u78 78),Z3696,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z4734 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2018,(R Z5391 u109 109),Z2018,Z2018⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6482,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z718,Z3882,Z718,Z718⟩,⟨Z1474,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1474,Z1474⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨(R u121 Z2941 121),Z6702,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3319,(R Z7264 u64 64),(R u4 Z148 4)⟩,⟨(R u4 Z987 4),(R Z4162 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5028,Z1712,Z1712⟩,⟨Z2417,Z5958,Z2417,Z2417⟩⟩,⟨⟨Z328,Z3545,Z7715,Z328⟩,⟨Z1151,Z4514,Z1151,Z1151⟩,⟨(R u117 Z1900 117),(R Z5221 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2662,Z6238,Z2662,Z2662⟩⟩,⟨⟨(R Z544 u91 91),Z3745,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1322,(R (R Z4752 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2056 u56 56),(R Z5430 u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6522,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z3987 u14 14) u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1502 32),(R (R Z4838 u14 14) u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2234,(R Z5705 u124 124),Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z6890,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3050 u91 91) u124 124),(R Z7000 u64 64),(R u1 Z12 1)⟩,⟨Z879,(R (R (R Z4023 u14 14) u78 78) u112 112),Z879,Z879⟩,⟨(R u32 Z1555 32),(R (R Z4863 u14 14) u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2266,(R Z5762 u109 109),Z2266,Z2266⟩⟩,⟨⟨(R u68 Z170 68),Z3384,(R Z7521 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),Z4250,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1776,(R Z5090 u91 91),Z1776,Z1776⟩,⟨(R u46 Z2465 46),Z6046,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u68 Z373 68),Z3594,Z7788,(R u68 Z373 68)⟩,⟨Z1180,Z4599,Z1180,Z1180⟩,⟨Z1966,Z5301,Z1966,Z1966⟩,⟨(R u53 Z2723 53),Z6370,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z615,Z3801,Z615,Z615⟩,⟨Z1361,(R (R Z4775 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2138,Z5523,Z2138,Z2138⟩,⟨(R u120 Z2904 120),(R Z6565 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3180 u64 64),Z7118,(R u65 Z29 65)⟩,⟨Z915,(R (R Z4045 u14 14) u78 78),Z915,Z915⟩,⟨Z1572,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1572,Z1572⟩,⟨(R u46 Z2350 46),(R Z5794 u109 109),(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3430,Z7638,(R u65 Z213 65)⟩,⟨Z1093,(R Z4302 u124 124),Z1093,Z1093⟩,⟨Z1816,(R Z5135 u124 124),Z1816,Z1816⟩,⟨Z2581,Z6114,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z431 65),Z3644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),Z4674,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2001,(R Z5355 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2747 117),Z6438,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u16 Z706 16),Z3864,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4793 u14 14) u78 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2185 u110 110),Z5557,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2929 57),Z6630,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3246,Z7221,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4118,Z966,Z966⟩,⟨(R u32 (R u16 Z1623 16) 32),Z4920,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2404,(R Z5838 u112 112),Z2404,Z2404⟩⟩,⟨⟨(R Z279 u78 78),Z3500,Z7689,(R Z279 u78 78)⟩,⟨Z1121,Z4382,Z1121,Z1121⟩,⟨(R u68 Z1854 68),(R Z5171 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z6182,Z2634,Z2634⟩⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨Z1300,(R (R Z4739 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2024,(R Z5398 u112 112),Z2024,Z2024⟩,⟨(R u117 Z2785 117),(R Z6491 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z743,Z3886,Z743,Z743⟩,⟨Z1479,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1479,Z1479⟩,⟨Z2219,(R Z5656 u112 112),Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z6795,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3331,(R Z7342 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z4178 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1738,(R Z5034 u109 109),Z1738,Z1738⟩,⟨Z2426,Z5978,Z2426,Z2426⟩⟩,⟨⟨Z333,Z3563,Z7725,Z333⟩,⟨Z1158,(R Z4528 u112 112),Z1158,Z1158⟩,⟨(R u117 Z1913 117),(R Z5228 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2668,Z6253,Z2668,Z2668⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3756,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1329,(R (R Z4757 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u120 Z2068 120),(R (R Z5466 u91 91) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2843 117),(R Z6530 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1509,(R (R Z4843 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2238,(R Z5718 u112 112),Z2238,Z2238⟩,⟨(R u121 Z2981 121),Z6908,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3074 u64 64),(R Z7021 u64 64),(R u1 Z16 1)⟩,⟨Z888,(R (R Z4028 u14 14) u78 78),Z888,Z888⟩,⟨(R u32 Z1559 32),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2272,(R Z5767 u109 109),Z2272,Z2272⟩⟩,⟨⟨(R u68 Z174 68),Z3390,(R Z7577 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4266,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1789,Z5104,Z1789,Z1789⟩,⟨Z2507,Z6061,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3614,Z7834,(R u1 Z392 1)⟩,⟨(R u32 Z1187 32),(R (R Z4624 u109 109) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1973,(R Z5310 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z6390,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3830,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1367,(R (R Z4779 u14 14) u78 78),Z1367,Z1367⟩,⟨(R u46 Z2149 46),Z5541,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u120 Z2908 120),Z6570,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3206,Z7123,(R u65 Z33 65)⟩,⟨Z926,(R Z4062 u91 91),Z926,Z926⟩,⟨Z1595,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1595,Z1595⟩,⟨(R u46 Z2356 46),(R Z5801 u112 112),(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z225,Z3446,(R Z7651 u64 64),Z225⟩,⟨Z1101,(R Z4314 u91 91),Z1101,Z1101⟩,⟨(R u4 Z1825 4),(R Z5154 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z6129,Z2599,Z2599⟩⟩,⟨⟨(R Z462 u14 14),Z3651,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),Z4690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,Z5373,Z2007,Z2007⟩,⟨(R u117 Z2752 117),Z6453,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u16 Z710 16),Z3874,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4798 u14 14) u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2189,(R Z5564 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6650 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3258,Z7239,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4127,Z970,Z970⟩,⟨(R u1 Z1672 1),Z4978,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R Z5852 u112 112),Z2408,Z2408⟩⟩,⟨⟨Z301,Z3506,(R Z7696 u64 64),Z301⟩,⟨Z1126,(R Z4410 u124 124),Z1126,Z1126⟩,⟨(R u68 Z1862 68),(R Z5190 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,Z6194,Z2646,Z2646⟩⟩,⟨⟨Z517,Z3729,Z517,Z517⟩,⟨Z1311,(R (R (R Z4743 u14 14) u78 78) u109 109),Z1311,Z1311⟩,⟨Z2028,(R Z5415 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2789 117),Z6497,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z747,(R (R Z3976 u14 14) u78 78),Z747,Z747⟩,⟨Z1487,(R (R Z4817 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2223,Z5670,Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R Z6828 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3351,(R Z7361 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4188,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1749,Z5046,Z1749,Z1749⟩,⟨Z2447,Z5990,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z340 4),Z3570,Z7736,(R u4 Z340 4)⟩,⟨Z1163,(R Z4562 u112 112),Z1163,Z1163⟩,⟨Z1931,(R Z5255 u124 124),Z1931,Z1931⟩,⟨Z2680,Z6266,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z560 4),Z3776,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1335,Z1335⟩,⟨(R u57 Z2086 57),(R Z5479 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2847 117),Z6537,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z4002 u14 14) u78 78),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1518,(R (R Z4848 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3001 57),Z6923,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3110 53) 57),(R Z7035 u64 64),(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4037 u14 14) u78 78) u124 124),Z897,Z897⟩,⟨(R u32 Z1563 32),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2292 u124 124),(R Z5773 u112 112),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3417,(R Z7587 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4275,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1799,(R Z5108 u112 112),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6078,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3620,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),(R Z4650 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1977,(R (R Z5320 u91 91) u112 112),Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6406,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z639,Z3840,Z639,Z639⟩,⟨(R u32 Z1399 32),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2166,Z5545,Z2166,Z2166⟩,⟨(R u57 Z2914 57),Z6590,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3211,(R Z7171 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,Z4086,Z938,Z938⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z4893 u14 14) u78 78),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u46 Z2365 46),(R (R Z5818 u109 109) u112 112),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R Z250 u14 14),Z3472,(R Z7672 u64 64),(R Z250 u14 14)⟩,⟨Z1108,(R (R Z4338 u91 91) u109 109),Z1108,Z1108⟩,⟨(R u4 Z1833 4),(R Z5158 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,Z6142,Z2606,Z2606⟩⟩,⟨⟨Z470,Z3689,Z470,Z470⟩,⟨(R u121 Z1268 121),(R Z4726 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2012,Z5377,Z2012,Z2012⟩,⟨(R u53 Z2761 53),Z6462,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u16 Z714 16),Z3878,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1469,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1469,Z1469⟩,⟨Z2196,(R (R Z5569 u112 112) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2937 121),(R Z6670 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3263,(R Z7247 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),Z4150,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),(R Z5018 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,(R Z5867 u124 124),Z2413,Z2413⟩⟩,⟨⟨Z316,Z3531,(R Z7704 u64 64),Z316⟩,⟨Z1134,(R Z4482 u109 109),Z1134,Z1134⟩,⟨(R u53 Z1874 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,Z6214,Z2658,Z2658⟩⟩,⟨⟨Z532,Z3735,Z532,Z532⟩,⟨Z1316,(R (R (R Z4748 u14 14) u78 78) u124 124),Z1316,Z1316⟩,⟨(R Z2051 u56 56),(R (R Z5423 u91 91) u109 109),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u53 Z2819 53),Z6510,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z751,(R (R Z3982 u14 14) u78 78),Z751,Z751⟩,⟨Z1498,(R (R Z4821 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2228,(R Z5685 u109 109),Z2228,Z2228⟩,⟨(R u57 Z2953 57),(R Z6838 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3357,Z7502,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z4206,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1760,Z5064,Z1760,Z1760⟩,⟨(R (R Z2451 u109 109) u112 112),Z6006,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3577,Z7754,(R u4 Z347 4)⟩,⟨Z1169,(R Z4578 u124 124),Z1169,Z1169⟩,⟨(R u46 Z1939 46),(R Z5282 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u120 Z2693 120),Z6286,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z574 68),Z3787,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1339,(R (R Z4766 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u57 Z2102 57),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2894 120),Z6545,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4010 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,(R (R Z4854 u14 14) u78 78),Z1544,Z1544⟩,⟨Z2248,(R Z5736 u112 112),Z2248,Z2248⟩,⟨(R u57 Z3011 57),Z6968,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3036 121),Z6987,(R u1 Z8 1)⟩,⟨Z859,(R (R (R Z4020 u14 14) u78 78) u109 109),Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z4860 u14 14) u78 78) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2259,Z5755,Z2259,Z2259⟩⟩,⟨⟨(R u68 Z167 68),Z3376,Z7514,(R u68 Z167 68)⟩,⟨(R u53 Z1036 53),Z4234,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1765,Z5078,Z1765,Z1765⟩,⟨Z2459,Z6030,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z366 68),Z3589,(R Z7768 u64 64),(R u68 Z366 68)⟩,⟨Z1177,(R Z4592 u109 109),Z1177,Z1177⟩,⟨Z1957,(R Z5290 u109 109),Z1957,Z1957⟩,⟨(R Z2716 u124 124),Z6361,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z592 68),Z3797,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1349,(R (R Z4772 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u121 Z2125 121),(R Z5501 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2901 120),Z6558,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3142 117) 121),Z7107,(R u65 Z26 65)⟩,⟨Z911,(R (R Z4042 u14 14) u78 78),Z911,Z911⟩,⟨Z1568,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1568,Z1568⟩,⟨(R u46 Z2302 46),(R (R Z5789 u109 109) u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3425,(R Z7631 u64 64),(R u65 Z207 65)⟩,⟨Z1087,Z4290,Z1087,Z1087⟩,⟨Z1813,Z5114,Z1813,Z1813⟩,⟨Z2560,(R Z6100 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3639,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1218 120),(R Z4666 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1986,Z5339,Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z6422,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3860,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1407 32),(R (R Z4790 u14 14) u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2182,(R Z5552 u112 112),Z2182,Z2182⟩,⟨(R u57 Z2922 57),Z6618,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z7185,(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,Z4098,Z947,Z947⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2401,(R Z5830 u109 109),Z2401,Z2401⟩⟩,⟨⟨(R Z275 u78 78),Z3493,(R Z7686 u64 64),(R Z275 u78 78)⟩,⟨Z1116,(R Z4362 u91 91),Z1116,Z1116⟩,⟨(R u68 Z1848 68),(R Z5167 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,(R Z6166 u64 64),Z2611,Z2611⟩⟩,⟨⟨Z490,Z3716,Z490,Z490⟩,⟨(R Z1282 u91 91),(R (R Z4735 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2021,(R Z5392 u109 109),Z2021,Z2021⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6486,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z721,Z3883,Z721,Z721⟩,⟨Z1475,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1475,Z1475⟩,⟨Z2215,(R Z5584 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z6706 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3321,Z7275,(R u4 Z150 4)⟩,⟨(R u4 Z989 4),(R Z4163 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,(R (R Z5029 u109 109) u112 112),Z1734,Z1734⟩,⟨Z2418,Z5962,Z2418,Z2418⟩⟩,⟨⟨Z329,Z3547,(R Z7717 u64 64),Z329⟩,⟨Z1153,(R Z4522 u109 109),Z1153,Z1153⟩,⟨(R u117 Z1903 117),Z5223,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2663,Z6242,Z2663,Z2663⟩⟩,⟨⟨(R Z545 u91 91),Z3749,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1325,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1325,Z1325⟩,⟨(R u120 Z2059 120),(R Z5452 u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6523,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z3988 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1504 32),(R (R Z4840 u14 14) u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2235,(R Z5709 u109 109),Z2235,Z2235⟩,⟨(R u121 Z2978 121),(R Z6900 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3060,Z7004,(R u1 Z13 1)⟩,⟨Z882,(R (R (R Z4024 u14 14) u78 78) u112 112),Z882,Z882⟩,⟨(R u32 Z1556 32),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2267,(R Z5763 u109 109),Z2267,Z2267⟩⟩,⟨⟨(R u68 Z171 68),Z3385,Z7525,(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),Z4252,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R Z5096 u91 91),Z1782,Z1782⟩,⟨(R u46 (R u16 Z2467 16) 46),Z6050,(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩⟩,⟨⟨(R u68 Z379 68),Z3595,(R Z7795 u64 64),(R u68 Z379 68)⟩,⟨Z1181,(R Z4609 u124 124),Z1181,Z1181⟩,⟨Z1969,Z5302,Z1969,Z1969⟩,⟨(R u53 Z2725 53),Z6374,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,⟨Z1363,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1363,Z1363⟩,⟨Z2140,(R Z5525 u112 112),Z2140,Z2140⟩,⟨(R u120 Z2905 120),(R Z6566 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3197,Z7119,(R u65 Z30 65)⟩,⟨Z916,(R (R Z4046 u14 14) u78 78),Z916,Z916⟩,⟨Z1573,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1573,Z1573⟩,⟨(R u46 Z2351 46),(R Z5795 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3441,Z7640,(R u65 Z214 65)⟩,⟨Z1097,(R Z4303 u124 124),Z1097,Z1097⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨Z2582,Z6118,Z2582,Z2582⟩⟩,⟨⟨Z436,Z3645,Z436,Z436⟩,⟨Z1235,(R Z4682 u124 124),Z1235,Z1235⟩,⟨Z2003,Z5357,Z2003,Z2003⟩,⟨(R u117 Z2748 117),Z6442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u16 Z707 16),Z3866,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4794 u14 14) u78 78),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2186,(R (R Z5559 u109 109) u112 112),Z2186,Z2186⟩,⟨(R u121 Z2930 121),Z6634,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3247,(R Z7226 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),Z4122,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),Z4936,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2405,(R (R Z5840 u112 112) u124 124),Z2405,Z2405⟩⟩,⟨⟨(R Z280 u78 78),Z3501,Z7691,(R Z280 u78 78)⟩,⟨Z1123,(R Z4390 u109 109),Z1123,Z1123⟩,⟨(R u68 Z1857 68),(R Z5176 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z6186,Z2635,Z2635⟩⟩,⟨⟨Z512,Z3725,Z512,Z512⟩,⟨Z1302,(R (R Z4740 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2025,(R Z5401 u112 112),Z2025,Z2025⟩,⟨(R u117 Z2786 117),(R Z6492 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z744,Z3939,Z744,Z744⟩,⟨Z1481,(R (R Z4814 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2220,Z5663,Z2220,Z2220⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3337,Z7344,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4181,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1743,(R Z5035 u109 109),Z1743,Z1743⟩,⟨Z2444,Z5982,Z2444,Z2444⟩⟩,⟨⟨Z334,Z3564,(R Z7726 u64 64),Z334⟩,⟨Z1160,Z4530,Z1160,Z1160⟩,⟨(R Z1919 u109 109),(R Z5232 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2670,Z6254,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z554 4),Z3757,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1330,(R (R Z4758 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u120 Z2072 120),(R Z5471 u91 91),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2844 117),(R Z6531 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z3993 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 Z1511 32),(R (R Z4844 u14 14) u78 78),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2239,Z5719,Z2239,Z2239⟩,⟨(R u121 Z2982 121),Z6914,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3075 u64 64),Z7022,(R u1 Z17 1)⟩,⟨Z889,(R (R Z4029 u14 14) u78 78),Z889,Z889⟩,⟨(R u32 Z1560 32),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5768 u112 112),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨Z175,Z3412,Z7578,Z175⟩,⟨(R u117 Z1062 117),Z4270,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1790,Z5105,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6062,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3615,(R Z7836 u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1190 32),(R (R Z4638 u109 109) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1974 u110 110),(R Z5311 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2729 53),Z6394,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3833,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1394,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1394,Z1394⟩,⟨Z2151,Z5542,Z2151,Z2151⟩,⟨(R u120 Z2909 120),Z6574,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3207 u110 110),(R Z7127 u64 64),(R u65 Z34 65)⟩,⟨Z928,Z4066,Z928,Z928⟩,⟨Z1599,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1599,Z1599⟩,⟨(R u46 Z2359 46),Z5802,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨Z228,Z3469,Z7657,Z228⟩,⟨Z1102,(R Z4322 u91 91),Z1102,Z1102⟩,⟨(R u4 Z1827 4),Z5155,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z6130,Z2600,Z2600⟩⟩,⟨⟨Z464,Z3683,Z464,Z464⟩,⟨(R u57 Z1250 57),Z4692,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2008,(R Z5374 u109 109),Z2008,Z2008⟩,⟨(R u53 Z2758 53),Z6454,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u16 Z711 16),Z3875,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1447,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1447,Z1447⟩,⟨Z2190,(R Z5565 u109 109),Z2190,Z2190⟩,⟨(R u121 Z2934 121),Z6654,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3259,Z7242,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R Z4130 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z5012,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,(R Z5860 u124 124),Z2409,Z2409⟩⟩,⟨⟨Z302,Z3527,Z7699,Z302⟩,⟨Z1127,Z4414,Z1127,Z1127⟩,⟨(R u68 Z1863 68),(R Z5191 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,Z6202,Z2647,Z2647⟩⟩,⟨⟨Z518,Z3730,Z518,Z518⟩,⟨Z1312,(R (R (R Z4744 u14 14) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2029,(R Z5416 u124 124),Z2029,Z2029⟩,⟨Z2806,Z6498,Z2806,Z2806⟩⟩,⟨⟨Z748,(R (R Z3977 u14 14) u78 78),Z748,Z748⟩,⟨Z1495,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1495,Z1495⟩,⟨Z2224,Z5674,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z6830,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3352,Z7364,(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),Z4190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,Z5057,Z1750,Z1750⟩,⟨(R (R Z2448 u109 109) u112 112),Z5994,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3572,(R Z7740 u64 64),(R u4 Z341 4)⟩,⟨Z1165,Z4566,Z1165,Z1165⟩,⟨(R u46 Z1933 46),(R Z5261 u112 112),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2681,Z6270,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z561 4),Z3778,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,(R (R Z4762 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2848 117),Z6538,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4003 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,(R (R Z4849 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2243,(R Z5731 u109 109),Z2243,Z2243⟩,⟨(R u57 Z3002 57),Z6929,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u53 Z3116 53) 57),(R Z7036 u64 64),(R u65 Z22 65)⟩,⟨Z899,(R (R (R Z4038 u14 14) u78 78) u124 124),Z899,Z899⟩,⟨Z1564,(R (R Z4874 u14 14) u78 78),Z1564,Z1564⟩,⟨(R (R Z2293 u112 112) u124 124),Z5774,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3418,(R Z7596 u64 64),(R u1 Z192 1)⟩,⟨(R u117 Z1069 117),(R Z4282 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1802,Z5109,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6082,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3632,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R Z4651 u112 112),Z1209,Z1209⟩,⟨Z1979,(R Z5325 u91 91),Z1979,Z1979⟩,⟨(R u117 Z2737 117),Z6409,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z646 u78 78),Z3841,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1400 32),(R (R Z4785 u14 14) u78 78),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2171,(R Z5548 u124 124),Z2171,Z2171⟩,⟨(R u57 Z2917 57),Z6594,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3232 u64 64),Z7177,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4090 u109 109),Z940,Z940⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z4895 u14 14) u78 78) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z5821 u109 109) u112 112),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨Z251,Z3475,Z7673,Z251⟩,⟨Z1110,(R (R Z4342 u91 91) u112 112),Z1110,Z1110⟩,⟨(R u4 Z1834 4),Z5159,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,Z6146,Z2607,Z2607⟩⟩,⟨⟨Z476,Z3690,Z476,Z476⟩,⟨(R u121 Z1270 121),Z4730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2013,(R Z5379 u124 124),Z2013,Z2013⟩,⟨(R u53 Z2762 53),Z6466,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u16 Z715 16),Z3879,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1470,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1470,Z1470⟩,⟨Z2198,(R Z5570 u112 112),Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6678,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u120 Z3292 120),(R Z7256 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z982 4),Z4154,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),Z5019,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2414,Z5868,Z2414,Z2414⟩⟩,⟨⟨Z321,Z3538,Z7707,Z321⟩,⟨Z1135,(R Z4486 u112 112),Z1135,Z1135⟩,⟨(R u53 Z1879 53),(R Z5217 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,Z6222,Z2659,Z2659⟩⟩,⟨⟨(R Z540 u91 91),Z3737,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1317,(R (R Z4749 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2052,(R (R Z5424 u91 91) u112 112),Z2052,Z2052⟩,⟨(R u53 Z2820 53),Z6513,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z3984 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1499,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1499,Z1499⟩,⟨Z2230,(R Z5686 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2954 57),(R Z6847 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3359,Z7503,(R u68 Z163 68)⟩,⟨Z1018,Z4210,Z1018,Z1018⟩,⟨Z1761,(R Z5070 u124 124),Z1761,Z1761⟩,⟨(R Z2452 u112 112),Z6010,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3579,(R Z7758 u64 64),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1172,(R Z4579 u124 124),Z1172,Z1172⟩,⟨(R u46 Z1942 46),Z5283,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u120 Z2698 120),(R Z6290 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3789,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,(R (R Z4767 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2112 121),(R (R Z5492 u91 91) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 Z2895 120),Z6546,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4012 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z4856 u14 14) u78 78) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2250,(R Z5737 u112 112),Z2250,Z2250⟩,⟨(R u57 Z3012 57),(R Z6970 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3037 121),Z6989,(R u1 Z9 1)⟩,⟨Z864,(R (R (R Z4021 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨Z1553,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1553,Z1553⟩,⟨Z2261,(R Z5758 u124 124),Z2261,Z2261⟩⟩,⟨⟨(R u68 Z168 68),Z3380,Z7516,(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),Z4236,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1770,Z5082,Z1770,Z1770⟩,⟨(R u16 Z2461 16),Z6034,(R u16 Z2461 16),(R u16 Z2461 16)⟩⟩,⟨⟨(R u68 Z367 68),Z3591,Z7782,(R u68 Z367 68)⟩,⟨Z1178,(R Z4596 u112 112),Z1178,Z1178⟩,⟨Z1962,(R Z5293 u112 112),Z1962,Z1962⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z595 u80 80),Z3799,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1355,(R (R Z4773 u14 14) u78 78),Z1355,Z1355⟩,⟨(R Z2131 u109 109),(R (R Z5506 u91 91) u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u120 Z2902 120),Z6561,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3149 117) 121),Z7108,(R u65 Z27 65)⟩,⟨Z913,(R (R Z4043 u14 14) u78 78),Z913,Z913⟩,⟨Z1569,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1569,Z1569⟩,⟨Z2321,(R Z5790 u109 109),Z2321,Z2321⟩⟩,⟨⟨(R u65 Z208 65),Z3427,Z7633,(R u65 Z208 65)⟩,⟨Z1088,Z4291,Z1088,Z1088⟩,⟨Z1814,(R Z5130 u109 109),Z1814,Z1814⟩,⟨Z2575,Z6102,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z428 65),Z3641,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1221 120),(R Z4670 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1995,Z5353,Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z651 u109 109),Z3861,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1418,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1418,Z1418⟩,⟨(R Z2183 u110 110),Z5553,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2927 57),Z6622,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3243,(R Z7187 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R Z4110 u124 124),Z956,Z956⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z4903 u14 14) u78 78),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2402,(R (R Z5835 u109 109) u124 124),Z2402,Z2402⟩⟩,⟨⟨(R Z276 u78 78),Z3495,(R Z7687 u64 64),(R Z276 u78 78)⟩,⟨Z1118,(R Z4366 u91 91),Z1118,Z1118⟩,⟨(R u68 Z1851 68),(R (R Z5169 u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6170,Z2613,Z2613⟩⟩,⟨⟨(R Z491 u78 78),Z3719,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1288,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1288,Z1288⟩,⟨Z2022,(R (R Z5394 u109 109) u124 124),Z2022,Z2022⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6489 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z723,Z3884,Z723,Z723⟩,⟨Z1476,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1476,Z1476⟩,⟨Z2216,(R Z5585 u124 124),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z6710 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3323,Z7280,(R u4 Z151 4)⟩,⟨(R u4 Z990 4),Z4166,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,(R Z5030 u109 109),Z1735,Z1735⟩,⟨Z2421,Z5966,Z2421,Z2421⟩⟩,⟨⟨Z330,Z3548,Z7718,Z330⟩,⟨Z1156,(R Z4524 u109 109),Z1156,Z1156⟩,⟨(R u117 Z1907 117),Z5226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩⟩,⟨⟨Z546,Z3750,Z546,Z546⟩,⟨Z1326,(R (R Z4754 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2060,(R Z5464 u91 91),Z2060,Z2060⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6526,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1505,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1505,Z1505⟩,⟨Z2236,(R Z5710 u112 112),Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z6901,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3072,(R Z7008 u64 64),(R u1 Z14 1)⟩,⟨Z885,(R (R Z4026 u14 14) u78 78),Z885,Z885⟩,⟨(R u32 Z1557 32),(R (R Z4866 u14 14) u78 78),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2268,(R (R Z5765 u109 109) u124 124),Z2268,Z2268⟩⟩,⟨⟨(R u68 Z172 68),Z3386,Z7526,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4254 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1787,(R Z5100 u91 91),Z1787,Z1787⟩,⟨(R u46 (R u16 Z2469 16) 46),Z6054,(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩⟩,⟨⟨Z387,Z3596,(R Z7802 u64 64),Z387⟩,⟨Z1182,Z4614,Z1182,Z1182⟩,⟨(R Z1971 u110 110),Z5305,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2726 53),Z6378,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z619,Z3806,Z619,Z619⟩,⟨Z1364,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1364,Z1364⟩,⟨Z2145,(R Z5529 u124 124),Z2145,Z2145⟩,⟨(R u120 Z2906 120),(R Z6567 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3199,Z7120,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4047 u14 14) u78 78),Z917,Z917⟩,⟨Z1593,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1593,Z1593⟩,⟨(R u46 Z2353 46),(R Z5796 u112 112),(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3443,(R Z7642 u64 64),(R u65 Z218 65)⟩,⟨Z1098,Z4306,Z1098,Z1098⟩,⟨Z1818,Z5148,Z1818,Z1818⟩,⟨Z2585,Z6122,Z2585,Z2585⟩⟩,⟨⟨Z440,Z3647,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z4683 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,Z5358,Z2004,Z2004⟩,⟨(R u117 Z2750 117),(R Z6446 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u16 Z708 16),Z3868,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z4796 u14 14) u78 78) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2187 u110 110),(R Z5560 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2931 121),Z6642,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3254,(R Z7237 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),Z4125,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1659,Z4946,Z1659,Z1659⟩,⟨Z2406,(R Z5841 u112 112),Z2406,Z2406⟩⟩,⟨⟨Z281,Z3503,Z7692,Z281⟩,⟨Z1124,(R Z4394 u112 112),Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z5181,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6190,Z2639,Z2639⟩⟩,⟨⟨Z514,Z3726,Z514,Z514⟩,⟨Z1305,(R (R Z4741 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2026,Z5407,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6493,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z745,(R Z3947 u112 112),Z745,Z745⟩,⟨Z1484,(R (R Z4815 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2221,(R Z5664 u109 109),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z6818,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3339,Z7348,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4182,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R Z5036 u112 112),Z1744,Z1744⟩,⟨Z2445,Z5986,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z335 4),Z3566,(R Z7731 u64 64),(R u4 Z335 4)⟩,⟨Z1161,Z4546,Z1161,Z1161⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨Z2674,Z6258,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z555 4),Z3763,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,(R (R Z4759 u14 14) u78 78),Z1331,Z1331⟩,⟨(R Z2078 u112 112),(R Z5472 u91 91),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2845 117),Z6533,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z3994 u14 14) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 Z1513 32),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2240,Z5724,Z2240,Z2240⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3077 u64 64),(R Z7026 u64 64),(R u1 Z18 1)⟩,⟨Z890,(R (R Z4030 u14 14) u78 78),Z890,Z890⟩,⟨(R u32 Z1561 32),(R (R Z4870 u14 14) u78 78),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2290 u112 112),(R Z5769 u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3413,Z7582,(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z4272,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1791,Z5106,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6070,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3616,(R Z7841 u64 64),(R u1 Z402 1)⟩,⟨(R u32 Z1193 32),(R Z4646 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1975 u110 110),(R Z5317 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2732 53),(R Z6398 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z623 u14 14),Z3835,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1395 32),(R (R Z4782 u14 14) u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2154 46),(R Z5543 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u120 Z2910 120),Z6578,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3208 u110 110),Z7131,Z35⟩,⟨Z930,Z4080,Z930,Z930⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z4891 u14 14) u78 78) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u46 Z2360 46),Z5805,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨Z244,Z3470,(R Z7659 u64 64),Z244⟩,⟨Z1103,(R Z4326 u91 91),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z5156,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,Z6134,Z2601,Z2601⟩⟩,⟨⟨(R Z466 u14 14),Z3684,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1253 57),(R Z4698 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,(R Z5375 u112 112),Z2009,Z2009⟩,⟨(R u53 Z2759 53),Z6457,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u16 Z712 16),Z3876,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1450,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1450,Z1450⟩,⟨Z2193,(R Z5566 u112 112),Z2193,Z2193⟩,⟨(R u121 Z2935 121),Z6662,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3260,Z7243,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),Z4134,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R Z5013 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,(R Z5861 u124 124),Z2411,Z2411⟩⟩,⟨⟨Z303,Z3528,Z7700,Z303⟩,⟨Z1128,Z4418,Z1128,Z1128⟩,⟨(R u68 Z1864 68),Z5207,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,Z6206,Z2648,Z2648⟩⟩,⟨⟨Z520,Z3732,Z520,Z520⟩,⟨Z1313,(R (R Z4745 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2032,Z5417,Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z6502,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z749,(R (R Z3978 u14 14) u78 78),Z749,Z749⟩,⟨Z1496,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1496,Z1496⟩,⟨Z2225,(R Z5677 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z6833,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3353,Z7365,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4194 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1752,Z5059,Z1752,Z1752⟩,⟨(R (R Z2449 u109 109) u112 112),Z5998,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3574,(R Z7747 u64 64),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1166,Z4567,Z1166,Z1166⟩,⟨(R u46 Z1935 46),Z5266,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2689 u56 56),Z6274,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z3780,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1337,(R (R Z4763 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R (R Z5486 u91 91) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2890 120),Z6541,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4004 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1533,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1533,Z1533⟩,⟨Z2245,(R Z5732 u112 112),Z2245,Z2245⟩,⟨(R u57 Z3003 57),(R Z6931 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3122 53) 57),Z7083,(R u65 Z23 65)⟩,⟨Z901,(R (R (R Z4039 u14 14) u78 78) u124 124),Z901,Z901⟩,⟨Z1565,(R (R Z4875 u14 14) u78 78),Z1565,Z1565⟩,⟨(R (R Z2294 u112 112) u124 124),Z5777,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3420,Z7599,(R u1 Z193 1)⟩,⟨Z1070,(R Z4285 u112 112),Z1070,Z1070⟩,⟨Z1803,Z5110,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6090,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3633,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1211,(R Z4652 u112 112),Z1211,Z1211⟩,⟨Z1982,(R Z5326 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z6410,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z3854,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1401 32),(R (R Z4787 u14 14) u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2176,Z5549,Z2176,Z2176⟩,⟨(R u57 Z2918 57),Z6602,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3233 u64 64),Z7179,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z4092 u109 109),Z941,Z941⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z4896 u14 14) u78 78),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R (R Z5822 u109 109) u112 112),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩⟩,⟨⟨(R Z254 u14 14),Z3488,(R Z7677 u64 64),(R Z254 u14 14)⟩,⟨Z1113,(R (R Z4344 u91 91) u112 112),Z1113,Z1113⟩,⟨(R u4 Z1836 4),(R Z5162 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z6150,Z2608,Z2608⟩⟩,⟨⟨Z482,Z3691,Z482,Z482⟩,⟨(R u121 Z1271 121),Z4732,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2014,(R Z5382 u109 109),Z2014,Z2014⟩,⟨(R u53 Z2763 53),Z6470,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z716,Z3880,Z716,Z716⟩,⟨Z1471,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1471,Z1471⟩,⟨Z2207,(R Z5571 u112 112),Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z6682,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z3313 u96 96) u112 112) u124 124),Z7259,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R Z4158 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R Z5021 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2415,Z5914,Z2415,Z2415⟩⟩,⟨⟨Z322,Z3539,(R Z7711 u64 64),Z322⟩,⟨Z1137,Z4490,Z1137,Z1137⟩,⟨(R u53 Z1885 53),(R (R Z5219 u91 91) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2660,Z6226,Z2660,Z2660⟩⟩,⟨⟨Z541,Z3739,Z541,Z541⟩,⟨Z1319,(R (R Z4750 u14 14) u78 78),Z1319,Z1319⟩,⟨(R Z2054 u56 56),(R (R Z5428 u91 91) u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u53 Z2821 53),Z6514,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z3985 u14 14) u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1500,(R (R Z4824 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2232,(R Z5687 u112 112),Z2232,Z2232⟩,⟨(R u57 Z2955 57),Z6851,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3372,(R Z7511 u64 64),(R u68 Z164 68)⟩,⟨Z1023,Z4214,Z1023,Z1023⟩,⟨Z1762,Z5071,Z1762,Z1762⟩,⟨(R u46 Z2455 46),Z6018,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3581,Z7760,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1174,Z4582,Z1174,Z1174⟩,⟨(R u46 Z1944 46),(R (R Z5285 u109 109) u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u120 Z2699 120),Z6350,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3791,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1344,(R (R Z4768 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u121 Z2117 121),(R (R Z5493 u91 91) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2896 120),Z6549,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4016 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),(R (R Z4857 u14 14) u78 78),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2254,(R Z5751 u124 124),Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z6981 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40110 ok40110)
