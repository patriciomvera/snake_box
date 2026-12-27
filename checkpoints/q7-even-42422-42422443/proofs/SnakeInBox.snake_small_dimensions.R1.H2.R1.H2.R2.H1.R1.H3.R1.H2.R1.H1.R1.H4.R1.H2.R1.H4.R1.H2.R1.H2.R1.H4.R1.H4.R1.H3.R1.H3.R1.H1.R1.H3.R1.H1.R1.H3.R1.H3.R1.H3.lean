import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1157564759124410608) (lf 1153029269363392572) (lf 90117)) (node (lf 10846892702916925472774) (lf 14630838362) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 7896134307331279798330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811043) (lf 1153049057351761932) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3457325) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 14630469660) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 1153009475469443092) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3293529) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1080961229026328720) (lf 138550008840236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486623764) (lf 9298276023513268551766) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445818464107210014896) (lf 6936696432321592819738) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738707979) (lf 229381) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 9371981913024715604014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 6936615359831718608908) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775325369) (lf 7674737335355692335136) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1138823) (lf 3326217) (lf 1153040264614051902) (lf 1138823)) (node (lf 7046766631) (lf 17046741118) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 9371927876426256826426) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 1153011674090078222) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3277113) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 963883575726948380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 9150566957436944203852) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072813) (lf 7674692292762348781588) (lf 2072813) (lf 2072813))) (node (node (lf 29139004465171) (lf 3408231) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286613) (lf 7896044228741662457902) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 846753702403866636) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 7674692296060883664922) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477269) (lf 95666571739182) (lf 33537319477269) (lf 33537319477269)) (node (lf 16912982202) (lf 16107044916) (lf 16912982202) (lf 16912982202)) (node (lf 17114603739) (lf 1153002877862707212) (lf 17114603739) (lf 17114603739)) (node (lf 9445854496202495295672) (lf 6936768495413189017636) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1613957) (lf 3293461) (lf 1153049061915164752) (lf 1613957)) (node (lf 15637881001) (lf 1117010363385823237) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 13825114190) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 990906276760911886) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918828891648401540) (lf 3293509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 9298194954321929224270) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 1044956069761974292) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 12013854871) (lf 7896125293534955274286) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 936839988602601510) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 6493992592248802672672) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269903) (lf 112159112134708) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 131948912214068) (lf 1597507) (lf 1597507)) (node (lf 2089167) (lf 7674566187574735667212) (lf 2089167) (lf 2089167)) (node (lf 141304224719037) (lf 1153022671488221232) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 335897) (lf 3178785) (lf 335897) (lf 335897)) (node (lf 26941055131661) (lf 1008901980485435420) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 17046683732) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 7010456383720266088468) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3260753) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 1008900880973856812) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 1144040757645852756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111225344864161882050265136) (lf 6936804516513626652694) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5973155865) (lf 3391869) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 8043744282121173909550) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 138003474776124) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783975) (lf 1153022670414479392) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 1080966172666970117) (lf 2617548835) (lf 2617548835)) (node (lf 13758963909) (lf 112162668904506) (lf 13758963909) (lf 13758963909)) (node (lf 17248821457) (lf 7969840193544191967244) (lf 17248821457) (lf 17248821457)) (node (lf 17249067255) (lf 1153035865627951152) (lf 17249067255) (lf 17249067255))))) (node (node (node (node (lf 548871) (lf 1157563659344281824) (lf 1153030368875036732) (lf 548871)) (node (lf 10847144907794593103878) (lf 15435874309) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 15637979301) (lf 6124994650483552600078) (lf 15637979301) (lf 15637979301))) (node (node (lf 1006739467) (lf 3178801) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 16643981340) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551622) (lf 136354877866086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1126030764565676202) (lf 990882087907393556) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 9298122878036193493036) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 8560009910810986151962) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698111123) (lf 5637373957) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 12482723892) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977997) (lf 5682263784414951669772) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238745) (lf 990906277968871456) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597579) (lf 3260685) (lf 8560226106682844512324) (lf 1597579)) (node (lf 3825606697) (lf 1008918475777507404) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7674638246268285353998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 3391803) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994347) (lf 1117005965339246620) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 1080977167783460942) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 1153024868632461332) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980732527781374738436) (lf 3260777) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 9371783754641110941742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 846758100450377748) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 1153024869035114522) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 95666437783598) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 69823216705583) (lf 981896874993221684) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603727) (lf 5903651734897633214476) (lf 17114603727) (lf 17114603727)) (node (lf 1007675) (lf 1153024869706203172) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 1135026961791287386) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 126457662455886) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 140752253468686) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593089371192508422) (lf 3227975) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221903) (lf 1035951066443415580) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595529) (lf 981902372551442516) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270038) (lf 7896134300734210031662) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865737) (lf 120958091026480) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072821) (lf 1153011675298037792) (lf 2072821) (lf 2072821))) (node (node (lf 1564815) (lf 119855827861556) (lf 1564815) (lf 1564815)) (node (lf 14161584323) (lf 1135024762163740724) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 6936714439023520940044) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104664395965) (lf 7674692308155511570480) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1187975) (lf 3178789) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 123151745187868) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 131955757547606) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007727) (lf 8559982885914686996500) (lf 1007727) (lf 1007727))) (node (node (lf 5436088337) (lf 3391829) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8043618180232095678508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 7969840199041750106134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780629) (lf 3506557) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 9298122879135705120814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 140754334220348) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023639) (lf 7674692299359418548256) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 13825515598) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 119859250413626) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345474265) (lf 990896381021896716) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106302) (lf 1153049059767681072) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 1153035866433257532) (lf 286739)) (node (lf 127005338427555) (lf 16107217008) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1144016568389894202) (lf 7047028807) (lf 7047028807)) (node (lf 134156258181284) (lf 6936669404126758780942) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 2885804043) (lf 3309873) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 112155823800348) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 138554572243056) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194605) (lf 990888684977258516) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 8855446056262632734764) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 9371981940512506298464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958515) (lf 6936768489915630878746) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 126452763508764) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860061) (lf 1144016568389681204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 6789068428839538032652) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141303956185273) (lf 8560262115688654241824) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 990910678565584966) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 119852807913477) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 117661435084876) (lf 15638143177) (lf 15638143177)) (node (lf 1108016365787996326) (lf 990893082621181966) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 126450682986524) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 8855401038958056620110) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 990899680093700116) (lf 8523751535) (lf 8523751535))) (node (node (lf 10000416900) (lf 3391851) (lf 10000416900) (lf 10000416900)) (node (lf 12416606359) (lf 117659421818926) (lf 12416606359) (lf 12416606359)) (node (lf 135804116066455) (lf 846759199962005526) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 1153030366593335322) (lf 2056371) (lf 2056371))) (node (node (lf 1319067) (lf 1144009971319816197) (lf 1319067) (lf 1319067)) (node (lf 17114325179) (lf 113255335444532) (lf 17114325179) (lf 17114325179)) (node (lf 17114554583) (lf 6936669403027247153164) (lf 17114554583) (lf 17114554583)) (node (lf 2056379) (lf 1044956070835716132) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1135030259721961479) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 139651802185806) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 6936651393026784149524) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222795) (lf 3391821) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 1144040757645852700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 1144031961552699476) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040714415) (lf 990879889018322966) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 3375481) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 9150512897748741242926) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 936849884207251512) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 7231916398394055458848) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528777233) (lf 12482723845) (lf 53328528777233) (lf 53328528777233)) (node (lf 945866985711370435) (lf 1117012562409111604) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1585320401054597152) (lf 7674638245168773726220) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445872513900345000124) (lf 1153024870511509552) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1187973) (lf 3162407) (lf 1187973) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 102260219002908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 123159932829786) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 6789122476433113088020) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3539285) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 113261241024556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 8855446079352376918102) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347153) (lf 7305793441184017317910) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563942553) (lf 3408255) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 9298140893534214635566) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547387064346) (lf 140751447810128) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 13872496543863466164312) (lf 1153024869437767712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773096719422698307588) (lf 1106004) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 136351925076026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474209) (lf 1153029266142167052) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358969585) (lf 8560136028093227171896) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 140752253845564) (lf 1138821)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 9150548933142830039098) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 6936696425724523053070) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3522869) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1117004865827602460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 139654889193596) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 990893083023835156) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 3473761) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 1008901980485484590) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 9372081019704308629600) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 6936804518712649908250) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 11543814188) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 14362001460) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 7674512144379207122956) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445854497302812360888) (lf 1153049058693939232) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 565253) (lf 3178773) (lf 8560262142076933308496) (lf 565253)) (node (lf 12416524453) (lf 136347495596039) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 131955086458956) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 1153024868229808142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 3178821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 1035945568885194780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 9371927887421373104206) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 990906277163565076) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 3375473) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 131953073193006) (lf 12416508055) (lf 12416508055)) (node (lf 48934106603593) (lf 846766896543399972) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389599349) (lf 1153040262198132762) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319055) (lf 425989) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 1117005965339246644) (lf 1564847) (lf 1564847)) (node (lf 2089179) (lf 1153006176397639692) (lf 2089179) (lf 2089179)) (node (lf 1711436586065690684) (lf 7231970444888118886438) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 335877) (lf 3440925) (lf 335877) (lf 335877)) (node (lf 11745452171) (lf 94563637493788) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 15435874388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803273) (lf 5903651739295679725588) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3408207) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 9371729710346070769708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8265082710607389065360) (lf 1135030259721961556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695761) (lf 7305658333195195957270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 3506553) (lf 3825410069) (lf 3825410069)) (node (lf 1405189058262794264) (lf 981880382318870574) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043081) (lf 1130512370738184252) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 1153018272367902752) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953832472922519257092) (lf 1144037459110920244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101304993) (lf 990893082486964236) (lf 15101304993) (lf 15101304993)) (node (lf 14093884496544902529086) (lf 7674737344151785357360) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3309863) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 13690830876) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 138553095848026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 7674566191972782178324) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3178841) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 123156845821996) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972254741) (lf 9298194958719975735382) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314353) (lf 1153035863883120662) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 32437539397651) (lf 3539327) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 9298167915131978907694) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853203) (lf 17181671523) (lf 14832853203) (lf 14832853203)) (node (lf 13872496542763149099064) (lf 7674728328156437577760) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11611185315) (lf 14362402902) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 7896125300132025040954) (lf 127007486173379) (lf 127007486173379)) (node (lf 141302345375905) (lf 1153035863212032012) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224751841) (lf 1044956072177893432) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124410592) (lf 7674737350748855124028) (lf 155653)) (node (lf 88859811084653856798556166) (lf 15033171973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 8043708259921224646714) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709669) (lf 990873291411587086) (lf 15906709669) (lf 15906709669))) (node (node (lf 1646761) (lf 3506477) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 15033171996) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 138553498501216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 6493992585651732906004) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (node (lf 1080961229026295952) (lf 139649520484396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974708232082422267924) (lf 9372062999808240975958) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8892402629997261095088) (lf 7010483408616565243930) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404224881745549475850) (lf 1089564) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 9298239972726016966702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698569883) (lf 7674485122781442850828) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283625) (lf 990900780410650656) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1204359) (lf 3178765) (lf 140752253861950) (lf 1204359)) (node (lf 3288670245) (lf 17046683655) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 7674593210272011567118) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3309881) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1008919572671741980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 9298167931624653324364) (lf 13893198023) (lf 13893198023)) (node (lf 1941709) (lf 7969840197942238478356) (lf 1941709) (lf 1941709))) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 8855274920576303972398) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 846754801915494414) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 7969840201240773361690) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 11677319173) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198956) (lf 16643981364) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843419) (lf 6936651388628737638412) (lf 1843419) (lf 1843419)) (node (lf 1024123) (lf 1153018272636338212) (lf 1024123) (lf 1024123)))) (node (node (node (lf 122887) (lf 3326229) (lf 1044956074325377112) (lf 122887)) (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 117661569302606) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605859799080) (lf 1153035863346249742) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1080983764853276700) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573325) (lf 9298239990318203011150) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114734831) (lf 140752253517844) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253527) (lf 3359091) (lf 1253527) (lf 1253527)) (node (lf 16577257623) (lf 8043699246124900122670) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348761) (lf 846773493613166640) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852433461) (lf 6789140497428692369440) (lf 7852433461) (lf 7852433461))) (node (node (lf 1564827) (lf 5637570565) (lf 1564827) (lf 1564827)) (node (lf 4765294659) (lf 139646433132596) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465285902542) (lf 990879888347234316) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 141304224653533) (lf 7010609521500759752752) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 598041) (lf 3211553) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 1116988373152940060) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 119861129461846) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 7231817312605183361044) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 3293521) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 1080958476085526572) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1144046255204073556) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 7231970436092025864214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 3416479) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399003) (lf 8265105211006091182126) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1044938474623098940) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089207) (lf 7010609512704666730528) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 13690830853) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 113262180548666) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101206689) (lf 990895281510252556) (lf 15101206689) (lf 15101206689)) (node (lf 17249067247) (lf 990910677089189936) (lf 17249067247) (lf 17249067247))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 7969930291925018607676) (lf 155659)) (node (lf 11745435815) (lf 15436128358) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 15906414757) (lf 7305586271203111387150) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812045835) (lf 3211569) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 16912449564) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 138553901154406) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 6789194534027151147028) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254343) (lf 9150621008329054142554) (lf 65426915254343) (lf 65426915254343)) (node (lf 974965) (lf 1153009475872096282) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 8926167068) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 927843783054671924) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 5903624713299868942348) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 8560226086891635212320) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 3326221) (lf 8560262135479863541828) (lf 1335443)) (node (lf 7046832169) (lf 1035940073407561804) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 9372062984415078187066) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 990888684574605326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 3440955) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349391) (lf 1135020364117164060) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 1117005965339295822) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 990896381558767636) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 112161863598126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 936830092997951508) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 990896381961420826) (lf 2023635) (lf 2023635))) (node (node (lf 10478020865789331144716) (lf 963865986829303854) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 174826577149998) (lf 1008918473160097844) (lf 174826577149998) (lf 174826577149998)) (node (lf 1843407) (lf 6051225687487578062860) (lf 1843407) (lf 1843407)) (node (lf 2072827) (lf 990899681167441956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3277079) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 1144034161046044762) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 131955220676686) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 1153049057485979662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723237347941498886) (lf 3260743) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 1080987063388209180) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573265) (lf 1008923970718318676) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 6936696430122569564182) (lf 16040911055) (lf 16040911055))) (node (node (lf 1761431) (lf 3506547) (lf 1761431) (lf 1761431)) (node (lf 1107986675349635222) (lf 8043708253324154880046) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769417) (lf 140749300326448) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 6936723457217891975200) (lf 2023543) (lf 2023543))) (node (node (lf 855771900466610318) (lf 123154362794036) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 1144031961552699444) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 6936768482219049484300) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 139104127525053) (lf 7969840213335401267248) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253511) (lf 3195173) (lf 1253511) (lf 1253511)) (node (lf 59926403915789) (lf 131948911951900) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 136353804124246) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 1153006176934510612) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3424597) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 8264979109117012951084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363537) (lf 990895282181341206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416393365) (lf 3539325) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 9371909855430677545006) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 936853182742134846) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 7969840204539308245024) (lf 2039929) (lf 2039929))) (node (node (lf 801734203301724323) (lf 688133) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 56630687948871) (lf 123157785346106) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961569) (lf 1153025967607234572) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304359002361) (lf 7674692312553558081592) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 990910677894496316) (lf 548883)) (node (lf 15503515811) (lf 16643981317) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 129757942939812) (lf 990876589946519566) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 9597722763) (lf 3375413) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 981896874993221660) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 139654083887216) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 1153018271562596372) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 9298167914032467279916) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 9298240000213807661152) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974947) (lf 7969786158045244817434) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 138547391594524) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661785629) (lf 13690830900) (lf 33538661785629) (lf 33538661785629)) (node (lf 123160135155916) (lf 6936642381429482881036) (lf 123160135155916) (lf 123160135155916)) (node (lf 141303956054201) (lf 1153040262600785952) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 106501) (lf 3260687) (lf 140752253927494) (lf 106501)) (node (lf 12416524455) (lf 123151745449989) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 119860458373196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1108013067185733798) (lf 1153022669206519822) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 81000834017453136398098436) (lf 3309887) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770743823) (lf 131948912214044) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412305) (lf 9150548944137946316878) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 1153029266679037972) (lf 7584211023) (lf 7584211023))) (node (node (lf 10201768068) (lf 3457387) (lf 10201768068) (lf 10201768068)) (node (lf 12819308711) (lf 119858445107246) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 1130506870629826582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 990906277566218266) (lf 1728691) (lf 1728691))) (node (node (lf 10805764239) (lf 1144009971924451374) (lf 10805764239) (lf 10805764239)) (node (lf 12819325103) (lf 963883575726948404) (lf 12819325103) (lf 12819325103)) (node (lf 1794263) (lf 7010456379322219577356) (lf 1794263) (lf 1794263)) (node (lf 1711436586065756268) (lf 140752253648932) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 139271) (lf 3195163) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 1135033558861054054) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 14362001492) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 7969669061156398088212) (lf 16175145161) (lf 16175145161))) (node (node (lf 13892968591) (lf 3457357) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651750) (lf 1135039055815114780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1135026961187029076) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 1153009475603660822) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410071) (lf 3408249) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119913) (lf 9298086850338686091310) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 855787289937690684) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 7305703374689027883040) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297054836503805968) (lf 12483338298) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1613893) (lf 1144034160575987764) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 990888684440387596) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513899808129212) (lf 1153025970023153712) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1253509) (lf 3211559) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 963872580610506780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 126458467762266) (lf 121509793800333) (lf 121509793800333)) (node (lf 614443) (lf 6936696429023057936404) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3408215) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526761) (lf 11543412780) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 9298167937122211463254) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 990899680227917846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14564139161) (lf 3441023) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 9371927869829187059758) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547386998810) (lf 120960775381080) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 13872496543863466164280) (lf 990896382364074016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132748219717271556) (lf 14362001413) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768226848774) (lf 138550948364346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441489) (lf 990900779068473356) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358969569) (lf 1153024871048380472) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1153049060572987452) (lf 1204357)) (node (lf 2751782949) (lf 16912449543) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 7674566188674247294990) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3178809) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1135019264605519900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 9298086866831360507980) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 8560117993903508357140) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 1144009971319865390) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384967) (lf 9298276032309361573990) (lf 14564384967) (lf 14564384967)) (node (lf 811059) (lf 990893083426488346) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 918828890909671468) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 14630469684) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553499295948) (lf 7969660049559096819724) (lf 138553499295948) (lf 138553499295948)) (node (lf 9445854497302812229816) (lf 8560036937906308562980) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1155205) (lf 3195157) (lf 1153040265822011472) (lf 1155205)) (node (lf 15637749925) (lf 139646433132549) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 136353133035596) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243881) (lf 1153029266276384782) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918813498284261508) (lf 3195205) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 1080981565829988380) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 8855446074954330406990) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 1153035863748902932) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252047977019793414) (lf 3408241) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16577405095) (lf 136351119769646) (lf 16577405095) (lf 16577405095)) (node (lf 66526426882133) (lf 936838889090973732) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131093) (lf 1044956070164627482) (lf 8121131093) (lf 8121131093))) (node (node (lf 1564833) (lf 1089588) (lf 1564833) (lf 1564833)) (node (lf 17114325167) (lf 1144027563506122804) (lf 17114325167) (lf 17114325167)) (node (lf 17114521807) (lf 6493974566855176880140) (lf 17114521807) (lf 17114521807)) (node (lf 14020088513050675347516) (lf 1153024869840420902) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204817) (lf 3473693) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 1008900880973791260) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 16107044948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803241) (lf 6493947549655459119124) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731791) (lf 3440975) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 11543150636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 1144037459110920276) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 6936768487716607623190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 3187075) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 1080959575597416494) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 936852083230507068) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 6936804522011184791584) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164750401552) (lf 102260219002885) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953868501719538221060) (lf 1144040757645852724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101272273) (lf 1153022669072302092) (lf 15101272273) (lf 15101272273)) (node (lf 1720444884832141374) (lf 1153030368069730352) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1384593) (lf 3326247) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 13825064988) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 139652607492186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 7969714097152671875092) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3211609) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 126455380754476) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327403610133) (lf 9371981935014948159574) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506789224625) (lf 140752253534230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50029725442067) (lf 1105925) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029098) (lf 8855473078959908634670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853195) (lf 17181925596) (lf 14832853195) (lf 14832853195)) (node (lf 141303956299993) (lf 7969876233336327274528) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11611218085) (lf 14630469637) (lf 11611218085) (lf 11611218085)) (node (lf 127008023044291) (lf 8043699252721969889338) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 990910674673270796) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 141304224686305) (lf 140752253812792) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 548869) (lf 1157564759124345056) (lf 7969885255928744820796) (lf 548869)) (node (lf 10847144904496058220550) (lf 15033475168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 8855364999165921312826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16443580613) (lf 1153002877996924942) (lf 16443580613) (lf 16443580613))) (node (node (lf 7379454317793767374980) (lf 3522861) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 15435874332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 6936714443421567451156) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 1144008871808499756) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308434414017740820) (lf 9372081014206750490710) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818464107209818288) (lf 7674566195271317061658) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404368996933625331722) (lf 229383) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 14698504347) (lf 990869992742436876) (lf 14698504347) (lf 14698504347)) (node (lf 141303956283609) (lf 1153030366995988512) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1204363) (lf 3195149) (lf 7674737355146901635140) (lf 1204363)) (node (lf 3825541157) (lf 17046757502) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 1153012773601722382) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7453250302387237781643) (lf 3326265) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1035941170838618140) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 963883575726997582) (lf 13893165199) (lf 13893165199)) (node (lf 1941677) (lf 990895282047123476) (lf 1941677) (lf 1941677))) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 9150422825756193669166) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 936826794463068174) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 990895282449776666) (lf 2007251) (lf 2007251))) (node (node (lf 33537050976269) (lf 11678031918) (lf 33537050976269) (lf 33537050976269)) (node (lf 16912982188) (lf 16912449588) (lf 16912982188) (lf 16912982188)) (node (lf 17114603735) (lf 990874390789013516) (lf 17114603735) (lf 17114603735)) (node (lf 1040507) (lf 990893084097576996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 188423) (lf 3162391) (lf 140752254074968) (lf 188423)) (node (lf 3154485291) (lf 1008926172358901850) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 119860592590926) (lf 13893198019) (lf 13893198019)) (node (lf 16175145191) (lf 990910674807488526) (lf 16175145191) (lf 16175145191))) (node (node (lf 43433863553039) (lf 3162439) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221927) (lf 1135026961187029020) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595533) (lf 9298276019115222040654) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 1153049057888632852) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429659287) (lf 3391859) (lf 14429659287) (lf 14429659287)) (node (lf 855785096216887446) (lf 9371864819434403758126) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287332425) (lf 846773495223779376) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980582645) (lf 6936714450018637217824) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237135) (lf 8926167092) (lf 1237135) (lf 1237135)) (node (lf 13356277955) (lf 1008923970718318644) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 8560009903114404757516) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 7231970450385677025328) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 598057) (lf 3244321) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 426012) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 7674539170375017906196) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 3342673) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 1144008871808237612) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 7305757412386998288406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393367) (lf 3441021) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 8855401021365870575662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 1130531062436134972) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 7231970441589584003104) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 13691297868) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 12482936890) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 8560136003903971360780) (lf 17248821409) (lf 17248821409)) (node (lf 141304358887615) (lf 1153040263674527792) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286731) (lf 3195139) (lf 990906279847919676) (lf 286731)) (node (lf 15503532199) (lf 15436144742) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 963872580610719802) (lf 5436416071) (lf 5436416071)) (node (lf 16443285669) (lf 7674521152677973508110) (lf 16443285669) (lf 16443285669))) (node (node (lf 5033271307) (lf 3244337) (lf 5033271307) (lf 5033271307)) (node (lf 130304812916909) (lf 17046683676) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 139653412798566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 6936768486617095995412) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 8265123224305089069100) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 9372026973210245202010) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 6936714446720102334490) (lf 958563) (lf 958563))) (node (node (lf 14698111115) (lf 5637373959) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1008908577555300404) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 6051198665889813790732) (lf 139103053766861) (lf 139103053766861)) (node (lf 136905641107641) (lf 1153035864554209312) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597587) (lf 3162383) (lf 140752253911108) (lf 1597587)) (node (lf 7046897705) (lf 1135019265209892940) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 113263388508236) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 1153018271159943182) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3473723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 1144027563506122780) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1144027563506171982) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1153025968144105492) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 3342697) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593222676) (lf 113261375242286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650887) (lf 972858890016981012) (lf 16577650887) (lf 16577650887)) (node (lf 2023603) (lf 1153025968546758682) (lf 2023603) (lf 2023603))) (node (node (lf 10805797015) (lf 981880385338818606) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 1117004865827602484) (lf 12819325103) (lf 12819325103)) (node (lf 2089185) (lf 6493947545257412608012) (lf 2089185) (lf 2089185)) (node (lf 2089211) (lf 990906278237306916) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1237127) (lf 3293463) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1117015860944044039) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 136353267253326) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 5903633724897170210836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105863934074886) (lf 3342663) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015105872015) (lf 1080990361923141660) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595473) (lf 1080981565829988436) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911023) (lf 7305631311597431685142) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (node (lf 1107989974287171734) (lf 8486430111093989425198) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103971162662587912732344344) (lf 140754334122032) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 6789194540624220913696) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 136347495333895) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1008926169741606964) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769312) (lf 7231916387398939181068) (lf 193520556769312) (lf 193520556769312)) (node (lf 9445872513900345131228) (lf 990895283926171696) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1384583) (lf 3260709) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 12482723868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960662733) (lf 138552827412566) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 6051252713483388846100) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3473749) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795126800) (lf 8855274919476792344620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 9371927891819419615318) (lf 14430134467) (lf 14430134467)) (node (lf 141303419363505) (lf 8560136009401529499670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563877013) (lf 3359103) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 8265123225404600696878) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 120960238510160) (lf 1794139) (lf 1794139)) (node (lf 66528440164409) (lf 990895282852429856) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1351717) (lf 1089620) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 126456320278586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474257) (lf 7674728317161321299980) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304359002353) (lf 7969840217733447778360) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 1153040264479834172) (lf 548899)) (node (lf 15503581351) (lf 16644087928) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 134155989450916) (lf 1153006176531857422) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 10403029131) (lf 3424565) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1008918473160097820) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 138555109113976) (lf 14027448523) (lf 14027448523)) (node (lf 8389500973) (lf 6936804515414115024916) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9372062976718496792620) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 9372026976508780085344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974931) (lf 990888685379911706) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 139646903238684) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810925) (lf 13825065012) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295962) (lf 7010429357724455305228) (lf 138553499295962) (lf 138553499295962)) (node (lf 136904835801273) (lf 1044956070567280672) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3293455) (lf 1153049061244076102) (lf 172037)) (node (lf 15637749927) (lf 123151745449991) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7674692289463813898254) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 136347495596060) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 990900779605344276) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3539307) (lf 1237015) (lf 1237015)) (node (lf 12819308695) (lf 123156980039726) (lf 12819308695) (lf 12819308695)) (node (lf 1777753) (lf 846761398985261082) (lf 1777753) (lf 1777753)) (node (lf 1126035163149123762) (lf 1153035864151556122) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12819112087) (lf 102258474123269) (lf 12819112087) (lf 12819112087)) (node (lf 140200551866543) (lf 1008919572671742004) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114554575) (lf 7674539165976971395084) (lf 17114554575) (lf 17114554575)) (node (lf 14020088513050675347516) (lf 6936768496512700645414) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204807) (lf 3244315) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 1144050653250650117) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 14630469716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712016073) (lf 990874391325884436) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1144050653250650140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 1144034160575987796) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 990882088041611286) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 3424633) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423310975000) (lf 9371873826633658515502) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 882808887701962812) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 7674638256163890004000) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756950164750401552) (lf 12483354682) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 46734412161093) (lf 1080987063388209204) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1153018271025725452) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 7969876242132420296752) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384581) (lf 3227943) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 981886979388424220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 131956025983066) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133264657432618) (lf 7010483405318030360596) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 3424599) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 117659287601196) (lf 97318524526737) (lf 97318524526737)) (node (lf 981902380672499858) (lf 9371954913417183887446) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 1153030366324899862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 8486511175887282241582) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388194831515674) (lf 140751984681048) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466033208) (lf 1153025968949411872) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773132750418941878276) (lf 14362386518) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 118210990497987) (lf 139650460008506) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709622460577) (lf 1153030365653811212) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358904033) (lf 990906279579484216) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 8560226103384309628990) (lf 1335429)) (node (lf 3288670247) (lf 16912539772) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 990879888481452046) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3211577) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1144026463994478620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 9371873843126332932172) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 1153022669609173012) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 102266258800686) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577667287) (lf 9372063008604333998182) (lf 16577667287) (lf 16577667287)) (node (lf 679987) (lf 1153022670011826202) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 94563637493765) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685099180) (lf 15033172020) (lf 12685099180) (lf 12685099180)) (node (lf 15101288663) (lf 990873291277369356) (lf 15101288663) (lf 15101288663)) (node (lf 9187586568371679461560) (lf 1153012775078117412) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1220741) (lf 3227925) (lf 1044956073788506192) (lf 1220741)) (node (lf 12416589993) (lf 1008923970718318599) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 138552156323916) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 990900779202691086) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 1117010363385823260) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 9298167932724164952142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 990910675210141716) (lf 8523735087) (lf 8523735087))) (node (node (lf 1252047976952643590) (lf 3441009) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16577405079) (lf 138550143057966) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603545) (lf 846767996055027750) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131061) (lf 140752253567002) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111055) (lf 425991) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 117653516222516) (lf 2089151) (lf 2089151)) (node (lf 1761487) (lf 6936696424625011425292) (lf 1761487) (lf 1761487)) (node (lf 1711436585663037500) (lf 6936804530807277813808) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 335889) (lf 3490077) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 1080958476085461020) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 16643981396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579047833768) (lf 6789095454835348815892) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473615) (lf 3457359) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 963864884029063212) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 1117019159478976596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 990888685111476246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 3219847) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 1116988373153251374) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 972880880249536572) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 7969822190140798730272) (lf 16712130775) (lf 16712130775))) (node (node (lf 123156108083344) (lf 102263507550266) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953868503918762827780) (lf 1144046255204073524) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17248821465) (lf 7010609501709550452748) (lf 17248821465) (lf 17248821465)) (node (lf 1720444884832075838) (lf 990906279042613296) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1646737) (lf 3375405) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 688156) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 126458870415456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 990879888884105236) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 3227993) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 131952938975276) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 9298239994716249522262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303419117745) (lf 1153049058022850582) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 32437539397643) (lf 3489890309) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029082) (lf 9150620984139798331438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 5903597691702104670220) (lf 14832853147) (lf 14832853147)) (node (lf 141303956299961) (lf 990899680899006496) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 774711505958748292) (lf 14630821978) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 9371864826031473524794) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 1044956069225103372) (lf 843875) (lf 843875)) (node (lf 141303956250849) (lf 990896384243122236) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 90119) (lf 1157564758855909600) (lf 990900782289698876) (lf 90119)) (node (lf 10847144907794660253702) (lf 15033491552) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 9150512904345811009594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580581) (lf 5903633721598635327502) (lf 16443580581) (lf 16443580581))) (node (node (lf 1138699) (lf 3457327) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 16107044892) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 131956831289446) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 7231862348601457147924) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 8855446081551400173658) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445818464106941382832) (lf 990879889286758426) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 1105948) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 9372062977818008420398) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 1152999579327774732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303956283577) (lf 7969930276531855818784) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 3244301) (lf 7969930296323065118788) (lf 1335435)) (node (lf 7046766629) (lf 963882479369502796) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 6936768483318561112078) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 1080977167783411740) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 981897974504915022) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 8560136008302017871892) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 3228009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 9297996778346138517550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 140754333843470) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 8560136011600552755226) (lf 2007219) (lf 2007219))) (node (node (lf 10478020867438799962132) (lf 927837189810274350) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 17046683700) (lf 1564735) (lf 1564735)) (node (lf 1843415) (lf 1153003977374351372) (lf 1843415) (lf 1843415)) (node (lf 1007707) (lf 8560136017098110894116) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3211543) (lf 140753059414120) (lf 319495)) (node (lf 3959791659) (lf 1035947769988956250) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 123159127523406) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 1153040261392826382) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 1144034160575987740) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858316945) (lf 9372062995410194464846) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194287) (lf 1153006177068728342) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237139) (lf 3424627) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270054) (lf 927837186387722286) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769429) (lf 1130506872374657072) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 990882088712699936) (lf 2040053) (lf 2040053))) (node (node (lf 1564823) (lf 5637570567) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 1117010363385823284) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1153009474932572172) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224522429) (lf 7305757426680649449520) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 79791760605869320014184452) (lf 3277089) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 5637570588) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 126458199326806) (lf 121509793849485) (lf 121509793849485)) (node (lf 909411) (lf 990876590349172756) (lf 909411) (lf 909411))) (node (node (lf 3288604689) (lf 3375445) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 102266124582956) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 8855419057754612645974) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074449) (lf 7674692293861860409366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877015) (lf 3473789) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 9150548926545760272430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 140750105632828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023655) (lf 7305757417884556427296) (lf 2023655) (lf 2023655))) (node (node (lf 12013838499) (lf 13825064965) (lf 12013838499) (lf 12013838499)) (node (lf 47834057990211) (lf 117660227125306) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890961617) (lf 1153024868095590412) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249067199) (lf 140752253747248) (lf 17249067199) (lf 17249067199))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 8560226102284798001212) (lf 548875)) (node (lf 11745419427) (lf 16107044869) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 1008908577555513402) (lf 5973286983) (lf 5973286983)) (node (lf 134156258181316) (lf 1153003977508569102) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1812062219) (lf 3260721) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 927853678659469340) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758518798) (lf 136355548954736) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194637) (lf 7969786154746709934100) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 9150566939844758159404) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788998) (lf 9298194964217533874272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958547) (lf 1153012774407028762) (lf 958547) (lf 958547))) (node (node (lf 14698373275) (lf 119855693643804) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1080966172666970164) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 6493920523659648335884) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956185305) (lf 990910676015448096) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597603) (lf 3211535) (lf 1153035867104346182) (lf 1597603)) (node (lf 11342766245) (lf 1035941172919189582) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 13690896460) (lf 15638077641) (lf 15638077641)) (node (lf 1108016365787996358) (lf 6936804512115580141582) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 117653516222492) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 8043744299713359953998) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 7305793440084505690132) (lf 7584211047) (lf 7584211047))) (node (node (lf 83572884127876) (lf 3359083) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308723) (lf 11677630510) (lf 12819308723) (lf 12819308723)) (node (lf 14430036119) (lf 120956211978260) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 7969876230037792391194) (lf 2056403) (lf 2056403))) (node (node (lf 10805797007) (lf 1008901983103090734) (lf 10805797007) (lf 10805797007)) (node (lf 1564859) (lf 1144026463994478644) (lf 1564859) (lf 1564859)) (node (lf 14698602703) (lf 6789095450437302304780) (lf 14698602703) (lf 14698602703)) (node (lf 2056411) (lf 1153035864822644772) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1368199) (lf 3326231) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1135030259721961477) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 138552290541646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 6789077440436839301140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745239183) (lf 3375437) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 1135033558256893980) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 1117010363385823316) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 7969714098252183502870) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 3252619) (lf 1677910037) (lf 1677910037)) (node (lf 1107989973884518550) (lf 8855364992568851546158) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048106303450790821912) (lf 846777891659677752) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 6936768493214165762080) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777241) (lf 139646432870405) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 1080983764853276724) (lf 14161633475) (lf 14161633475)) (node (lf 193520556703776) (lf 7305703363693911605260) (lf 193520556703776) (lf 193520556703776)) (node (lf 9445872513900345131196) (lf 8560136023695180660784) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1646727) (lf 3309861) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 927843783054671900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 139652339056726) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 6493974571253223391252) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 3490133) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 112161729380396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 8486511197877514797142) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1153024868766679062) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 3383707) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 9150566940944269787182) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547387064394) (lf 138003474939984) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 66527500640313) (lf 8560136014899087638560) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88253503491431971867082756) (lf 688135) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 131953878499386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 8560172032700990390284) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304359002337) (lf 990895284463042616) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1044956072446328892) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 134156257886372) (lf 6493974567954688507918) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 11476770955) (lf 3506485) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1080976068271767580) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 139654620758136) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 7969822183543728963604) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 11677368366) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 9372063005305799114848) (lf 14564384979) (lf 14564384979)) (node (lf 974899) (lf 1153018271965249562) (lf 974899) (lf 974899))) (node (node (lf 33537319477275) (lf 11543085061) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810909) (lf 688180) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 7305577262904345001996) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445854497302812360920) (lf 140752253616160) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 303109) (lf 3326223) (lf 990910679236673616) (lf 303109)) (node (lf 11879653541) (lf 123154362794068) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 126457528238156) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 990895281644470286) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 139646433132572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 9371909873022863589454) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 1153030366190682132) (lf 8523735143) (lf 8523735143))) (node (node (lf 1252013892092182534) (lf 3285391) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16577454265) (lf 126455514972206) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348821) (lf 846764697520144416) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 990910675612794906) (lf 2007157) (lf 2007157))) (node (node (lf 1319063) (lf 102263507337268) (lf 1319063) (lf 1319063)) (node (lf 17114325179) (lf 1080977167783411764) (lf 17114325179) (lf 17114325179)) (node (lf 1794255) (lf 990876589812301836) (lf 1794255) (lf 1794255)) (node (lf 1711436586065756220) (lf 1153018272770555942) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 335879) (lf 3375389) (lf 335879) (lf 335879)) (node (lf 12550791339) (lf 11543085084) (lf 12550791339) (lf 12550791339)) (node (lf 12248998395249496195084) (lf 15033172052) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712016041) (lf 1153003977911222292) (lf 16712016041) (lf 16712016041))) (node (node (lf 1187857) (lf 3359055) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906966728) (lf 1080987063388209236) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 1153011674626949142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797333) (lf 3449251) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 963865983540953134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 891816086956720188) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 990888685782564896) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455658008) (lf 918836583665713157) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926090784102505085681668) (lf 1135030259721961524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821469) (lf 6936804511016068513804) (lf 17248821469) (lf 17248821469)) (node (lf 1720444884832141422) (lf 1153029268558086192) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646725) (lf 3260711) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 1008908577555300380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 136354072559706) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 7231844334202947633172) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3490135) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 119858310889516) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972369429) (lf 9150621006130030886998) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419314385) (lf 990906277297782806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8855446057362144362542) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 140751984877656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 113643491687329514818043960) (lf 7305793446681575456800) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11342749859) (lf 14362001415) (lf 11342749859) (lf 11342749859)) (node (lf 127008023060679) (lf 7600977394952135344186) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441441) (lf 990906276626694156) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304224751857) (lf 1153035866164822072) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1153035866567475262) (lf 1597573)) (node (lf 3825541159) (lf 17046683653) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 9150566947541339553850) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 1153009475066789902) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3227961) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 113255335444508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448463) (lf 963882476215369804) (lf 14027448463) (lf 14027448463)) (node (lf 16175177901) (lf 7010609506107596963860) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 7600896323561772761134) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384919) (lf 138001326563388) (lf 14564384919) (lf 14564384919)) (node (lf 111830139851395718072385586) (lf 7305757414586021543962) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 981879285692973100) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 15435874356) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101288655) (lf 8559955859918876213260) (lf 15101288655) (lf 15101288655)) (node (lf 9445854497302006923448) (lf 6789194542823244169252) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1351813) (lf 3277077) (lf 140752254009424) (lf 1351813)) (node (lf 15637815465) (lf 1035945570965700694) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 139651667968076) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757367775272) (lf 1153030365788028942) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918828891447050372) (lf 3260741) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1135024762163740700) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 9150621001731984375886) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 1153040261795479572) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 12819259559) (lf 139649654702126) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348809) (lf 1130506871703568422) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566549) (lf 1153049058291286042) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269911) (lf 1105972) (lf 1269911) (lf 1269911)) (node (lf 17114325167) (lf 123151745450036) (lf 17114325167) (lf 17114325167)) (node (lf 2089175) (lf 7010483400919983849484) (lf 2089175) (lf 2089175)) (node (lf 141304224719069) (lf 990893084902883376) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 598033) (lf 3522845) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 11677319196) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 16912449620) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 6936669407425293664276) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3244369) (lf 5435957263) (lf 5435957263)) (node (lf 26941189365801) (lf 981879282806980652) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609906933904) (lf 1135033558256894036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992432) (lf 1153018271696814102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 3375485) (lf 5972959257) (lf 5972959257)) (node (lf 136351858360472) (lf 1144009971320127534) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930329) (lf 120958896332860) (lf 136904298930329) (lf 136904298930329)) (node (lf 2040055) (lf 990893083829141536) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1144050653250650164) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 7674692288364302270476) (lf 15101272225) (lf 15101272225)) (node (lf 14093884496544902529086) (lf 8560226095687728234544) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384601) (lf 3440941) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 14362001436) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 131956428636256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 8560009907512451268628) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3277145) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 136350985551916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544182333624451366932) (lf 9372026971011221946454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445818464107210014928) (lf 6493974574551758274586) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 102258473926661) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9298194936729743179822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 6493893502061884063756) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 1153029267484344352) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 927843783457488954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811075) (lf 140752253452300) (lf 811075) (lf 811075)) (node (lf 9482770506747171700960) (lf 1153025970828460092) (lf 9482770506747171700960) (lf 9482770506747171700960)))))))
set_option maxRecDepth 524288 in
private def p38131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237a8d1c0f3010924360b980848fbf1d542748571121a2474457897706d219b43ef51a185ee467e36382d6a33b054c0b08510a337415c39f86630f6515de1b491950aed46662c3868909e613c4129824f0061465e18b8315225d45063d686cf2281465645888b7121d464e3d687610d921fa2843d087120923d64ab88f491b31acc256867511b212228c8c173047a463e07f8084a1331ea40bf9098a31b22dc4584925928224921fec3fd0c5d25b64b688a70fb31e943ec871706c9462e846895ea3131b7c16e82d2a30f13a42b7518581060c128c1c7b10f9e1c9c1bd48d191a246064b1891491af25bc46b50fd8bfa43f28bfc7530d6e1f5a8bec3eb0c39449648d9124a10b1a5c0559084a2f741248bcc23d06bd45de297834ea2eb3aac0d08f72a2e71314253513188560212829c7b120a20e048298315062e44c28b8c69b100d21464ad8850a2df219c8b6c81d00cd41463d8868704b60974828493190ca227e4a7889e91b324c44b188d891472444451516b89d214428b4c69d0dfd205640a87d6a2cf1ac43eb4933926619d28b2c69f088e1122408c81112c1458e25686e2a1e70c3c88148158f4e25b44b888151022257c48390f30cc61ee28b0c17720b1443e3d384390d26443a8afc2570d1145768978688a2b7246c4b4913b2249455e3d3891b22ae44928acc25121ed455e48287d7102a1c2c4af87b2a2ab25bc48251258f4e15cc2b8866b22491f763d287dca2a70ff482751518d761f7248dc7a312da25c440a881112be241c8a848139026246a830c7b120c145462b985710cc61c3c3d9514f84ba062c891c3af224543de3d8830f21ed451629b8510a0b31ec418783af06f915963d890588ac31a548a287d686031584040856485ff0c0403d82fea29b1da40a5834ea2971a7c1d244498d8a1a22222c449088a00c28a4c7a50ea61adc3ec46218bfa18828a3c43d22251ef639f87bca28b44043dc51438fda1fa28a0c3b50fd144fe1dd87e8a27b08d41178610925f116487488cf0e32235640a892f0ce9220e46a891d110544ee409890ca2731e9489a87b3226f257c40a890512da41d289ac43b0d761e94385870f0fae13742b7513392c6241a898c44d089600c2897c443087e00c2896c7d709bb1374483512b81460f3c08d8030a2530e6c354829a85830b041815127a1fe25ca892c7150fad448e3d8830f070544863aa87d6a23f259c469c94111a544762c786a70fa5446e34884ad086e02ac22c51198dbe445e4b089631275445682a8938a2271aac85f511188721e94887c9711022241c4b6881512be1ecc387856ea21b1ac4885c7a50fb144263a486a10c213ab67ba8ead033e37aa883c0d304ae0ecc16b510584ae0b5a881c76902960d22880d0e312d943fe4ab8922856f092415b50fd87d6188287dc0f7060543e633a890b128224ca87bc3af06f5420684087dea1eb05fc84150f38f4e15bc38787b6a1e3199433986e305561232877c4e50a1d43b633b90ec8faf1e943eb50ed8e921842874c56f08b243a448250eb92da43a64b788cea1cf05cc1af50e5920a438e4b7895e910f250444350e186b2019c450881d926e207286fc3130e6a045c1a450dd878a100286dc04f0c460b1410b50d981f6077205cc03b051602e286bc83b21ab257443150d381c2074a868c111021e1cd202cc05d00b2022c05650cf8d8e030405c869d01320964344412d807a0c4c0964133807a04ca827c767209d433628b851d0e693e4608d858309e93e2e7c58f9108363e1a7c5c41d08323e2a865c03d02d60212864c62b0d11431e0f181fca18b01441e5843d07fd430e027824d049e085a7c0c231045e0a6a7bbcf77081a102c7bc4f779f02104c7bb44a389460f2c1ff504da09a4304202840309320f1423c50c1883e108423c504d8946413285fc7b104a21a2285ec6cb217710f434450b980760a5423880bca16f013c1198084a16b043409650b384520d52858c10d02d604b2857c24d0d5642b622086889117088c006800104ca07bc44582e88a5b14b42938734a157108424c84dea1531bdc27050a780a2109404250a59f321b6c7c650a385160c12850c2912139427e84e80bb0d560a6a84ec03b0171222e445886b92ba21aa462c95b11891eee40a895f0f75426e3d188a7115e2054409895f121a15c42b9870f0cc61eea84cc36b0e3a15d284bc7ab0d421d243e75095885e0212455c94712ae22aa849c10b0261424603c8562a11f139429b850e831306240c68030a11b25bc453508b837a0d3a844d06d0b91421e4b7891289bb20444b844d789ae01f426e5085895610dc22c48a98f4a22a44578811102625c448687d70cd615ca13ac69704e9420e3d283a90d7a09243ee9081a0ce0da283fc1250a0141f629b85c8a0f721244a78830a0f31da439a50778f5e11042c350758f4a1aec21d87d70e2a15ba839c7ab0d4e11043ea87250b0d41c62148796a0df0c3c39a506da0aa244a835c7410d2a0e543da50698f620c3c1bd506792e241964b188a884eb02ac13a506386120d92830c30f04ae0dea82fc4ab0b914176215865ca0b71e944828907102a20444af89710f66197c3eb5059861e0df282bc7a709ce15ba82ac96f12d9414e2c38733070141462c384f109e600c2827c6cd042a18d2826c3cb080d412e21b83eb0911412603c807f0609) (ReplayFast.packedGroup 6 0x1ea42bb48d9886e236284fc6bf21e142663d390e8a0c70c4c8fd45618f461582826c43921311f7e3d487dea0971e8c8cd4f918076433a50ec03f218d25be01d909e92c71d5c8be495d8d1a44424adc0512099255e35c904a92ab17f4906494f8f5a44fa453c1a1114d25363d49062929701148de4949847a28724a1c7a523b925063ae91fc927f1e9c8c349378f5a450a494c5171f21249e07b90a286d31ea41b44127806a049a30ec5fd0c3907c601b81f083e700dc0f941ef806e07ba1ecc03907b10f5e01c83d687b700e41ed40b1806602c2056c033015902be01980ae816700cc0594139808a04e209ec045027904ee022813a826f011409b412b806a04aa063c043018d032e02180ca8193010c06440cd80860332101c0470405081602382048403011c1004209808e08221eec03907b907d601b81f4840f011c1034129806a04a21f7c04907dd0fc602483f087db01241f643f380920fca3edc7a50fb5187e2fe861e91d3258c474481f92de207a48fc96f123d005e49b8016917f24dc45f4877926e21da436c93710d920a649b8828923b24dc494488f926e223a419c9371065238649b88e0919724dc46548c9929e249a45ec94f117921d64a788749093253c424483d929e20f245bc94f1191226645b8898910b22dc442485f916e217a47bc91d11ed23be48e88ee90bb247442e4933928224ca496c941127d23ae4ab8954912b255c44a48c392ae23aa45ac8b5118524ae45a892c920722d448148e5916a2392466c8b511992446488892a9167244445948919222224243cc91110f121be488886e901b257440648bb92ba22ea429c95d10a5202e4ad880a90e3256c438471f929a1c7a49ac94b0e3d20864a4871e903f250c38f4675926a19d2033c82100cd206640f8066902f2064033480f902e019a00bc80f002d20364068016a1030ea435e87a502fe092484048b1916222dc4bc910a920f258c4838574a2a31e948a843658f520d921b6c7a906d90d9e3d4836686d71ea41b547b38f461eca3dcc7a30f7115ce3d385728adf1e9c2b745718f4e15c22bac7a70ae9482e028920a899b1a7c26651f18f5a47c28e9c7ad23a547d634e91f4941b1eac50651a1849a468286dc23121b502e607b80b8a1bb014486e512984a244a2883c6d1220d44763d5911ca4371aec89044a380a2128a858c03d216142d601e90b4a17303e485c4217809e085a201c0510805101e02884068803014420043ff80a20ffa202c05108091fa63d687e887071ec41c145878f5e161a839c58d20e51f463d587d0817f00ec05f40bb807602ea098c03d0261035602580d4a12700f484940bd807602f2060c03b018104be01e812e83fb00fc0fe43e380820f8a1bdc7b106f50df63d8837c86ff1ec41bf43818f620e02835c7a320d51f563d587d48fa71eac3e947cf8f561f3a3e6c7ab0f99473e34c91cea3ab1a7c8ea480b9016005a04fc09f0d1148666488b3d05c22c0290bc403079a1cd290ac25d04b61cd4909c4ed09de00c2908cf712022171c80a455382b600e42a94d659aca0d1a907c3cf089e009427a520d8d6e187a905c3cb08010b56025804f05a9482610a91e6a40f1d1c3288796a40b0c3c1d7914c87fb1d74362864907f9480e21b84ab0919133617d84cca3f30d748fc50718e8e41c43074f1d9e2e06546ea4b7f9d3a064c78e47a18d7a1adc5bf479f8f3e1c843d052019bd23aac0cf8f728abf05c40ee455d8aba157a8ffc193033e36da8fec55b0a6547ee8dc802b0226085c1a751f986b602128fbc75f0cb60d6c3cc45fb836217ea8fac6c5098a1c12266c6c5099a1c128ecc75f06ba050c1a444c98d8a196426486fea30322c445b91d88f771e8c3dd4961a3022582871c7a321c547ce0ac90e08f6b1e8c3da51f18eb2474a8f7c759228122064a08880a3db3ea475483231fe547ae21d9056a3d33bfc73781991b751ede3d187b6a0c7092483151e78c921d6c8e851e584f61a228f1ce8123c3371c0cc8f0a9e930c8c7a451df8c921b0438051dd89d215c2871c7b512db438c4b648dd928223726d8c8a71b7a066478048a78326067c6d8455389f2154a3ddc7bb114d476e2f590d8a3b325e48a451d790fa09ba8eac03b007e0bdc126829c915722ac38f51c180ce470405951d38d861fa28e8c6c10c612416482896f12261722491c92312ae236a8e7c7470ca2183a40dc94f1036019a8d2d1a500cd473611290e0a397059404248fd83b223f42a851c991f221164ad88448abf157c04251c7924a242a50ec16f143925164b189450e3d47168e28ae707162b6a8e2c38f072a2e228e1c1d5236746cc42445538aa604a447dc8fb1077257441d4553882a154a8e0d1af103146fe43281daa37b041409c50d586b2227c4464825a1aa20928ddcc9907522cf28dcc04d009e0d3a4a3c957128e1c7a8dbc861105b256c41651b583aa23f647e91b3929e21928d7c95d104935960e3834a9ab3052c1a54d3f82e2287607d8084941b46cc394867f0f621c8c8d391af0ca21c0437f860f0f3208f407f8041010a42dc0288631143a27545068d3f071626fa69fcd651a7e186c6ac51b38e5219fc39186590dfe10b43cb51b181fa02128d7c6510e521c8c3cb81730f3146b6412895d108d46ae4738500a35317bc0ee51a78f620e8240ec067103a23fa8d2c81b129e)) (q (ReplayFast.packedGroup 6 0xfb409d93e3919a213a9f0c4f907860f5a175c81911220baa9d1c0892746031a9efc0ff09c14f7623784e0a7b703e426f53d9810601fc2b1531980fe4c62008c137002208029ebc16f03b94f562128404a7a701f40ee53d18cee1a0423f53cf8d564b629e6c8b510854f2e422894aa793020c03d84dea78f03ec181807f03b94f1607a855ea2331a3488c53c38822206a9e0c0ff09be020c18153bf8ece1b3410a8630a77b11842388688869b089401b804502a645b21a2c34d0e5a0d129ddc15b020a4ee62868138a76f126c06a53b5823202541bb8190a767158c26183fea763046439a53af820a04a29d6c60721a14eae2848562a7530d0439a53a788d20f8a9d2c107033204a29d1d39101614e8624c939f8a5e0ffa9cec4010c8a137a9cdc095017521a64388868a73320e44388204a72f211409c53958c8e43c29c9c089019202bc9c8d1af105d4e3e3528689050218429c6c127265604e29c5c31300614e26437884ca6cf4d9c41848558212061409c884910a94e1e28d83fe915b1ea49c287d9926622b44ba87d8a70b1c4c38d9383a2164e068338364a6ff025c9bec0f90175446688c87b2a6f705449b581091062212409c5131808244c2009d16d00ce212c466813900260fb29bccba516020e1c5f9477391d61dca9bbc4f50e694dd635e8b6c99a713a42728cd2a6e71c5c1b25371821204da9b7c0dd01b63d529b6c16b06bd4dae04780c8a6d303a406f8e169fab10642098fd4a6cf212409b5365806a00e401b8e86a6c71d9c31a48e39222238a9b0c1e104094d7e40c935d9222190a9adc5370a8231729acc4e909ca33527f1cfe30b8e3f729abd35717be1d0c67253578e761cf45e150f1883e43c29aac8eb12e54d4e0f081eea6a30e34532534fa69e0e1c1c48a56a69f2b9c1c98a6ca69b0e5c52b534b808200ec23e53498fba41b42e7534782621d7c868534587ca14529a1c6950f714d06128933926014cfe3d8830f20f14cf60b68132a67709441bf53398e4e0e0299bd1010f714cd61879316a6670c5c1c053318a6e0494997c4e50a014cb607a80c0a65720ec42353298d961a22993c0ed01814c9635e910aa647049419452c3861e0d224abc4ab210a255c46b88cea28b14dc27291450e8604949615321844e45b298fd2f10f8e4c6a98ec7390f6d490639f9240a5e30c3c1d892f125e54c6e18783b106f94c6603c8302a62f0eb498ac25707054c4e21c845aa62304942825309a2da4c22987d1c90a9d4c368aa8856a6171d343ed530991fe153a983c9170b994c163a28796a60748541bd53018d520e6c3e752ff8eaa1f6a97ec215069d4bee34987b8a5f31c54335856ea5ef25dc4b487dd0fb6197c97ac70b0f654bce3b183b10fd14bc63418382a5df1aa43e752ed83da0f4c30b52eb8fb619b438b836ca5d30e2c4a652e78d7a1f72972c73f0f6d4b8e1a88348a5c31d8c4a7c6cf129d4b7e1888216a5bb093414f52db849a0b5a96cc24d0d114b5e2738570a5ab10ec35f8490a5a715c42b984e7087632a2968c3770e694b3e26e8572a59b111434452cb8f6644043ed52c9854211cc30b52c791d225c2962c66f0add4b0e28092c191d223ca5bdc6bd16f54afe0bf87dea4db1d0493652bd8d7a2d3a95dc53b0a214ae629d84fca56f1a4c921505b8e82416c89252b5872e1d043db52b3903e257a8b7d16f03a54ac640d8830a55f020c03f856aa28b13948a252ad8d0e0a7a955c4e909ce3332954c0f508f94a9e31b8610a54b01e4270429385261a22933c4e524cd4a8e3528616a54301e42b5529f86120daa94ec6d10d114a6e128837aa533230c47589470a020c6c3ba5297883608b48d2d1a5097d4a563a6873925194a4e07c9291812e4272941c4e725054a3e1e483e2a51b416c2b786630cd61ecc88087d6a5171d0c4a352838e7e412c82d856f12e24a0a944c9151226204482a87b30cbe1f5a943d055250b15bc941c66b0fad4a0631b83e50c5d49fe89d8570a4fb44043da527b83ce07f293cc7b524ef23bc4b45275878a0ffa90fd2330956487c4b4526391a623b292ac7390ea2495429d905707ca2424931862ea4e7163c91a52718d921d8421184310c5d231e46388bb07b149be899856ea4db0e5c3da526b8e7e48ca934c3d7116a019a933c53b0a1d499635087490f99247e4b18771123e2542931c8eb0c6e1dc2838c65520e10f8635183e10c1d49864a28970a4bf095c16d52378d4248da92ec74523f610c43cd525b9022254a92cc1730ad5495e120865ca4ab13a429d905724a7143c47a8908a4a3198c3da524f91222062926c2211035492e0b5812ea493434409752479032224417751c1a382433a922c9712266433a921d0e50f69490634a87b4a47f08b410f8954a09744cc408904aa47b2034417523b827248e6422880ea46f1d2430752358d4e1f32919c6930f6548c6353858d0f9948be87287b6a45b12ac4ab522b8d264874914d0e50f65489e8c58368a44b237448552238d4e1f3a910c5470b91487e40985c8a43b13a4906c4390add47f611490e0a3f71d143cc51dd887615ba8e0c4fd237b230c484519b8e76151c3b851999032224417851878a821dc28bec24906d9450e11f865ca27f1394888c8db11ea143a878c3c5080543a629d8770a19f10e482b492f8f4e24ba863c0332381428e3d791988aef) (q (ReplayFast.packedGroup 6 0x1944a91c6990e0124c60e9893106b147c63f891f0aa433d3c0ec8861108a531aa8fc09301da02ea19bc337065e1cd2a8ec23b214d546e2fb8fd0aa3309041af53c380924f0aa8bc01b00460212a8ac01900420212a89c07900fa15aaa88c045029e203c42293ab02714e1e2168499270d543e00580aeaa1b11cc1f1550b8eba1d6c201550980920f0c93450a9885e17b485455078d9618c29f4c15727d1026604b80990d11541621681670a3e158aa81c2b5018d28761178a1caa03121c06454ff80f6020c05e94fd80520f8aa62c035298953ee01a815b08325312a7cc3c30c360fbaa7bc0ed213953d601d80f5010953ce24b84a10d110b2621685f309c10afe15f82c90d114f86204807d11724f8422880baa9e303e42308099017953be0838323024d09de13380b084db09b43328276a4171094314920aa9db2064a75c8a306a953a601b8155008a107499054e782a204248e18136a9cb08941aa54e3894a0ffa848c07d2121538610d81e103e5537e12082390c2153769958128800b232c8b6800507d9536e26f84d90d3a120204ec09d057e0352a6cc1d521ae04a2a6bc41f094a49d284ac0ff212953561618217004e0352a69c039082a45b29d3c427274d534604780c6914f229c6c481971b250a8614d82a101ee02eaa2bc4e728ad533e025806905b60c0aa66c103026d532e1908159024d53260a794c7820a04daa62d16d107e04a2a61c86303a5527ea4f81d2a98300fc01d82a0a97f0204a4954bd81c252ee04580aca97305b42b553d381024f4aa5bc0fb02d20772a5ac07f026552ce23780baa96316fc40354af81260352a56c8d308b152ae03d807906bd52a6040808306bd28f60738a3ca94f05a409954a5827247242a654a3821a04c2a50c82d018d527e9fa8860a93b009405d549b8c722a12a4cc1510271525e45f884aa92b039c8cc5493804a04baa48c36b0ce615d2a47d1bd0a0152362748570a917244440c5489a35e02b2a43c2f904821c02a42c235068d520e0b58132a903109c07c846b09c146061d4918112994f7607c93dc947b206c51e524fa49e0ba29d4c173010a08f411c829ca74303e426c530f85ee1c02723c231042d38fe090830b065138ee03d81dc9c4b243c8c683669c4310ec2b94d27885e1bec526c0ff09bd28e63a487d4939b1ac43a6910a938f0d7c3b5930f0271014e02280531c1d207640e854c8c5b19dc33e82d68a63103c1e184f907e2153c46588fe8a571a94307405782ce148c211856680a7014c0248e3f00ae391c0b3852308461d1c2b34057a12638140238e25067238cc029852b09f2015c71d452b938e0c8c71086070e8e392c3b78a3880af424c70280530e8e181402b8e4a879b22fc47f405780a6011c71283391c661dbc51c89cd09f20c8c71d860d1c41014e0238e25009238fc693805302ce148c2118567009a0d0c1a083390f3218a490b405380a606dc70f4053808e38940248e3f1a4e014c295853127510156431883b024d014e72393a1008e38940248e3f00a6015402b862d079a18a472583391c661dbc1ac889f147b21940ec43cd808e38940248e3f1a4e0d0c1a08735079a16ac203462d9c8e011c71280491c7e28f451a853b149a18b48788e3b09f2424c702462d8c5218b43cb53a1808e38940248e3f1a4e171c721842109324e842978405079a18b49d4547f81ee4272a3ec30f0ece0d22a3dc31504b60deaa3cc6170476183a742cf0d1b92066474254778d460f7c30b54758d560a82a39c16d216951c607b80ff08f94aa607e92a8a8df151ca10c74d28421732a36c0fb0abd51ae2748574a8d309049f5c16f27d551068f391df28ca08c4a2054678e8a4c02a32c6c10c921bfaa31c9510ee951863af8348a51b1d54274928ca8bf44ec4bb921aa56f4adc90e527d8d2a1c2693e87d68e0f1c2433b8706a8bb1a7426886fe92c717f44b152f38fda4bca828c7330af2160c8288382a8b743942ba54598f6643948ee5457920a4772843d0872441496e3a885410f66496c3b854558e8a1fac918493d927a1b7248fc6b30bfa18e448f545392ce24b436e5451903646faa27c75f288d513621b8488a89702541bf54498b661652a23c7b120dd511682a917ea887063c82c544181fe0bf2a1fd10b0cda0d9249ec8eb127950f632286c10dfd20864998820a877191c3ce543987d6486c4ba943791ba1222a1ad1dd286744ec4b487b8a8630d4429a879aa85f07b430b542d8d621a3c25c86dca8571d9c39a5429a56a2c5a3b9c77312e5509e82a910aa2af05dc8ab54258e561e72a11c74107161ed2a10d06d0fad445688a87d6a83f445436e541d8e7e1ecaa0dc115022e1dfa9d9d3b307c51dfe3c4877f0e69506615a8200a82f036c0e9532988060ffc8629328a82b045c08a8734a82710f436893cea823233441b540f81be02bc41388b7090e0fb2a06c6cd05a5502e9fa880ea81313e4a03c1050255120e33b868108f911ee241867b08f5501623b84670d11500e18a825b070150060938355114621029ffc40b078604a49e683d6a7fb05a409753fb859e4f3a101c61b04054fe63528610a7ef0f8c35190baa7eb211409b53f38066039440745218c4a148420153f18cfa1a1c23f53ef82de03bc89853ed833e04a29f5c79106bd4fa6083819302514f9e2f485e70e094f960328061090e) (ReplayFast.packedGroup 6 0x18247e28557082a104c7e593871f910f56044819f00be46bc41d80af07aa4fb2994c17101fa545a2abc2cd1f8e3a340a78045006a0164994957b0aad4ede407939d908a53322abc14f008a00d402c801b005a429ca66884b22da05c47a7842501d2036c7e48e2709360ffc2ab939ca6530b347e386091f8a3a340158fcb03fa55f430184f9084a053c022803500b2040c012802d1a8e55fc1ee88b91176211440b93b7050202ec994850902714ede6e5829f01ca03641268fc9276e389aabfc02508a202ec6e584531f9a3f248548fd0aafb053c022803500b255ee08180d7281555b603c94f501fa372c2298fc8a7cf03947e453e5820620e49d6c84527710b361668353881655a2166ce8d029e011401a8059059a3f2c21886091f8a0d4c7de93ad27ca3f342e983010ed643829f2c0230036035c04281711e9e038407480db1b963f2471385db093e4e849f0c46f1f994eb61e18431008a016408180230036142409c8847109622ec465916d07da035c242808502e2155c7a780e101d2372c7e483d908a24e821a9c431008a016408181732a2e556406b850924750cf69f183f0859b14c4ab442cb829e011402c8025085e10ac7e48fc527e64f846e54059867a3b6c02c8fbd045a3f3c16584251f8e10c47e5850d08563f141e1842f1f92018402e8103027221149f288611c4e06e47a785c703b10b2e02c8fbd045a3f3c1128fa1043e3ed419e8edb00ca018402e8219020600ac0168d47059a043408893ad1e221c84313942b054a1da420186030c123f1c7e283c3026e211c42588bb10660f64a6884511c4e0b2ca8f829f03f90b3602c8fbd045a3f3c1128fa1043e3ed410c802b1a8e3a343048fc50c0e180c1a98217062655b4166877f0e6a55cc32e876927cd0b3615280591f7a087c7da833d1db6018402e81031a8e1cac08d90df1e220b347139579a6ce5342ab6c0591f7a0c4c1168fcf067a3b6c032802d1a8e3f2c2988fc70a5a5552298c4f907864eeca4b83da86a701647de82251f4208b47e786091f8a3a3410f8fb5067a3b6c03086190c523f1cabc8fcb2ada14341a98530aaf301647de82251f4208b47e786091f8a087c7da86291f8e0f0c32386270c32181c746833d1db601746a395790ace0c040b885c51e9e55f439a811b2af555f619e8edb00ba0464abdcf110326539aabcc33d1db6019403081030a120fc4466884f027155de0b894f4a7cf0c049f38fcca85700ac10b8313285555d61409405017555ce31182170d8e1972ab6c3c300ca0184a0484f9107e22fc1ed5563804a42723c5c7911fa1015602a81d48c1b171c7e4842109320ffa19dc57d0b2901660128023003600ac0168d47062601647d0821b044e3ed47e7833b2ac618a4aaa92130e6a1e2cab88d4700b23e8410d8fb506760c4c012802b0036008c01682271f9e558c314955524261cd43028fc50e92040c19e8edb00c214243068138aac701647d0821b1f6a0cec1138fcf06260cf476d806500c208640818d471f8e558c1ae878b0f2a43447e58e8d0a1a271c9dd84f9108e3f148d7956caac701647d082271f9e558cab8c1732a31558e7e38fcb02060cf476d80610a1a04e442388bb235e01647d0821b1f6a0cec1138fcf062655b47e283c32ac60194ab7c4f907b555b602e802d1a8e10ac1f1860508a2434439a8e8d02363c447e6956b88e6372cab3c1992a69016619e8edb00c2040c01680590ece0cec3b48fb504423f3caac8fcb2aaa3f1c2868139108e22ecab355698c123f12ab3c0650c123f141e183db09f2558ea418e8caaab1094201460daac63f2a02ccd470626555402c873504321d1c19e8edb00c2040c8738fcb026e18347e287492ac73f3442388bb067a0194a418e8d023a13e41ee84510afa166202cc21900561c9408884ef02363a3478880591f96558c295c52b03f9558e0b9842923af159c3c98fd080b3018419e8edb020604dc4228861108e46bc02e8219004a00ac0fe825f0d4a183c7e680591e9e064c0ea94bd0b8e372c7e4846f084e475a02cd56500b2558aab2c1992ac7557c6e555619b963f34aafc0f52abb11cc05d555baaa2372aaacc1730f2a10c42b35557a7ea20e2aaacd47275a3a34189833d1db6040c30386090e6a3f14277811b1e2255540b9816f1f963d3c27c8193298d555619e8edb00ca018410c8103005a0d7c32387950caa3f2c20184f91f8e14344e3433d9a8e55547de8339067a3ed4110821b1f9e54a47d055559a8e087c112822d1f6a3e847e783432a51554e011801b084e46c2aa8c4512a9f03d405d554d83263d3aaa5c78d2829435e09390d703a5552607a909caa8f3ed419c8fbcaa8b114422995438176372aa94c6072829475e0ad802d2a82040c094883b10c620fc414883900ba076c416805d1a8a350c2e285c71f9a3f447e495291f9e089caa184d9274203cc6e58e27011202b405780c9018e1a5c21b86bf048a23548eb5543908a20b40818485093e12647138fc726d64ee4aa15529a1521bdc07c84d72a52372aaa1cedb02263c42aa0c4f92a7f0f8c7e2553d878a107c1f1553b88d61362a9cc4290ac554de0728453015d54d604580aeaa6710341f651c382a2470c09c553184820212a97c153045a54b609b952b86b25376451884ca98f053ca6e94c6aa53121424f8e272a4f022406c80c8aa4b)))) (q (q (ReplayFast.packedGroup 6 0x159a265c7810a490b362299537104e22f41ec42639d1a053c76d81591f7a056c7e581571e9e018c0a6808d1f9e009401194f5084610a42168fc71f8a3f241e180a92aa2231ca7c83391f6902a624381c51c4d02367468023011a02a40ab815b1e9e4fac7e540a9811a4e7405482cd1f423a3401a80590046006c13184cb1f9610c49f58f4f09f602142b380d701da03e42848e271f9218944a58edb0226148c7888fc7011e103495895008c4b211443081d50b8a15aa27dc16702e63b6c7de83230206555c09344cb811a02a47468103005a13dc094883f117e132c22893ff1f8a10541ee44cb9d1a02a49ce808d005a13dca4e80590206035c07c94fb1f91098e04680a9059a3e84746802d04c6132c7e584f789f23f147e6842b2a19132e3b5805902064df2131c2cd01521e2c7468fa11f7a0c8c533408d9d1a02a49ce8dcb011a098c27b8fcb02b6040c094883f00b2132ca6986051f8913de08187890c0a3f1427b8edb029e04a441c8845029e533227bc431273a016408180230036059c04280d709ee531420580571f8d13de0898f110116006c218802302ce0214031815702b23d3c7de93292ada03bcaac8fc91c4e14242918fc70786503a131ce8d1a8e098c0a7815b02b23b6c7e58fbd29b25052131cdcb04c6132e07080d91e9e0c760dc8e2684c7372c04680a902063a349ce82cd1f42016401694c50812098c228831d082a54fa18ece8d059a3e840548dcb011a098c228939d02060164a628409025220e4422802d1f9654fc204802d1a8e102c7e38521282a533476d4263a73a040c02c94c5081204a442088a3107e20a4011801b005a351c057808b01123c4471381130236046476d873504c63f2c2908fc7081a3f24079808502e63ef4135c32329c9098e0818059298a1024094802d29f64f947e48fc709361894200408da73a02a41668fa11d1a00d402c8103004600b46a28d431a8e132c7e5815b09f213ec27b8fc51f9a10ac1f1860508a211a47e480e5083245b440b881b218e20fc8d788df04d6098c09380af06460c740458089011a3ef47888e27023604649f787351e9e1d2c2e3882109821acc25e539d808a4fb476d44cb81520b347d084cb1d19189ea0a85258a4a159a265c4311a8e189c76d81670995189e02c8103029e189c3b5937d8f2a3ef419181271082228c1ab4627829e040c3138127064655c47de4627a73a20e2165c5eb02e215aa054c2cd1f423a346a380a9024604949be94091b9606647888fcd0226046c08c8edb0596189c7e585eb02e21dfc2b546278596011401a8059005a351c27c95411f8a11a47e4860501ca106439a916d102e212c43594e11f6a189c3b493bb2aaa3f1aa04c025004603d405d93eb1f9613e47e293ff88e63f329f5c4312aed4df6091803500b2040c012802d1a8e3d3c0c9819f1e22372c7e68113023604641518edb008a0b2c0f78fcb0efe54347e283531f92104c8b6886710965264284830126a717140ec435381f211bc9bf896e83df13e4aa084731f8902a61668fa11d1a00941a985571db602a47a78193033e3c446e58fcd023604640f78fcb05464d4c20c84151f923f14234937ca6a7053c861c045175b00d402c93b68a97212c09b42a381ae03a49cd846f1f9107be6a3877f029e040c0f794cd02e6211c7de883b064604aa0f7c14f2a2e15ac06b85c52a4102a674683530aae3b6c1668fa11a8e07bc788811b02323f34054951705463f2c3bf9568854703f47e480d7029e011401a8059020610648b6883f02560c8c7de93eb1fa102a674682cd06a6155c76d90c31b963f340a780451f4200d402c810300f205c40b78fcb1f7a0c8c095883f10da07d402c80a9015645b4a6984191f8a3f2423485ef175613842a5865117590a6614c867d0545430e0a78fa100b2040c012802329ea03d484e817102de25bc12f8fcb1f7a0c8c0958839107e211443693531f6a430c31493bb1f8d07be2ab8edb029e016401280230332372c7e694f501ea427405d846f2aca05c40b7825f08a23f247e28fcb1f7a3f541919409107e21b445f81ef002a0f5a2abc02302263c440c981991e9e372c0b194f486a701f42048425085e10c42158fc71f923f2c7e2815b05963b6c08983532a9a3c42165c4311f96056c2128fc70812040c9d682ca86a700d402c802502263c440cc8dcb036602ec71384512af50b36746803500b2009401182cd1db6044c78883530aae3d3c0b1952928364ffc0cc8dcb1f9a53d407a81b3017611bcab284251c4e11447e48fc51f8e55ee06f9508a837058c6a386091f8a13e47e58fcd283610c4ab4c5eb0ad54ffe74682cd1db654a49f685571e9e058c1a9805902060094011801b0c1253147e280d7010a429c2178fc71f924ffc07284512a8554a66a3815b02b23f2c7de952929b31494aac53ed805a01240238fc71f6a052421286290805155eab482cd1db6008c00d93ed0aae3f24217813f827e02122abc2cd1db6044c7888e8d29b23f2c0b384310aad5366074819302ae040c27c85c729b14fb674682cd1db6044c788819302ae0d4c02c8103005a01f403c80d70aae3f2c27c94c50092010c7e38e270a5e538a2abc2cd1db6351c265d41b0a3e159a1a9c2cd1db600b420483531f8e18247e2841508263f2c7e481670a46545c1ff84cb0ac50b3601682cd1f8e) (q (ReplayFast.packedGroup 6 0x2347e781271f9610740318e8d006a016401280070aae066403e8dcb1f9a553c0d9955d08a2389c7e2804307b9001e151813f02c64edc0468fcf024e3f2c20e80631d1a016408180250046006ca6281290092010c0038009107e3f1c7138829117e03bc042841f1f8a54dcaad83d6827f4edc15181131e2202347e781271f9610740318e8d00b2040c7a78193027e3f242e381411f8a13e42a994c50ede011caa3414182263c440c9841d00b2040c0a094c50092010c7e38e270a5e535a0a0c5c702263c440c9803500b2050420f8fc7278646fa0a0cfcd0b8e044c7888193083a00d402c802d2a8207bc2288dcb011602bc413882b278623947e384bd090a4e7a09fce8d0546044c7888f4f03264edc0468fcf024e3f2c20e8063006a0164081802d027e372c045898d084e050440b94c5235e132caa041418046006c016804900863f1c713849b01e60ffc0a08084931b4edc0468fcf024e3f2c20e80631d1a01640818fc509f22634a62413f9d1a0a8c0898f111e9e064c9db808d1f9e049c7e5841d00c601640818023003603e49a98fc509f253140248fc7084204fa9a9c0f926a54ede151939d838a389c9c3c0db26bb06dc7a750b98366389a480c4f91f8a3f3420f953d03de11a49f38dca9083108424d83fe8a4b14bc29842a3811a3f3c0938fcb083a018c7468059020600b476d8045054614947e284f9298a4d74284850d1f8e14c6420842121723f22292c2a31db602347e781271f9610740318e8d020624042988f4f0a4a4d7609493cb1071149620e9387120201149ae8524a70f2404022803500b2040c2138fc901d248ea9aecfcd083a00d402c802d2a8207bc22884691b963f2407085c727e64f0c8b688c5104e237c47f80af09821544007863907e114967e6841d1202011402c8103005a3f1c20f953d03de11a46e585251f912406022803500b2040c01685090a1a3f1c20f83ff1082121424c881b298a3f2446f85372a82114425e4531804a55844808fc7083e0a8c76d8045011a3f3c0938fcb083a018c746803500b2040c016935d1f7a05bca8b80d701de205ca628e27235e14c29aecfc7083e107402c8103005a1dbc47d954126ba3f249bec4691f994d76022852491f704a447d854e92030a8c76d8045011a3f3c0938fcb083a018c74680590206009401689012776211c422883b02523f34aae8dcb27e63f2421384692a814d4e0129328a18715f42c94901883a00d402c8103005a01f406b80f501de4f0ca628dcb1c4e209c298d5410112132e22880ae85473b6c022808d1f9e049c7e5841d00c63a3401a80590206132c7e3850d05463d3c2988fc51202035c91d4531824e3f2c0468fcf083a14c47464901811a3f3c0938fcb083a018c7468059005a430c7e49553084e05bc7de876f1f9a17bc234954109c2153c36a935d12014ca623580baa187009486192b19b96431eaae8fcca18702347e781271f96011420e806300b2040c292d39727e50a8e7e78fcb083a00940cf8a670546372c7e6843300fa5572265cedb004a132c03e8421083e3f247e295450a4a42e6074831d1e9d14960938fcb1d1a13e4022808d1f9e1074031803500b20f7640b88bb07b90c7606f831c89973b6c022808d1f9e049c7e5841d00c63a342658509054614947a742a3806a0164012802d0326067c5338f111b963f347e482a303de171c40e45258996142476d8045011a3f3c0938fcb083a018c746803500b2040c0128023003604e4425884f22da240c06b808502de3ef43b7854f09f23f147e695650a49132e76d84cb005a01140468fcf024e3f2c20e80631d1a00d402c884b22da21061ff849929c63f2406f8e2689973b6c03194cc824f02347e788411f92106c2658f4f01d2049c7e3842300c63a3401a8059005a146c1ff848521723b6c0898f11094a389c02192b126d542e607490c29a8b01640818bad808a502a420c12703b63f1a3c5c3e308a211ac9c98dca83b700b49c3412780c602347e78e8d006a01643c58fc9085a049c76d81672a2e035c9e1886503b65412093c0251d1a132c7a7878b1f92299c2168063011a3f3c02c81030046006c0158d47175a035c07080db010a372c09b8e2702e621344238fbd10f220ec09383231f4242e40fe828129e652bc1528d45059e21026a2c42d277a136c26c85f30e012eb6746808d1f9e104402480631759299e0cf8dcb1f9a22f607c94b290833ed430d820690433f443c2877b28291e2e2658f4f0f16059c4108eda8f173a3401a8049011a3f3c208805900c6132c7a780e9102e22ec012878b2a2e10a47e283c32a8a0f62410c04900b202347e7841100c63a3401a80e9276d1e2e02c808d1f9e018c746803509963d3c07493c310ca01f49a9878a83b717142658f4f00c63a342ab81da8f171e2c76d81490ac51e2e0468fcf08223a342658f4f01d200d402c81032a21132e031808d1f9e3a3401a80590f163f2416684cb1f8d14960d88f10899706c40dc8f111c4e037c0478487278620c406442cd884605c428d85df0ac502a60898f11006a016405481b31c4e037c131d3c310624daa031ce8d029a018c0ab814f02b605647a78edb1f963ef40898f1104c6372c0cc808b0a4a3f142658fc707860b347e4878b885a4ca2265cd470846148c265954b0acd14966a3842909f7132ca0a878d0292) (ReplayFast.packedGroup 6 0x1d1c08d48298e4a1c9c099811c8f171e642ee85628c9b0c4c08e45f980121424003808300fe04448eb8fca8a630ffca8384028237046c9d8411180121424022800701060164081802d0a1a3f1c1ff853109323f2420c81111e22043474680352815155e0448556822300242868fc7005a001c041850907fe538c71384850a62040c9b3936a801304440048f4f0c9a17e47e84781800e020c01684f92a824df47e2464d800e189603f8e3a8aaf036405741119f9204440a78e8d0012529c7a745538d461842088c007022252d474643dd85021a2200ac01503e1075e1e19532822300d4022800700b2044443681d722da106c7e78235047609047da8fa11f7a07840edc32303e5075e06f8e27001206e47a74119800e01ec0128d47213a55d47e641119096040c09c4009808a0164081802d02a20024788811b02320434746803502223f24074806324750506425813882230024788810d1d1a046408d8151008a001c0418103004a00b45339499108e212c8d7883b025204440a08fc507c611442358dcb01c202bc04481c11c4d050601a800700fe01ec041805909f23f2c7e685e7279213642b5846f0cb6372c7e780e1082e45b2088c151004a299c4258035008a001c03f808300b200b46a38485093e389c06d878b22da3f1420a84171f963f3c3bf86248013054402281032932212c42288610012389c08881411f92076c24f80e11b9605441ee81d68a43078410044cba77a02ea1eec5c5000e01ec04193e109b1076e0a08fc9008a05440819499109604440048e27108e46bc003808300b200b48e185c503b63f1401c916d0816105c7e38fcf0936100432693c883b71714003807b0106127c26c845108d654d46e54141808a054408194991096044442391af000e020c02c802d01d23f340938fc52a1a372c0a083e2824f00e4209916c8223001c03d8059004a00b40c981951d1a372c7e6810f0222431c05d8fc508de00e47e480e9024d0026081949910960544022800700f60164012802d01b600240c981951d1a372c7e6810f0222431c05d8fc508de00e47e4812780c645b2004c0db26f612140819499109620cc42391af02a20114003807b0106016401691c30b8a00247e383ff0a363f2c2e394d31f923f147e6846909b100262e2808f00f6020c1518fc909b2114405793e11b95001e02c8103005a001c0858edb008a00247a7815107ba3f242a98e2701b6049c7e5801b01f2372c01981db1f8e1484a4c884b22da102c2658fc48a4314242ed909083b70f747e4812703b63f2a093c55700123d3c2a98e2701b60f747e4800702163b6c0a8810d1e22011402c8103005a14847e38fcd274e3f1401c841529a6203c425882d024d183624283fe8a4300247a785531c4e036c003810b1db60544022805902064ee442594d30a423f122abc0091e9e154c71380db07ba3f24003810b1db6054402280590206108421684271f8e3f2c7e293b929a6212a2a9c3dd1f9203cc2a98dcb27c2547a2a9c00707ba3f2400d8fcb0a423f140858edb00123d3c0a8810d1e22011402c8103005a03840ca855303aa534c4258139277214243068fc68037008c00d816d085a02122a9c5211f8a00e4003810b1db600247a78151008a016443288671036534c2048fcb02da545a290c3dd1f9200b4265d3a71f990f760048f4f000e042c76d8111021e01640818025005a018c09f8dcb07ba00e47e284cb01da431a265c00700123d3c074810b1db605440868f110206389c2658fc726ce0a8a265c3dd00723f14016841f07c60f7401c8fc502060164003810b1db600247a7802d021e0444031813f27fe372a1eec02d000e043c088806300123d3c074810b1db605446a2431d88460212151c08f2a01018e204841b081a3f3c0318fc6827f00cc07481511759018e6a3841308323f141518fca8013001c088810f004600b46a3816900c63f24004951729ea372c09f841b082610642068fcf1f8a3f2c7e382a38c0a148439a413f821a3c440858edb01de389c045803301ae011402c813f1f8e5404418881b02a6520c7de413f821a3c440858edb0066011402c8103005a0b347e58155101e20b44228127a6d604e4242850907fd002603e800702d200240ee408d8f021e3486840098012546c7e540098812018c7e4800702163b6c0228059020600b40aa80091f8e107c7e28039011a1424298940a811b00e40858edb02aa011402c81030272212c18e916c8013001c0318fc9011a3f140858edb0a1a0554204807d008a0164012800927e64ac2046c10b1db605542048103275a00e40858edb02aa011402c831d101d018e003816901fa46a47e64009800e042c76d8103272d001e02c8103004a008c00d8e8d006a02347e78063024e3f2c20e82a302263c449db813f02c6001c7e480fd2aa602147e2842109f23f1c0249509298a11440cc9542800f0a8c09f8163024e3f2c746800709f23f14004804900863f1c713841f01de545a004c0251d1a0a8c0898f11027e049c7e5800709f23f147e69565276e02347e7841d00c600d402c802d102e46bc004807d01ea55046e5814188a254d2004ce8d004a0a8c0898f11027e049c7e5800709f23f147e68063011a3f3c20e8059276e00d4407882d02c6008c00d80852aba107c6e58fc70116540485c4007827e4edc15181131e22))) (q (ReplayFast.packedGroup 6 0xec483453ad833e3a529cfc7ed212d4b7617b92dca73b46344b587b68ca7194c1f0539982fe15ca9cbc3b123e14bce36192f2a70f54f4317537d8fee519a9bdc645287a11a430753678ec61fa29aed19506d54d4e26e910aa65310c42b55177a09e08548bb490d847a2432958c237050e0c122a7c23703f90f360aa83c30a1a0f6c1e6854e8aa7154c1f152a1883203ac407527381f203028ebc421093210120a0c76f06b1004e3b28632800b01242868013000a000c0a051bf808a055440d51b1844246a60f081f0a18f1d1c308409f81e2035404e809ea173121c06f8827104622dc41683ed001e032a84ac62908013ba61168ee582c2206a771c69f0e052eb607b85308013002477184151dd2104c7739095175a002477184151dd2102c772851b060142a607e81dc977b03e4237939a975b002477184171dda10545d68ee8803705b400d812e80130024772840d1dce103c774909517790a6e33b8683053542562f98eee9f970f1c1f1488f911e219a5dec0091dca1044776840d1dce103c7748409177a3bac77790a90f1e4a827e3c0fd0abd2ef60048ee5081a2ef47734fc388d654f27dac0f301a913ee07c84fa9c7708fc84a4d47814602843444d4588a254f2699c0fd09c10026004953d177b11a47754a6781f24ca2004d53d08120f14004950d1dd5002677384191dd2106c776800914ce4e5418085e91ddd2eb63c78eee801310247738d3327a24fc40048a678832146c7744a39878a4e9a4bcc49f123f03cc26c49018d8a10f434e868891ff1a4c21c845482c7058c8d848fb886e1152436d1170dc520f63a292729057108420042d9a6d604249b342d185b21a0c16848218c8e4efa3c5c6a114711e064bc87dc822b045423c46278d4611fa306c727069118161c483668bf303d4298c095213914963ab853b123d13de346942286a71ce438441ef816a046612980a4822b1aac84e847a82271b043174111a0aa486a085c105298d02a60a793ae80c714b493a4059a2da23fc2a84009a4ea0f149fb40079a8e001c041807f00123b6c054850900b23f2c410856680b302a4284811100123b6c0858e8d006a044c7888007010601640168063022a1e04aa085371f9211447e681ef1b960394ab388271056206c4728049097a18347e34063881e018c7e341158222002476d810b1d1a016408181151f8e012408c939d298904660048edb02163a340898f1103264d7208ac0a9005a045400380830a12100c1068007010600b4054850908061d9c2984115805a002476d8007010602a428484030c3204440858e8d00b2040c11a823b04823ed47d08fbd03c20c8c9cc812a815304440048edb02163a3401a800700b2040c01680a91f8e018c08a8fcf046a08ec1208fb51f423ef40238323023204ac292883e8233001c08a8fcf046a3ed402380a91f8e0d4c7e580630222002476d810b1d1a00d40898f1101060164016890109ee550440b8dcb08a246bcab3411581523f1c031811100123b6c0858e8d006a044c788800701060164081802d022a3f2c08c8fc50bf2181411c822f1f7a3ed43b7804711f62404aa0881708a23f348d7956a8c0b04647e285f9022a3f2c0548fc700c604440048edb02163a3401a81131e22001c0418059005a3e8430289012a8211447e684731b96559c413883d103653bc0238fbd04663ed2302c1191f8a17e408a8fcb01523f1c031811100123b6c0858e8d006a001c02c8103005a04a447d883f0ede3ef41198fb5008e1496292916c8bf3002476d810b1d1a044c788800700f600940cc92b08233002476d8149022a3f2c0048edb02163a3427c83d30c6e02a47e38007010600b408c85f90a621c84667876f1f7a08e430a45f9822a3f2c0048edb02163a340038233045e3ef47d0876f06462f1a08cc02d000e020c0548fc707fe100c36581151f9618dc031811100123b6c0858e8d02061daca8588fb0c6204641198fa1177a0c8c7de411581523f1c0048edb000e01fc041802d1a8e148c2b3950b0e8e5052031c0091db6045408b800700fe020c01680631f9217e47e7841d082e3f2c7e28523276517e601680091db6045c08a80631f9204440858e8d000e040c11a823b04823ed47d08fbd06460d4c7e58781025620fc43694e089f711ac05e435380123b6c08a81171a8e1dfc02b40a980123b6c08a8117000e01fc0418d470152103c20584111f963f147e7877f0c0a189a054c11100123b6c0858e8d02263c44003802509f63ed411782351f9e17e40c981991e9e3f346e5835301523f222fcc0091db6042c746803500b20124088800709f63ed41178fa104663ef40898f1129de20fc9ce916c8233002476d810b1d1a044c78881990232372a27dc4fb1c4e00240e28eda89f7002476d938700123b6c0898f11011e0124088810b1d1a00d402c881b1062540c0e38fc28223002476d810b1d1a001c03f80831a8e056c0ac8fcb09f63ef2004c00700fe020c6a380090a1204440a7815302aa3a347de8fcb011a159a088c009000e020c284807f02223f2c2b385f90ef63f422fcc5f91f7a00242848007010601fc0888fcb0ace1dac02c81031a8e1e2c11d87891f4243447468323131b0d5c9fa889a9053522c31f478b8bf200242848007010601fc0888fcb0ace26343c5800700fe04d4414498d800e020c03f85671a8e) (q (ReplayFast.packedGroup 6 0x581c1ce49458f5241944a2560992e6486aae4c4c52b925552a23c749288d509e35e942712bd581e3d786c7215d58167498e8d0f8e3a42b01c4dd23b950fe9c2871f128e46344b9943ea70b19c49c25601809e1ec434e86c7266a095c107818722b94e769ce894cabff1b1c8af55fda02a400427c8ea8abf71d3494155f98112036405854398d8e50e2afbc4290ad557d611882fcabe716d4a0d55f18f5a1b3c85755ef9f2e3b0c0cf8dfeabdb48a48f555eb82fe15daaf4c94d16f14d9e1de9366a3a71d8c1de91d2ab7f4194adf55c3ab860e0aa6dc3790d112516adf8944a69701dc020803b00e2536c9a555558d3a1314aaa55e7898a10f423e55e5873641a2af1cd472ae536a60d28da8abc3544c2af4885aaa2221448750878962421c8f555df8d9218ba96cc6a925b140de80587c7206d57763a495db8d42185aaecc4ab120a433aaebc041007e185a92cd4a924b15586272956080ab064c02a52bb89ca4aeaaeac1e30539574e220847e829317f435c843b126504760a484ef023957463b38346ab9f19149df55cd8a7643a4ad884fcab971da490a55c9a776129aae3c16522f1571604c80beab8709441d25553aaa60daaae0c73f0f461394ab255bf8ce21c6c1b2437f874a0dfaadec6a308f956ee3a394b4a84b1c94a1255b98836206aadbc7250b0d56d60cc8dc2ab67063c89155b18c6e0f4c30755af84ae0ecc1bf55ad8eb618baad5c7270e5a1e72ad4c6a3218d569e21b8932ab4b1afc49955a382fe54caad0c04f00a218d2acfc687053921de1008877109556760bb9334ab37078c10b5599a36e0752acbc6a30c1d0156083815700a9565601a80390a09564e3518612a75f09449d7559183560cac44a8858aacb17f4ab2558fa1a204c2a43c311290d225e477889691f712b447d558d87724bf2ac5c92512c5005e00b884aab1323bc49a5587a32a0da2ac2c6b911a9560e01783df296943a639d90e8a9ef1ceca7b52b989ca4ae2a63c73b298d560636884470d1155fe0038193033e3c446e5957d812a0642abdc215068d55d60bf952086971d9c10a834aa92345548469490a1d31d44874557382360642ab6ce8d2a0e364a986d521261a06aa459c8b3109955ae7f794831d4955a69ae95209e37064c78d55658eae251aa63c5fd0e9e531a1b6c4e70d6a09243d4868f2a42551c389871b06d9558629d850086db1ea4484890f128e4634338836caab710a41f155478872551a14cc03f00760a62aabc3c92aad4aee3a892baaaaf10ac1f15555887a11faaa9c71b126542b634e90aca3a31d948e8555181561a5c139554f80fe01e417e554d886e116aaa5c0f70179551e87c9520aa8b3a946f1819f1ed9550e34b8932aa8308f417e553f834a3db2a9bc3c7089d54ce2739529887615d28b1c6b322c511d623284750d114c561da9314aa43139ca8b551b824a3a926cfc1a10346367aa8bc4390ae9544604c80baaa1b20b4950550987364562a83c0f70181541633b868108f1540635a86dea0c30eb483054fba96a53341f154f9805a04c225ec06711ca12f2a7bc7510a761dd2a77c63703da1842a72cf571d22064c78a4829883620a2a71c05107f600c2a70c233042d537e07c8530a81b0854a0652fd8ece4bf2a6cc0a3012a11faa6ac4e70ae9534e14f951f25b551e607f8304879f0f3c27a41f7a246062c0c3830f07361a843a487b12372511c0a2802f09ea453410981f6a7df1ccc1bb8586a1db51e432e860e828b1a843a494b50082533439a811b22560f2434484f5028a0d1c50e93ef21d905163a486a1299a537c0fe835f21da05149f7834ea99b52d4041842b2999533e8dc8030a27b44f410b54cd83fa1842a42c47b08fe010489741f7861e46e4a23948509da00fc50e8031068e0d3c0fb816506bd531e3d384e71289417689e861120ba185aa42c6110c2e10ac82e9257290952f639d8524a96b185ca3c81fca9670bdc883504d8e9a1d546674675887219d4499918d12164132937d12109d249bc4b854afa27615caa50c095017d522e34f8704a90f095410781eaa897084c0f5543d8fe61d643f451898d9a4efc10a8637231141a61289068a873093434f8688a837413c9df9417884a0ffa04bc0bf012e512a8c1c6a904a2460a8c5d42323164ba2981c7b1260524be21c892ea5931a8c9644005881e00121eac15707a9018e20f8062a82b102ca84498d82a62632a07c06d299d50060ac9400a42b1ec490a521780a2485a46cc68f11b1426621c9098a6f71a8c9bd540b80f242d21e6c40f079905060b081409dd3107477451c38212470a1a9c74d06a504fe084813ea8130574a0b53ff8d7650e29c2c6672709470627391c082c701340b153f782b253ba151c0df054509de0718276a7eb105ca7c53ef846a55ca9dcc15527714fb607894d4a7cf1a7ca43539381b24e4a101c22104054d461c39350a69b0e549a652b181ee4ac284ac425212907be22181eea7cb176ca8253e1832a52f24b1c6b912c54f2e34c943ca6830e6c9a0536f81be4dba9b4c0eb26d148fe3a9923e92ab1d4c4aa494b829e252a49bc6c3126d24a61e48928924f08f449342ef81ba0bbc444d4a1111120f63fc883ca777024ca7b53b782d242d204ec0f10139014e0218052a76703b4a575275883e49d2506c6791419437620f90dca7631b4406982daa75f) (ReplayFast.packedGroup 6 0x15042e442d3849a1b1c17b82d2acc719ac2ba56618c72258ab2fc17f2a2d59764229498acb712c42e44bb78d762edab2cc6bb2215595635e9654851309e41448688acaf06746e356558d762d4ab29c4d10e0d59461f28488ac73484c8979639006158ce351912f2c6600c2b27d2c72ac158ce1ef847894ef1cec53b562b872609141709550ac1b0e4454155cd8da24b62138c24505c209c2194c12507120ca25dac6c11769558639d9560ab0319dcac055b18d1a1ecaac0d3d10902109c26f556d8d621aec65d5543809a012c0e55281886e1b749408488a70f1a6c3a49386a58b25944af894722aa4b12a23d10124352ed634c8bb4a84710bc26c52f3a94604c418b837ca50b1ea412384372a85281e1708e928a071d348b34145a88e2fac1d785031506139c39d814518ca14ec3a88b9d024a1404473915520aa47ac62385c1250a3212490c6bd0a23250c0fbc4dd22410516979874d150614445028a07288e2fac3b48b9d024a5794187850309ce15b43d5873b0ed61d2435095cb26060e0c0a2920503ee07fc50e82132846184430b8c7d0c6e0f4c30f89210a094bce2888a05140e511c5f585030ada1dac64292f30ed20c3c3a495cb03ee4c0aaa9c6b12241525e3d387d712e658344b854478a06139c3d38a83173a05fc09283892c5615c29cfd49707b13afe1c682470d22554a6b8d067139929de27295cc8e3f1d9cac745038a223afc3548c71273e1b543d5876b150629dc3a487a9173a04941c483090a063214403874d24624e0c61a8b35049a560462384d7095a35c4b1945038a2231c45ce830915060e2409287a90e921aa43d5873b0ed61d8cac785b118ca0c04272853b0ea234b438f881f1132239c19592ed0a053afeab68a7798e24e7c36a85110ed62a0c5f587490d42590c63283010a761d445ce812514ee321440395b11d7e25cca51963f266a2cd253bcbeb140e28143b18a7720a2511a490c8e9124155b61b08c71273e1b5428887ab0ed62a0c57c87490d420e345ce839d024a1e2c84b858d100e30d43b180ab2b1e364cab680bf01320b843678b34ac9b484c299560f8d4e583ab25c7692b1d591636087672c491dde1a88776ac771d44b1d539fa73e14443d58c7f150631c434d87492c8a2facb218b9d18ca04949798c850ea256c44b9921b2c7e311c59a84472bfd56c629d84e50e76230c47595b10a055926184874d27055916b228c7eac8f064c75f5645ac8a32143a687a915060e145ce812506124e0c59a95cf18fa17f4b19538387521af41249382ab6356c487456458a2258d63f691d2a73f14449cf96350e9a144439d8beb150631c48308749166a58fc4b988c3173a0494b21956118c9590e275933eac7f1af43eb56358a224e7c63f8c712846144434d9634ac6758ccb1dc73b09ca14ec40f91aaac6b1d34b1a89730fad58d6288874915061cec44a88eb173a04941c48309065607b4308863721d258ce2d98c64a73f31fc9cf8c84ac4f251cad2c9090add46f628091bd0add509e34382d6a8471af435b8b352b9e31f2920c4a90e0d2ed6322870091ab1afc21b88d4959322e41ec4a7787622faa530c43b2b4914462888c829157139c092873b061205fc1c4962b0aea19cc33788ab06d523ce8d9813a8a23144447983a714c20eb46428b350e9a1af4885897110222e7495a8a8294d31a0c14f4a6191e6144439d8c850e9a0e9c5f58a83077258a4a138b3494b712a424648f391e61cecb13963514b63194272853b150656cc128963312ca257c46190550a02486c5da4a5bac4e23cc39d963f09ca14ecb1d8a5b14ee2e3495a81252c79296e39d83a9159248cc9209629152a296c5348a6128461a34b038aca959314ec272873b12ca257c46188eb20aa43a490d86370a022b245dac1250b6e2ed2564ca6914c20c249df95c11591590634c860eac7f58d4632563d92ca230c280563bac6a14443b583011006319429d9020ac73538cb1bc3df07a158d62d988f2ac671ecc3db869515c20e5c52d56318d761f5ab13c511190956162fe95848c431adc31055fb86fa528c75252e38cda0daa825c3a9264923ce2888c712bf63212288c51119051496830947b042d14463b19627076214442da85b118ca149462384e50a761b0c54188f318fa58944b2904a91e71d441f5850f11e62044825d2b517391446b18962707620c3c3b1873b18e23194273904b0a761d4447989530a221dd409a92e2ac6316ec5418c71188e47ac89d8b9d2c5f25a495a5227a44e1edab13c5b92c4d58b6124836a8a4b1dac2928809232558ae184873b1212243c89d88c3112a4634280832906d61db43388934ac530e443db56278e762fac6418c71150605fc1c8922f25ad58963a8853b09ca23d4475850f250243a2920c38f24814e761c5939cac47439496b45258e7631fc6328c7d0a4a311a9f6c23127d95336a6695d701094e2e188938aac431f1c7f5561fa02a406c3b78ff288971a1c225844d298200c2b0ed4a11bfd586e0c98ea2ac33166c8095617817e528412e9122a70f1b049c351718fa245c43ea5615a25a433a9c3c645270e183a816cec3208a13e4816561381ea4f5ab08c18f262d583e2c687d4ac1b251c89992c4a99f1b142628702a87f1e94a1f534b8d4e0ebc18784412b66063c2c6825d04b6161c2db872b09e213cc9a594ceac17))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2d3880523420e92bafd4cd2ea616cc0d880730076169c2ca974d1bfd5d761d29060a99b1da418783af2372481487982332bca01cc1af874500e601c400e86a129995d6620b923893db0ebc90290f3046601cc4f6835eabf71a9432390c693db27b4afd87250d4a575aafdc747267d27b61d7920521e61da44f687452eb24cfa4f6c9ed13060ebc4dd812513320e4c18783a52eb657eabacc03d008227b44c189bb024a26641c989a500e2550400e8233042e5d6450882e11d223a343e595baaeb716cc2d38594aeb3192436085270c5d5d4e03883af21e60c3c0a593172ea6169c9eb575380e200642de9752aeaf24944aa54638e9a1cecb7c928728c55d56b7c8774aea703540e55079a71641e2ba8d22d1246258aba7c4e92529196e32c865b01095d367cb819f032a3b0c85a8f3cad075a0c8998811241a1c3c919574b80de01ac2b151738d8a0144025843d22e55d263238becae8f10dc9ff57458d765afaba1c6c90ec2568291ac74524695d0621d926e892b1b1433d84950dfd0f2e366821507964b62b9fc6492b595cf61cb941694b71a7c17b91a10e0a030c52d551d807e5472b9dc745289d5ce691e80c8ae6f1da41888734ac4358847fa573593da27c404257338176030434f8098863b014418e57318d521f52b97cffd1bd20694755572d900e48c2302c3090c095caea5593d6ae53471c87e5727861e4cd40df92fca1c71af487153398d520e6c12893390fa95c9640892b4a44b10ecb529225092137760cf8ddcae471d0491557218cda442aa8bc95f22aa545aa94c4e92a5150fe16e82d0a1fb1d5c87e538189ca1d54a1f528b89ce4a2a94fc17f253d1eee170916288bb1eec1b5445788ba198c22b50e3a1c65c843889380ae43442c38590e2ae3f464c10b54178d1a1ed2318c38f0d2a091c457896902fe1ed4388836a879718d431883cb282d5c7618a825b07055c6e04c80b8acc741548aa84e92cc6448287ec6b921f94a9e3e292a70dbd5c663a98708ae2f1d5438457158e86049419553338262528c99957138d2649b2b88d055221922c638e8715075222c48be4d17adf2345c29b8d02ae1f143c8b583ef27c604dab86c5b918a9461e3a89186a5bb1a7c96e570b80863912b84c5a318f55c1e37f870101fe1362b82d1eb18a1499e3a89266abeb03c416195f4ae070f94aef570193a626944b68982adff59ac4ba56fd831e41dab7dc1d1034d53aea75884ca50f45549435631a3d61374b1856f98a8e051258fc6bb0d7a2c7ab7bc6ab08f12d6e35886bd16b55bd69df8b68a24b05fc89256f38eaa2af2997c537265d5bc61d487dcaddf094414f53738fba1f6c3369372addb092453048e991d22452b75c3d32dd3139429b84fc8fb31e9435d84370fb1216e469885aadcf1d5494156e58d621f72b71c4b1283a258483e5623ac465072b70c5371fc95b7e1de9192a1af055c86b56dd8d1a5072a90d52121ca49aaabdc7270e4255eab6dd44512bd25b635e824907520e444b69628adb31a74aff56d78b1241da9a9d35312855b5621d96ca8ee71d343b98502ada71acc35a8b548d871d1c36156d18ca21c1a361c6c30eb24642b67c4b921115b362118402a83f1ac4a0f9166a4531a4c38a870b24524832887d10f25ee1f6c89d87152419464634c86512a4a481c83886ff23221e62a98c42f2a615b2e35d926ead931ac493750998d2e02ac84c56c7895641f2b62c75f0f3941fe3a1907ead8712c434685c912c21ecab60c7f123a55afe3a687d6a91f47ac09284e7291d5af6013802b03215aee38187070d36200a9aad0e926aa4482008c84910ea0042b5cc089018d5ade1458bac8aff1cd408d857f03215ad63a287ccad673f9474984f91fad5ac67bf8f9309f23a02b57c0f706095ab631b8612ad5714ec4a98959226623a440992d72ac2064c2e656a98dda026290fc541243d5a9e34e9317232e57fa8b4c4c50d8a45a294ec25725395a9627491dcad4705fc71044d18d3a1342b50c43912655a7e1c58ba6abff1ec4aff56298e7e58a29a5c5a326955a7620b83d8abe716c4af9553f833e54faac1c6a32b0542b63d790aca173103485c4141845a0502a04c197281159663aa96588c431d4c31055e78d3a579a96cc7ab25b1512e188944aa3070e6c8c1569b8bee51b24e3c155138d4a6639e9298ad3310e422c56978d3a1c02b4ad07b018d5a4e1c48ba6a58b10b426c466189ce4b143da86610cc6251c4849056abbf1d84aef44d189a21c12b48c909121e251c8c6867106d55a3e0bf92d6ad1b44cc49f4513809201142894a77918623ac53b568b89ce139467656898d42575a468c8d10b915a1e3228612ad0b01e426c493d8d5e18e449e5683922a1722b40c6b309621b72b3fd18d06d559f61e98637246d24f649e919aacf72e8458b82e115b54e36082938cacf309241b251638d1e458ab3bc2f71dc54c3e34f86c7261d59d636284a6ace712c4371567189721a3c371566f8d621b72857c7af0d9a42ba660ccc10c8a330aa26c4ab289959b644781d2a59b1b1496654a582aa529225ac4b5091118160bf8604ab4f1a4cad3566b8f521af41248932a5db4bb413a56038f52091c3488932ab9b1eacae65245a48a442aa69d6032cb12b8e12694d294bb59ac571838914b959ae1c3838d14d559a6545817f18f1599e36892daaccb) (ReplayFast.packedGroup 6 0x7ebcd801f2f3a1fd43f691d50b4a01cc03b856b14325be41cf91c52c3116963b1807500e60eec367803f00821a7430995d70b4a0d7c39381c50691169634e803b00821bdc37c942708f9007e508979d003e16ec0a285a50b5227d4a0d89e9297a282a2ddd79d00e200ec00f804100ea01dc2e285bb12122594b6e87790cba5a2482795f32156292427390cf0ade28b421a95bc8ef35e742dd89652dba00fc02093bf0ef21a2c3094779ad1201d403b8a530e9e24f4bca84b9145916eebce88eb0b761d3c31c919a8b77151c39d85bb0ef218dc9df968914a51de61dd91870ef20d44505904f042a0d14b44852f148516ee1dd85470e761a34a0e96c312d2204c2e484b91456461c3bc83510b76413c10a957b068a575c29786a3144d16ee51785bb147d28ae03a80770c6e4efcbca8a2aaf3b01cc038807500ee5cd2bcdd79b1441496e39c925aaf3701d40398763061e0ed499a81bf06be0d22056c08901b202b4b5c57998fee5ad2bcac03f00821a8cbca5797a77e08543ca8344af2b575c30987470cb95e4e3fc96b4ad131d24b445791809e0134399872b069d5e3e027804b0d0e1a0416d53ab8786019c46693ab07d9005600a969caf1b03ccbc6488f911e076298bc187062e4c5abc6c4210936136aa4fc151293d46ce8d981d2a34f1eac8d3578b84fa4a42bc2c3231d4d0cf619e894a80bf016c02f978502715e261e183ecaf0f016c09b487790ee04dabc2c84b11960fb2bc1c6f709bd5e06208916caeff205c8d79535832a54d2bbec82501655dee1209130911f223c1745779ab325342bbbc145177d5dd63e38808aee70424a52538d829e4e32bb8c08905dd5dbe43c88349dcb103c772450589ca1412bb6c06b03b95dae83d894aaed317d47e353918bae1f1c2cb40ada72202b2bb3c21f06ad4f7e37e93dea6db08f49b65765838a14cabb1c46f24e5524ea49909caec305a4854575f80fe42d2ba9c46f0b2515362a696f90aa15bee04580e301595a7e432889f04d70564135566d811202b2b26c0c909560752ae5c15305b1570e14582feaa430a449dd54cd81ce59b41745401832645ba88bc6df222e505a8edc17123b54cfe43081d2a1e743cc64950d982de4362981cc992d3e2fd296bc235042d481611480e705e146e61919400a2b705740e890e0a1e72cfc1708b02a1cb544c52dc42d09bd267e3638a5a8a4b19f43418700865b03840ab819f03a508ce1969205075e43cc119899f0a4a0d7a4c7c525240a0cb41d790f304660d7a292c98b0ed20c3c1d791b921e648140a58173131e062c0c38524933f0cb490283af21e608cc0ff8769061e16cc0a5899f02ee0d7c0b985bf0b7a169c8ad90e50f4a4b5c2fe875322fe18844b9897109c644cc2b88c7717365be494c52d7991231cc62491a38e9a58c2872c5bf26ae439463d8a8d174e3144b7c948ea2b7318462e8c5918aa31043a686b70fae188421d897109c6241a896c439087630b2872c5bf192d38fe39f8c5c8c4314cc1f28620948f10b48d14a078d1a0d4a4c8c68d227118868bf91270c41263e1d790f302d605cc4c5920504661da418791b902960e0c4cf811d04ba149242ec145190114963b4821329c65932196c5a7061e0ebc2d98a072bca094489181770f6247640998525070a263c2df8595225a0cb46418a8318e22e743a0812519061edca908ec312be30d44029155120254cc623432d875e16cc4c78a072bca09448918177225a14941c2832d15022a2c273857121ca4b92196c30f075e16cc0a590f3131e281caf28251224605dc896859523b204cc292838506a214244c88c7917361d0409292b51d8639544b289690f261e4444a885d1d7a3b0471f832d2df6291c09e4991861e0ebc2d9814b21e6262c4c78a072bca09448918177225a061c0c587b10ed214941c291b9240a139c2b8913b12d225dc3b492e522fe322c10994e313225932896ca7d18be31545cb915b2569281e90283af260643cc50e95c3240a4c0c50e94cd26060ebc1878769237248140ff898b131e28748ec81330e8a4cfcae5912309da062c2778031041e084c89682ff25ae2a1457d8c59166e281c5cf52d7a5ae45fab82cb3305c22bda96bc975124a255431b9108a25b0ebc18785b30ed246e4902898b131e4c0c3a295cb267e448c0bb84ed031613bc0188213190e1adc3a9912d18ea4b5c62d5303874a1492525cf97208a171c81f452593161da418783af237243cc0a5905921ee4c0c29287250f1a14ca4c7c3af21e648144c795e5143a292cae1c7912211292e2df8c61240a0ebc4c795e5143a292ca66c6512211292e1d785bf131e57944c58769061e4764099920523721d1499f84ed2b96448c0c584ef0062083c64982ff16062e9c5468b3f140f0494503498f931e16fc64c498f8b7e263a523d4e91095267e98b971d042d2656ae1837c932700bc10984008a4b061c0c5898b240a0ebc879823306f2096ca71852493231e34866498f875e16cc5d38c7b18c21d044c787b712be45542de9704931f0e141ca90691605262e2d3830f075e16cc4f685bf1316292c0a592fd148e1d4c35b94cd149241841c2898f0ac2267a4c7c5b31316263ca6689ed0b7e4754402975e931753340a583af061e27b497e85bf2ea626444c989950ea616fc4ca928313155d4ebaf94cd075e27b483097530382)) (q (ReplayFast.packedGroup 6 0xb8425f54638b8a518a330c7a30cc155fe0d0957e84ef088c13b464b82ba192aa4fc109293d005611380149dcb012477243cb8ece0f2a9aac6b126a94d4e3aa9352ab4f1e9cb7655a58e7e57b2a65c6c52995445e024911693bb12b44ee529d8f624a72ac9c7412e7922c635e88b0a5731cec95c43298e860ca28f3c10723cd560620597888a43086c290557b81b65342aa3c6b12da554d606c96b8823b0c4c08e553182d605b43cf4ebf8f523afaa6ac6812b01532e21e95c8a9831e9caa344b58d6612d2a1ac7a32b4d0ca61848328a6471d0c991539d8e824e72455c7a71155112e33d844a94c31e9c530400582aa00128bbc76722ed505601c9414a81f013ca0748fb8d1e23eaa0ec019086208fc69f4a3d845228f290bc629242d50061438baca7bf114c4fe4d519aa20e641cb8adaa44f0e4491353a39902051462b538387361e2a945c6730ce21e9c273928b2b494cc63a19330a69b1d143ea53218e421c942994f7d88a63df2974c4871c394b7e0af815d0ee94a06b6e91012aa5497e17b93baa48745a48fa823f0d3a1b1421e955501ee451caff82fca3cf066ca6551cb806a039ca0051b5a36a15328cbc019271645328aec01921be45728c5c48108fe109c07984dea2bf0064a98511986060c14152825f274509de1338277001a07c288bc4110729388e019977e9ad7036cbbc4d51a69a29921f6c8331196032400783ec9a830f0c20583da9a77181c39a4d2b882600e4074815d102d22ce01980d9101d02360b684290ad6023492543ab826e22cc1d54d25a4e602ec147809894431da40a58532924701f403d865c8c3b1874491848894330d1496f8348942b034c36883b324bd1e1e39c8e3e8efb1df43c3811a942310b49ef49fd81c254d24f4c0350066362a4f2c6b3125a2374256928093bb10dc35984889377087c1ac94dd027526de25c921d22aa244cb3249a98d220914170826e934b05fc1b5499980321cc48cb915e91ab3aa40cf8de68d1700a401681908c9706548694507882a0f5a27fc6ab04a602d414e448b8342532a1cac03726410a9e4c0916e8533055409c40cd8a0e1c3c27f40778ffa594a03ac019010a243411f879880e7006407f8e3b121a1e62038c6990ca2431a020c019009a472a01fc0df090e033201ec73f2486535201dc69d0d82133c32586fe803f16b44044019803227944d480411422269400c89bb2d121ad450c89e50e821a3400f8999072a0b8488b401f803e01c403a804106065a2401d8072803327f44f489a5053200644db401d8d1e0abc159916311aa24e200cc68f13761e8c3a087b3095a1a3c35f843700e201dc02089fd08a2136c4ee8019003e03544dd801d00ea259c4af88dd125a1b8c36e8637007a122c69283e511aa577c15382171c4500f6256868f007a00fc15782ab055a23546a08d6b1a5634ec19983231aa10d1e343847c85330104508407387420a62020c68b144201d403992e906be007c00e803f00821a6450a8617042e1c841a350e38906164a846c19f032636b274dc7cd0d520e721a3c727077a0d1a4fec5c113b927d6187834e93db04942a38ebc9307260c7f883251d3527763458a208ceb1e9c33a49d987520924af549d383323c5a4e0c3250646375a4cdc3092705262e34d874513151a2e34589b68b0316040c844938d8219248ef875b23ce5cfca32827b0f2e43242f3849308be5c1a4c5c7f70f9d260e18f97848d1726944c1868b13361ac44c582e1223226a631b803f0082564a4c5c99b0daa260c4d4803b13311cde1c589c48d171cdc345403b803e01c401d803f00ea1aac12883030539260e4f289831376266c4d2979d24d6259c440962b13825e744c5899904a227d4ad996e713f9269600f89a49383007c4d2899b0d1a27041d4941c938327044ee926b12be42344e949c58752438a4e0c99b0d1a27641d4918b138126a64f6899b0d1a007c4d489dd0752462c4e2542784a2448aa0ed18b13754756360973ea1c70924871499b93365e7250ac69923a9266e508899b13d9274e4e9923b137527b600f970093374ba450a89bb13da49ac835899913360944a60838525c927b600f803f0082259447589ed13ea43a434c96aca5d301048e7523b87524ba28eac03f00825a1a4cdc69d0d3e266a877d1012b61282e0a583448dbf25d4496966e8d1700fc02086a30c2d185635886de8c271a6cbcc435384ae0eb4a06401faf3a0d4c00f803f008226ec3a1861313325a248e787470c2a185c3238a1914221a2c50583950d625c62309c353007e01043094e9785ba441a1c7c75b0c921e5a1a9c01f06a6257c82a917f06a6257c82a8e972b9e282a1a9c9b706a61a5450a87390f6a0e14830838e9d2f007c50a850314210d4e4cc91d51422093400f89b7142a1ac434686a529820e141a94e258d62294e3468708936f5a2450c438fa0d61ed41c789b6949310e49374a43808a48ea51fd05f145f41b4ba24a2d8e2a459a515c6990c2d289e2749434940b1a343dc43bb9e860c947ad401f803e0eec51043bf9c4a15c21ddc07300e201d403b973507761d642df83bf129e17048f887eb140a27d44f48a11143224f634696e287771b3c1dd943c8fdb39f4ada8f068ef31fac97046138e8e4a8a2ddc6ab053916a66c98e73032a397a2d2c15d1d2d007e51092e1003e28521cfc3eb21dd) (q (ReplayFast.packedGroup 6 0x27444b4838525ca15b44e189e3164217142c987b10f921f1c3e58b25164e42f41b883791e592c9e4bb89d112d20e1497289c313c62c84b728b2716fb454495e87dc964f27442b689c313c617142c9897712d20e149728b210f921f1c3e58b25261600ec8a88c4c964b25dcb729149190e4544624885787361ec4362843d098a45a48fa823f05fa03c442b84a712020dd42964b218ada17142c987b12dca452412b8a31190e2404518914922a23122518c8212dca4c2c647930b0b8a15b415291510fb61d544eb87c90f8e4dec2c949e392ee4c2c8a48bed2dca45443ed87dd0eaa124c4f0920913c5283e8a98c1889271af458f8b21164a0ff4591403b8076124a4e8c9c312ee4c2c4e8930b2dca45443ed87dd0e961d5432f86bd2c46263c4f38c1b164e454c60449e793ce2c944c58b2293cf27844c589e39832454c60349e1980a454c60b498f8d5a1af42e2856d0b2a41844c78b4f13162d424c7c7b12b42263c35390bd13b6262c1198b6693b7096c12e87b1191e2d943a2921320dd263e9c3898f16c9275e6808b8522a633124e8c9772292270c2e2856d13a21f743588c87131616524e8c97725ce45245f6906116f9270e4bb88af25d625dc3ee4717877e0da438b97209127239c4498743024a0ca4a188500936b561ca99499d82fe489a4cbc43928b648ca4c0c22f2b35124e34d87ab0e8a1fdc4c584930c2525f63d586c10d361a224bdd07b2a4d24fe04c80bc8927124ca204897885e138222bc0ab11a62204976845690b748740bf935c90af10f4a3880f121e2129a329c2e12a0116763d396a089d703fc69383e109bd0f4621f83d0865700cc01b8039006a3a246c684731d0d03369988743019909c634693372aa509b632886fe819b1394ac4407780ee282401980371426194c0668a17065627ec1388a0f13161fdc1c28593130227ac42b89d126fa265c4dc87430b3a21fc484826d23d60b748fa89e684e30cac4fd80cd142e194c27587c7070a00cc01b898113d6215c4e89467132e26e434887430b3a21fc484827104da47ac4d182dd220e279a275c4eb212d033606689f30b6627ec44b885b141d225e44b89fa8ca7280c19589fb0ca6285c42d8a0f112f225c50f8753250627aa44bc97b0d871fc4361485b92fa27aa329c613141e194c4f18505119e415493287eb22fe287a329c6a72d6a13ae3f58a1f22fe25cc46196ad13d50cae06685b313e503364bd8a03007200d41958a1709d6287c3f590970d860e14507865313c651544fd89eb130214dc42b80cd13a223b4a3391ef1102265c4d1869104e1194e28288cf22aa235c90e922d13f616d44f344eb89d627aa282c0330072225a275c53710b600e401a80cc8657280c01a832b13f6141450f917f09d625ca282c7570b6a279c1f589eb0e7e139484792c12b2913ae46189eb0e7e4cba195ca03006a14144f5873f265e239c461915512ca494449f40778656284c275898100ee278c349899d11a6259c93689b880ef141403b89eb0e7e49e4b1c40778e8e25ec01980350d1a1a5450789970ffa01c4328865303f601dc26a8287050a0214a988d92933b1a4cb4349898d6e44824bfc7590f3525f639f963924ee56c22cec037006a5532275c32b09d614164c08397137113ae19589eb13f61cfc27589e312fa167c4f344eb93d6260439f8a09006600e401a85890b3a27cc28288f110be06ac0bb859f2dae279c27984eb07d604c475a497d8d26537488f87b490b75114473485990b606aa195ca1714261d1441e87f92d7226244cb86a928ce5ad43e7858b13f60e1401b803510b225fc195897c90b30e14019803910ae275c4da87432d4e58e434788ed13c2234c038865108ae0a149204857806600d40bf885710b206aa4c4d6b90ff21d140198037006a267435494672d6a1f3c4e189db0b160e141848989146205fc42b9590ad7327acb6987f9107a283c4f196b913f6162c93256b98d225ae2b56d6ad2c715b4e41e86130b1627ac4f189fb0d2e5ae6b5396ad8e8626e226ac4d505f61c1ab53c03300724c4c9319638ad131d7c903512792c6449c90d5687806600e4989432b86120caa44bc4b908ad0cae27387432b2a225c19556538e3a0daa42cc85909ce230caca48578e221c3c019803502fe06aca488856ac73139caca56338eaa534aaa6c8c3112a565438e832aa9bb00cc01c954c84e300cc01b8270a167054ca7f94dd21655866084882d108a5e1ca6856018eae0fac35c843b09d244442444a4782aa056c72a40198032291a32dc0190cb50c7600c831ca0f3006483c46c380321b0a8c8c019232157ce00c96a6a59b006496655ed803258e2af5c0192c654e2e00c938a831300640c455d780325802a71c01929c5058e00c8162921b00644864e3b803238ea9d4c0192751414600c9050a4270064909521580324852895c019225547e600c91f88abb00642ae4d3f803234fa4a4c0191291428e00c90a2a0a70064829444580321112897c019225d42de00c90b6a14f00648534031803200c2042c0190109573e35e9352889f028c227431580321cc418b831504a24b32917d22f0ae113ae27884eb080d41b635d87550fae41b4b6355c98d9e1b2410b55bda5c25c7aadac1e3050e07f28c7c019085a463aa7fc153026d237e23581fb29fd032e04480d9104e20c446f80b10196) (ReplayFast.packedGroup 6 0x4bfc3f587590e8a4c343cb816f0362077407a80fb077a1fa42dc86770d06346c304829d26214cde71684871fb54c4698f839ca61b10a42df9168a61707ac90952ff8fd61d143ac879b077a464c3f486cf0abe06dc03d8a189c0b38142438eb6a5f316cc2c952f79d3a381473595cb1cad274e4e98dd4a1c716e49eb80fd2c26438c9b349058a822414b5252f593ae525a976ca7b150e2a0c53f8a7d127a2a2a975c42709c14b9e39687270f32195432b8084a5bf4824a20525389d2494cb5252c58ec224da8c8c74723214af64ba92a58d1e24b446984552cfa1b7294bc743262101ce3ad8072a51744bc889515f82de03f48af527f849a49e63528688a4ef1b3496c401980960062936c237050a0c12140c28124a307940fe524182121064bb996f913cd48ce116803502b24f0a0b0c15b02be0584738522f890e0a8ca0883eea44f026c05082d6a42b11cc9cd51ef81f2109ca9d51b9885e5e0a8b9c41b097d136e07f86fb085e136a8b4c1710ac5454e341862ea2a3276c2e64a2f945e596a0f3c6172b7600ac0f39376a29312b484c511f8eaa0c249458e60a113554c963932ea0f714dc8449552a0df14dcb679552802f005c09b4f038d62337a730c17f06d646544a14db39cc23c0c0cf8db29e5718dcac54eab9ee63aac0c98f2a90b7092442d4f638396034c2e14f3f8972426273ac199032a39d2796c0f101092c8e7408e6b1b422c8c72b4bb78d622eda75fc24710b50136026804f06891b5e0558691048e10e4aba817f1216243c4698881231a1164aa886d71d7d3a7e027823501093a1e18484e702fe52444494ddd998a25c48bf4a3d82ba28f21b3c17f071252bc1b349e391a644cc40989e29b1b4224b724d1b8fa22e16911859296cf2d9c6df8f63034a39d25b3cb8503422d9a551c4b909562a9a54acacb152a12b45514d019e2e3cd436d8f3e99fb390ca9a8df899ef0abc0564cdf82fe144266ec5e72589207e40f8892999f05fc4c74ccd882e4d7a662d065226605fc9cc85710ce6594a65fc389133532ae3a1948e99533b0c99e9044920f25c4274843b120d2e166ee8e9e93c710e434784b913c615ca5c1d1870db659921b4c24907520da24b0c5cf12c21ee25bec3eb286e242a5bdc7450fd6488a5b4c73b2ea92d9e73a81a31b292d9609280ab261919d633a871b2ad12d763a1830927012d6e04092a496a71a4ca19921c969f43bcaa94b4d900a1e5a322c6452c812c9e2a091870c72276a249c21509252c9624c85c291171adc3588b7a91131da43b390f084cb099406e8223055e0ba4445888896470654a4f4b21820e46e2531c46b07c528c607c8281099702642654a0f81b252ea4f3c1550aa2472414c43818702500c18b92cc93c7173c0ca969891b317f41f588d893c310e4b6449db81d21dd43b892df252d275e33586672c4d27460848184938708cc3aa875318cd263e93f803a8e171c2c38a922e8fbb00ec3ed87dd22764be243bc90b121e463475f40118d4a431a006c21d002220c4063800b001a21da457c16d2a711ece06c95992a69124e365936307f2034c1dc82db04b209549c58031028e563201dc9770fb625dc01d87dc86eb1d1c3cc403b89261aec3aa897726165b9497b8375191e4524643803b0f6632c49df821502960ee41a2879120451ece249897722925b9497b8375190e1d548a98c68892725dcb7292f706ea1aec35e875516ca16f45a743fd8842126c48f43758f66124c1fe897706e91ece1fe89772292322a3d0c51b0b850dd63ed87dd0eaa0dd238bc8dd133d124e1fe8977261625a424943fd807625dc98591490c26322430987dd0d7a1f6c3aa9151167631ac8a98c4c86cf05fc1b3403b87fa1e843d987c70f961c5c01d875b0d8201ca01dc03b12ee452462c40738e8a19248ef94652b4247ec3cb842d02e601ca38bc97700761c5a3d9c7a107fa00ec4bb898b0e2f4524b728c8722a21f6c3ee8ca90eaa2d6c8a98ccc86cf25dc45783670e3a1c5a3d0c98f007625dc9859149199e33748a887dd19561af48a98b5c89271f6c3aa849287fb25dc97f897726160ff44b48493a29245443ed87dd0e16197c35e87b309250ff64bb96e512d21e844c791510fb61f74385865f0d7a1ecc1fe83751986454c67e498f92ee4bfa1fecb8316a60ff45b447a192ee1f744bb89690cbe1e8497a87da8f4325dc8a48cdf007717142b6803b0b290dd635e86492dea0ff49049654807725dc3ed87dd0d7a1d543a5915106ea00ec4e196e52616262c3d0930b229232fc2de8cf68f43263c4f3817f15522af48a98a628927275c68d437592ee1f6c4bb87552dca452464391510fba1af46258c6922a62ce201dc03b12d20e1497289c302ee25dcb72930b229222bc9b987db0fba1d2c3aa89d106ea2fb42499209141d0dd698585c50ada4cd42c9869d06ea1e843e487c710ad0dd62c991730d3a1ec435e86ad0b2a42f48a387c90f8e0dd4a20921516cd274635e86ad090a5b9498591490b8a15b464395a113a21ec42c98a310b2a10f43e589db0d1127464f08b22807725a41c292e512ee00ec8a496e5190e28c45be403b92d20e1497289c302ee25dc9859149115e15b49b991510fba1af44e889e300764cd45a6403b8ada17142c987c7261628c401d8b5093c72fb46039209163d27462e28594938717142b6859512ee)))) (q (q (ReplayFast.packedGroup 6 0xc043f587930f1e1f8c3f087e705920cec8488531038206fc36a93d9060a296c23d93f124ea0b5cac452c39d9a51cc2ee83010fd63b3416487930fc242440df855f0a6255142cd86d51d924bb293cc02f09e9029622180a49d9b177418087eb0f0a1e3c3f382c924f24cf496193bb1d9a42442af86d514b64fc41bf83a30b524bb2961d0910abe072c0b383e10ac549e616485dd21221b549ec830506021fac3c7933d0182166c2af86d514b614d4a4885b90b3656446c58d9ca03b0abc80e4db79b6e378c0ca8f249b6f065c6db515d8bd25dd2846cec1033e37f26e2d15d1ead367e6cf8dc49bcb379484681951b1d36d60c9819f1b6947fe9618e02a2bb374c0cf8e909c9f539436d8e4e9f3f2a145408a7b2c0229fa783ca83096229ea6d4cf89201a068c6fb49858346374a192ca5705c2297a164c2c906491f960cd8f0685930b244c287f32e961e143bd87930f1e02d43d6941100220f7c23281f9271e00c43f290de930b2614192c5dd06010c861ee832506423e7a4c2c2c90fe6424405d80290f1e556ca0842a7930a0a9a164c5dd06021e4c3c793d921221f9c3d686d51b520b248558a5b27ca577ca0994ba9b53177418087eb1b523b362dc85949b53177418087850f261f8c3f087e71b521eb436a8ecd0d564fc414f9475281e07e48ae4ecd8bba0c043c9878f0fc61f843f38ecd2bbe54f4a084ecd8f5a3b34a0883009d9b4f642148ecd0ac649e40b3824d143147960cf8a949b5317746d44e0b808a382a766c4291f953a9e02480451d9937b601c80331bd90f2621483c90aa536a61808da90f2606fc3f5877b2a89397614691e49b530c043f587e72a961ccc3c2944e9b3b516c7c44d8ba3fe399c0ca8d9c914f42fcaf145a9914e16a46c58da91cb137968468e5a9b5f36bc0cf8e5c9b3f367c6f2819f1d4d43b60d081a31b311a9635290ecab3f08fc7964db7834636daacdcdc3033a3c1a6d2cda5033e3952accd77d21a556465408a8315165a0c53c558b87120e5c5f95589abbe2862ac3c19f1be5045605a80b70229513e3f5944f0741524654a94e50db65242aa6d0b52a9726541d0554587620e82a9fc27d051e1a22a9dcf951bfa068c80b55399d42064c79055339f2a4ab680b81a11d813dbe33d92ac94d319dc5344ec99ede3b2473e4f6faa8a068c0d08d9c9d9354fc6e14dc59ede39fc0d28dc49c9f3e5479d81931d812a8e7278ec8952b1b5454a8aa309622a3aa48d4911cfe37140cc8f08aa63108c202429384fe0a4a6e0c1991b815406355847ea92347fc76052c3833e3612807c31122b93ef6a488afe9f4347141c38b0087bb3e847de83231d190ec61d892c2852b0a541ee50038cf6567a7f5cb9509622e7271acddf201e3fac8018ea11c6a00cc06c841123e540960ab916e84cb0c941324e71882e104481242ab855e2cd2056c261055602b2736c3bb1cda39c418f8e72a9d70c8c7fa54538d1a514ca3cc741282d24c60ae89309b07360ca754e0b8092382a778c40d08263bc2764cec91c9a054c73853c9a79251e26f6cded1b99360e0738d82a9d7360c07580e31b813ec625884b918593e967d28225045a3ec2a6ec5c1276552ee3b18a18a913023c99f545b9eae1b6c7ca4e09808a382276cc0451db138a60738e28a7bf4f7c7144e4f82ae393a479c15111e6074a7a1c22304523d0a9efc0eb28b537be04490d3236e218c17094889bdb37bc36d8dec9ff3035c2708d829db301240238ed89c13011c0218e089f4b3e941138ff89e8b21ac0f94e07808a381a1ddc3bb06420c8c7a2536f837e14ca703c0431c0d16960b085a49c1b04ec7064ec982b2055c0a78ec8a5ef03a47f04fdf9bf259b47214f2d80963cb27aacf171baa4f7c7eb4e1b809e02126e8cdd1208210448174dd18836103481a4d839b0603840748dd09b0736ec0728f549aff35fc70b80d91b7535f66c18e1b01ca037c6be4e1b9b82036470d4d8381c203a406d8d829c0b381497b4ef59d8e3be470782a31de93f667ef94331fb1393e0ae81511c9d4da602580ed010938a69b793691c5113ee21384fa9aff038406d8d7e89f703e427d54af8cf21a1423f549185c22ceaa47c6cd2b4151c65778af716a62bd2767c1571d9d518e2568c46a8b7037470d44b7896e12ec61a544582ae074a821d03d0b8e410a705c0431c1550f606e80e31af93b3e0ad814f1d9d4cfe064882d267d394e0a8815f1ca550de06e8e1e89f7545427d543380925e02a18caf905c22cd2a0dc0f909c142ce08490b2a8231a94307c7470c1d4f360228035101e4e6642285630a12252a995c94b265602a22b4c4230a46059c2b45269807249a2398c7310e520d229c0c84529914dee3d6867f0cf21eac40188050f1e1c0a413c48705465044ac040af81ca203c40d882d104e549c25580aea6ef0a1caa551b783a646dc0634d41a79a35029b9c22d2b710fce28693b927c60fca02fc3c300bd4d9e0a794eb29914d8e2739462931f139c4c748a78b52068c453535d8eca14ca967d2cf2d7d4c4625692bca61b413ca0d92751b6300bca5a4d8b833606746c545a99b6216a2006c2ad00194bfe0ca81931b4126ee0a989baa1c742442af4d1b9a36176468d87eb0e8a1f343e886770d5250f41d8839c9a371fac3ac87451a361f3433b930c9a374bfc3f58d1b21c54c360dd87e89a37) (q (ReplayFast.packedGroup 6 0x252a25bc1bf19ee156c3b594731ade14247ec81dd278a035c25b501d9f6240fa25bc4b71df63b0c7248fe71bfe1144b4d4fd999ee35bc0e18d9d28e657bc7148f971c6749c47f34deb83a638cc43191af0166361c1578dea9c67074ca668861045220b46ed95351c6533de6b786d509ae48d452d80fd0ab24f6ca3981c3074a57bc6ff8e491fce408c12f8cf69ce303cc52d4d6f838235ba715c7ab073655ca6b7c1b128e616cc0e18d6e9c1b1f043c288089adf14742de8d6f1bdb1c9c8814d6f9ade1b54a584d6f82963ad471585590f1e4b442ad851b0a121a2caad8d6f1b3b4ed48814d6f9c162a8c71481012c7237b454a8d9d03a621844228e0d1ade55cc0e98867010e54548db821922de3f64738901ca5a3145c76e92d1276a4dec86652d18c4e52bcab94e2b8b7a38aa76ec7b125a138c6a2281d302ba3a62715c6d50a1243943c293e50a36070c75a86d521ca135c2288a5b01ae10b49ed8e311b8a38aa75ac7b106ee4332718c4511dba2a8c3c7876b1c62480484691ff1b4a3ad411582af073a097c174888d10924f0c001c003293138c6b4c8e309dbb39f46e18e1d2d363b42715cdd31dba38ac7488557235a252ab4dd69b12955a7e4a5884510c25112b4dc847109646bc41995f905c254d2ac3cf072b0d274604789d09c6338c46f78dd8ad3308a44985687a73657bab41c7ab02360254298839b0321561e5418d8d15193d36745909c896f014c761903f1ff63f9c01a8229096d3d0e06d80e71c553d067a18f41044a3d3275ad5871d693cee79d8f32aba34e2cae84ec182ae04a26fec2f505e602122fbc5f72d36157cbb493c501ae3a946fe8e029d4b3cec6c74dfd80864dac4188d8f1cce06646fe8dd89ccf3a4436d8ec09bfb00d40cc815926e637f23f2cea50fca39f40cb8e668fcb3a940d087e49d4b3a947b681931e49360606d80e11b013cee78a86db1e75518e5778af5243a2bda7d8cfb128c51ffe3e087850ffd3df67be8dc2ab1356247c456538eaa266ab1ccdc5211a1b6c6ce95899d72067c6fb5115882e10447574e4f9c9e503a0fdc1fb0021384e88a86e29c07380c6c281991c2525be01381e912dd552e0f689a8a6f33e5c6ff81951e7947168e29378a93b52749fe51438862450aa82c7450f9d53767668f58a977037c0758e2ca11b42347ca547581c603947f048d591aa3dc28f2d1e51309478e8f192ffa5fe58e47354e9b9d360e82a2dcda7033e395a8f0c68d0d1e2a6a7cec225043e3e721bac60906e935fe8f08d7ea87b424452d52c3834606846d05271aa963bea741c15702a2395a6e0c15702ba3a726d7c4ad14f536466d78195032636426dacf3d1d8606646ff4d999b3239946da8f049b3337046da81951b3137066e08e7885930b24a398e8287bb0e341c88b00863f0c7c1ee5251a4a21a22164c2c92b11182e928860b0d114796700819f1d890b262d682c89f4305cc2b142c98daa0b2484892708b2347147d08ba485931d642c88e830592070c3ca81bf2326253c9ec94ba8f5b067c6ea459185923a0c3ac894f0b72164404a875905921eb484891e5213a1d149809572a3cb1b549ec90fb1b1516462c88e830592070c3ac87e9129e16e436a84830852158c0b9931923f6362a2c8ce830b221d6416481c30fd219dc4a785b90daa4f6487d943c8b231d641648e8303861fa434086770b8216e496186d527b24244a1e94750b224792a1ec5932d6a362a9efcf8d1bf2067c75d51e59f2e37fc81f91e51d854b0e0d88e838b5a1b548488e8324e3170452d525dad3e3eca725c6db1c9547a60c981a11e513e7e785819b1d013a2e35582830d1137966f291e88c37186c7f44e838592438c9ec86d506021d644a79091060616e42e08535267a3a0caac81730ac649c46808f9e9b1716548234d01930a340496181931b153a0e18087590592253ca2d8e8321c653742dc83bd06021d643f481cb02ce158c214925d0b2a5412330c73f0cc13a0ea2d83bd06021d6416493d923261fa4241842927be158a190c47b27e21aac14e8609208d0c7e1908e8b063e3a0a6d5c19f064636aa8f0c0e728792c8e591965323c159b60cc819b1bcd56468c99590aca72c8c0c99639833e36e29efc16702e6564277ecefd1dbe1b6c77c461b9f6e186c7ed4e299c524f7a7cfcf071f3d226e0a9835911362114a64813702123992b13c32326cd588e3a292eea8c7518c61a55cb866e1e62a2dc5ad28b51f463a287d0a8b716e416485c12b964cf4a2d55cb8bbe438aadcd019032e3cf2acdcdb72b363db2aa6c12f021e5532acbc1951bed38066ea8e010db637e2ac8d2e129753b167628e92ab1316b41804ec59d8a1b6c75d554b82a237fc6f78e48aa8b08a48b75047a07e3f9c36d9046a9d70a2ca835491885a1382a3ac30506061b3c96c545b8b261b5426b938f152a40fa7d6cfad29d63ae2a27c0f100e9362e74986db1d891fb66c587eca81f3ccc75c81931f1147ce7c68ebb03263cd225bc4b723e54e3e7618f9703263cf2961cd01130a064c75d50a586fe0e8a766ce9303263c5a6c7ceb91bee06647994985a14a3d62164c5c105911f9e4c28f568fc31f9c3f08d8f03463a323f3cf4f1b76069473747e387463b22308c6a30c22565c14084748fc3067c0d08dca817b025405e43478cfa0d1a313c4430c4d0b269618ecd0bba) (ReplayFast.packedGroup 6 0x21148d78d010aae4a9c7074d019b42252c6d349859c0a064c7638e15001a3c3a1cace811b8e3c2c8528ed285cb360c59140cb9eb23a046e38ed32d36387a02fc05f01961b5493840cb8a3e032c02f81f50a12147417285b31dfa0114a898d8b267a1f24b418ec5029e252c4258845278a3b144c28d0110c200d41ca80e703a50b96065805f2a264cf42af85091dfa3b144a5884510c2380419689848197017c0fa86d522b9017e02f976903ea4be428f805f1ff6032c9e28e0081973fec02f851b1ba23bf4701933d1d8a1424a3a80cb1fc24cdc7ed8e2d05c7252c1f6884a81973feca3a805f0a36374499e8ec51dfa053c0228e0308a200d42848dad1b76410481a84870196206c17182e5217257e26ddcffb28ea4cf4762814f006a142436d822b205e50cc425894a9b5b392c721405f8a3e017a6a2d1af14b7218c196464b9be2067c75945bb9d6e067c6fa405f83ea3fec99e85590daa142402f89851da64f742dd846913d201146e38e811f323d647bf814f129608ac071975880bf017c0fa86d50b7611b4234860e872b3f847f480e90836203c1ca82211f463edc1488a1c80bf3fec77e850903ea4cf4762894b108a218402f864b218611cc23b860e8c97054470091e521a5017e0fa8ffb267a156c2ac850900be3b4c36a898527ba192c6dd8eff1cde252c423884b235e20cc4658d4501ae35fc7fc8a5b08d2121424d8f512b023d4a6a2d56708a2524426b80f3090a4dac70b464b9e16371c07189e91b8e3a047cc894b029e08ac423884b279a50cc8d784171f0a559c6a28f7e80bf3fec36a855903ea4cf492e93dd0a12192c06b80e101ce35fc52d84e11b4e36b4242849b08d204246e7805f1b99192e0fa933d0daa156492e93dd25fe14248d484510c9546a68d691a902a2074c953c86110c621148d7950f027149766808ec524ba039c97b525d9dfa1424b4f51a99d8e3a0c8d445bb8b76164a8d6cda7230236e28d4c9fd235e530a8c0c15121ab04248d98138a14b252c8d69566a08f0424a4c503d9a3230945eb91811a1d3fee0fa87c70b2a1b542d888049feb127c7384fdda7160d22160c231058116960ab85a482931e9c0a4458181461602039c69b00e53f660a8813a8ca71a4432948b3808622ca1d6c3ad2e4d3ebe10d93609f5b053ca034f4d81ea52721d8c76307613cee3ca95709ca7055c7294a63884e298a77bc21b235110fe21f9636942308e40fe45f38be628420fdc65703f53a2e38e970e9c67036cb264e318e924a9a30ec6b90c39388e0708e229be721144a54db5a1aa0ba2412c0991e9916ee2d784d683eb07d4a4181f524b207d46f988251b6a07d40b986d51ce2125c07984a12922006491a8239074a0e8474582510b7537ce0fa86d50f2652c2412c1f5104a37cca8993d69be707d441297691b69209641281f502e61b546f993292962411a6f9c82503ea36d63c98795208d209636a842d104a07d40b9842d0ad61e4c6da81bf1afe3e5caf78e329b6b05cc216856b0f2635bc6bd878d0a2e0cda190d3bb050653ca0fad33d1dee37cc2d98f3b06423f641908df31e7607d4284938f1f2e3b0c79e90471cce3704083932903a6059c430965d1df50c866da8df306421b54216941b08c23ebc9ed4db59e763bdc6f983210b661b546da8fd90daa07d41908db51be638c279dc321278a16fc79d4e319c524e3c7188f969e7737cc19081f51f5a3f742ac855b26d24e3c7cb90471d863fec7338dc1047649740e94e319c6221844168053207e3b0c7fd8fe71b823cec01a8229095e45ba7eec53503ea37cc9c785bd1ade3ece1d395869f5f1284745d3bb1af63a2a7d6c6d50ab220941904f3b9e7a4dac7244e3d8092010c71e4ef79be64992752c5bf1009399e07380e91fb937ce99e8e6706424f140fa86d50b7e201c3c78e4f0ed6147c2de8f3b1e0e37ca733c6d5064236d621688258b7a4f6a325c5bd09ad0c8699e83208bef1ee439f963c864316f441285f703ea36d441293f11cce192c2fb81f506420724852464b904a17dc0fa8db51cce17dc41281f508a2192c9f8832103764292733c5f724c936d681f8db5152920962fb81f50b7a1b549688e7109ae1144325cd7f1e7a3e5c7618ffb1bfe559c412864a8bef16f42fb47ff9f5a3eba2fbc7ff0bee380e077855e9be73bdc81e8ff5021254ba2fbc14b0ffe157ca89877b0ed601ec98586d525a205c47d981f50a364dec2fb8ea51b1e380c7338487033237ca9bdd37b152a3f7477b903d1fea08ac44d537ba7e24f4416b862f14314c2e0dd87fea5a310b47fbc0fd09bd3ece3c793289f5f3ae49c68ef68fff3ebc0fa85b30b7e16f40e486d51ce21ffc28e8535100a4dec3e28ff71f6643327fbc7ed14f229f45418a812bb229ea7d9c04b27e24f448074faf83ea35bc1d387ed0a6a16fc2de95869bdf0dbc1ce4d6f8a3e072a0fac1c103e912de75d8faf1fee589c77c41f58b6651cc6b784b72a2637bc04a90a124ca544c298825f1d863fec7f38fb304520c8c2af8ec30daa14247cb81f51b1649c62de90e483eb4ca40b38efb03ea04149c494989bdf37bc6b792649bdf16f425b8d6f0daa43946f78fd982e24ca46c54def837e51cc6b795ef1afe2a8c7cb8dff1c9237bc7f34cf78f62062c1bc837726161dfa4bdcdff1d8639244bd8efa896f16f425b497b92f6))) (q (ReplayFast.packedGroup 6 0x1986af48bd68a2f53c4236c6f10d11082e105834485e746343c040b389ce46f203ac2330b7e16cc2ac855b016611b41ce87ad13aa0e843fb87ab0c261d1417d866123b61d7417980751ade0e9c28b95cb0dd2397421a8987137e0d9c50047ad85f20bec04240b38b7e02ca3ccc3d3239d02ce11980b28f131d045df47858f0a3b72342c7a50ea649848bf40cf8d8e033c96d452588be1c1225bd1f50f1e0f1e34e94ce816712dc2ad83850cc20e8434d86130fee02cc5f285b323be31643a98a7d13e2164c62a9081165e1b1c1e340b3896e0e8429285b30fee2a0c3a2875d070a02ca292c5b3096e0e8430987f70eba1d1433083850b2647d42928c4514f62f8c7438b948a4b184c3fb875d0e8a1a6c2ac83850a6a0e7434287891402194438385250f3211bc26993a88f131aec8f5843b121644ec46e803b074e0ea44cf8a5f1d0e2c5a342cb8914da32ac5f44661896e2fd41d085b30fee1d146308a8d0eba0e1463d8e87174d189e89a91370f6d188e82a9074896f08cc236c5b300be0e1462d8bef18ea2a1c63f8c9308da377425b451d8d4250ba25bcc8702960e9cbcb84a197de0ea459c43c7ad2e1c14269865a86df0abcbb840cba07a2de205cc3090cc1017e2de805e816712845ce405f8b7e02cc05c868500be1b54065828d05160a141b7901d100e1e4ca36933d0a3e14243138a950ffd0dbe932847f08f63834403878f078e10a42a940cb81721b5402f80cb0a121a1428f851d01661eac99e90490ab20bfc152836f0e8a43343c985171bde12dc76e839c896f51b40e58395abea0d121b7c74528da0bcc91a94eb2bde2a5431140b38b6602e43e487cb00be1b542c9836f050a02cca8984b7221102ce02f836f050a02e41cd828b0b261f1c3e587c923b614743d586850daa15642ad82f3016635bcaf180750d16120c17a85530c8e1b4a059c05f23b60dbc14586850ab614742ac80b90f8e1f241798d7d050a097c2c984510f564cf4866851b0a3e145c28481c301663664ae5855b0ab20bcc3b5879508a2142419f83951c0a3644a2d8193020a36ac7ce898c86df02e43d587c9219a145c28f851d00be476c36a9049019615643e382f306de0e7225dc4bb1d390dbe76e836f03951d969dd81ca8c4f3ec4ac445578d9a578a25bc23f22860c0c30b846324ed0bce025944e817316f405c40cba092544c8c2856a816735f41ca8e83096e155c41181d50166032a05cc68500be1b5405c94eb0b3616fc402946d0ec902e6342805f0daa0bcc078855f0c4e03442df80b90b6616544028765a07e37fc3c48f068c4f03c49d980d52892189a179c6d51d4a1a1402f850928920bcc3d6851b267a147c3b247adad6e4f146b742f380be1a14a2484510daa1eb41d983a305160bcc17a855f1bfe39246be91188f5b017c342944908a21b549e395c3267a40fc6ff8e492bde4e4c243851b206502ce7ef80b3081a12c46d08da705c6361a3c4d5ef02da5d323b2ce49206640fc243897a857b0af4163868880eb1eac3ae855b0e8a046c03a802103211a1636a805f085a16f452646798d1a21b450240b186463e8a02fc0b10362017a311cebb19fa5dac77c41f59f823b7c9b38e9280bf07d497c805f016207d40b893292892077407780690f561e2428b851b219a10fc31181ef2715188e187839c8aff103419e44c7881a48ba071c9d31d2502c60fa80e3218602c436a805f08624ca403f865d0eca059c0b981f501c61a8c19d87ab0f9216cc0e18eb52bc6188c1a2420d841a0d1223bc6790d0a11f2071c0e30daa02c48ae81f481c7017c0fa847701c512de741882d108a3bd409c894b021239aa23bd2f90b6611cc23b85950f561f2430b8d452199038e0fa85b30b26017c21880b12972052c36a85bd21ca360c994817308a22c8c07140b1829602c2250cbeb18e23a1c62b446d82fe263a11ac3c308160fc2065cf311d6e559c6fa40b180be1e243ae81f5046a02c428b85b31dba02542ca93b50f5615fa058c1f525f212dc02f879503ea08d4a3987890f1e1d7436a850908a211b425085170b7e16cc2de81c306763b743d5811b2bc6064404380cb1afe2a8c28480b105ca1eb2058cd7f1546142436a83450c461b4c1ce82a504be37aca2d813b109a211c44891af05d202c41148dda894339c4218855b098e3a7c23687890eba012ca24801909421eac2d9823b19ee578a3d6c55703a512ee0cf8dda896f07d411a805f0f121e543c7855b0eba145c2d9833b03823b743d58101023643340c8802125cd0b963d68e92846b07d497c86d500be10c40fa82e527ba12dc3c4933d0f2a1e3c2ad85090b6616543d5851b0b7a43346a2832b08e62a8c8f982351eb23b4c7538f771e8203ac91c8d88846b2a8c76680e7046a072c19f8984846b039c9b493bb2766086411a825f054a3b64174888f111a12ec40d42e580be4cf425b878f0daa0b947fa8d7f16450b963c782e4896f07d497c81f500be4cf43ca878f0ab6340423785bf0b7a12da6c5cf7f104e3e126a2c23b052249ea25bc7950f1e10c429a84b71f66072a25bd369043208ec78384b69a031144071caa30a1234047ac8dc701c60e52680cd011dbe375478b80e1230134060738d451a02074a6a2c0e71cae3b1c6d38d452acd36264a5813902123962680c861108a252c09c92a7021236222abc86110c6) (q (ReplayFast.packedGroup 6 0x229a591ce410b8e3872576c50d05c51ca607095988e471c8c394879c952b0ea48be4a5d9f2e06847614a318d4e574a306c7210c19262652e8aed07262e3a48dc75f02351b7e36f96e491d31d7c50c48e5842a0d12470d0431f2922ce06d933e9123418452f4837ad5251fa41ad38110c11bc635881f70ae90f761ee8ba1227625dcaa940018f160002320c3090f01145e358851089034d6c629854718d511369a7935115b5101e2a38a3e87f30e245ca43dd973648745c942a78fa64d34403418191d21722002cd1719a2150429b8ce4800300040028c65190a320c63f8a832aa625c44089593173900161538001100a00140c085b720324114976839105f72f9c29b8be4830300044028c6d208a14dc62f4001800a060400042ef99062a0c1cb8b9c80030004002867b07f2404c6428beb18ca16dc62382fb07522cd49048c7d07d60bba17dcc651ffa071c775850d05df401c93a91ce80030004153c181000901de6a88a8b16020e4c5d2400180ee00143d786d5238a404c7b6815f0b8e403480c86fd0dee1bac7e6901701ce08ac20e82a7000236dc94985168003070c0df81c11ffa3bac71b82af008a0bbc000924685db0f74573839917e50a868098f6d0b8e4032132c0812d0901de00280770303063c829407784be1b540c090131eda0fe40af85c70ed6403480c86fd0dee3f3480b80e7083a08ac178888d1192190430c91d700ee4f0c8034181800a0bb4223844d08821a0434384350302292c34f87af0b0a4c0c1508a3125ba566c1328a8b14fe29ec5368a7924361a4c6bc96fe85db00143d794390302292c254930304ca0bb47cb8f3d032e22ca176c1c32d12411481183a917ce15045f84265963a2cf41c88a5e830300141328447089a1104340868710061a7c3d7858526060a8441a959b050e28c40c04265800a1ebca1c88030d3e16dc240930305da099483b90a309e21b0437586ed0de229a42038f890fca4ecc7c192e914f50996228869f04be1b540df81c103863b4470e8f73294639f4a648847109646bc47095f91b86099436086eb0dca1bb44ad8f891c523e547c1848722e509963d790ad052a09f47a382651ead0bb62db869f106a0bb485186f10fc90bb612f86d5037e07040e18ed11c3a3dcca518e7d1d9253249cd884d01ae0bec44882ed1ead1206401869f000a20dc981848120ee428c27984f10dda29a414d80b503f200c2240c5b70ed61a7c12f86d5037e070424086c10dd61b94376895b00ee3f8c73390431c7a08ac178888d2946394ca4a93c3083a40c2240c69f0f5e42b4127818909021bf413e95d289031dac34f8f432946394c24082950656239405b8ee30cb61e440ba48e58daa12a437b91ef116606849568e551d223ac41158045199922ce53e8a8b14fe1cfc83e8755251112061ef8480906f00142db88030d3e20dc85186f10fca20d49814837800a16dc34f87af260620d40d181a1106e1bf437682fb2a2237ec2e38df6906f22cc3758a692736502c41b8ebc91671a7c34494a31d923af49bf88378b8e3ae241aca7d14f229fc8368a7a8de31bac37686f08fcf08ac8b646f183021a04372858709e6492ca1241818ca23b8a007c7af22c900160028181100a4064007915904d1003e7cb90452032171c81f85c3093a003cadc81a3031637fc07c909d228e4e6a0c0c18115290fe6401901884d3320c57c8399150506060c080050f6209a48098f6d02be171c80690190dfa1bdc37586f10b86127c1c08fcd202e0fe42428e37045610746f19527097f20b4459400f95022a340078a8a894f036ca4443f981f224fa134c181000a170c1c0891b04d23e5cadc81a32c3909a600281810b860e0436284850daa1f9c7c79059294207040e181870316370c70e947b1ee611140189527106a20dc44888e507f2036437e8f5704d20bb615782ec87f312147c484191afa129c1fc90f11efa12fa3f3c91b0fce541c37e81a31b52171c6fd491b9aa22a2a3f3c8030ed6170c36a91071236068c0cb81cf164607442e389890dee2c9424f92732a76475471e87e72b363614115841d00ee491c0e182af1bd12c8e6fd94a11e6d26266d494a11e65246e53c8a8114fe2a3452f86bd14910e063d882510d3e0c541c081c325350606002891b0302200a48dd2430b850fb689a928c83031a743d885c30d8a2404aaa914704ba532ca3f895b0c920f1a002c3ed17e62a541f6891b20263db42e385c320324034242849f100a1bf437b8b251c6e3f347a19017200e08ac63c815f030200147754181837e3c940bf8181267d246e63c8c6d260613a45459669199e14441d486b70d762cf46458493189d0fb654a83ed17ce2fa45fa96e717c90fb61f690131eda171c0af900d2032170c592849f100620148038e3d23aa38dc3b586d50dee1bf4207807701b6405c7e6822b26bd0fb61c88a8d07222a041c58b992dce2e5a007cf97208a170c0af85c7090a40fc592849f2066392420780db267e074c007808f10c2219c48d88c507da26241f74a9598ca31c46428c832dce315a33dcc832c1a2faa236c6eb08d9112634f8448890719ec340870488ef11dc24195e293a73694768498f97de05fc63a498d85064e842308688930b2cd45ce8c852c922faa4bdd1ff1c3921b69de8704844708ac111821d1f351ffe0a587ad87720d123c0c4e725e9) (ReplayFast.packedGroup 6 0x346466d95c112ca1b2a260c7a30e7e13949599628896f1cfc3c444839a2a308c5bb965317a90af63ad87472875006e00d830085575ccc34f828b104a2634241429b8d8e4eca149d64114561b94149427b84f6065c0cd8e7e84f739a40d08f088037006cb60801b059231fa00dca83190a0aac14d827b00361d143fb898b0c261a6c9be92df2e9642449ec82bd0b2616dc2bd8cdd2bfe0bf4b6842bd8d361634af988570b85006e13d829b0556438c15e801b0bee09ec15e84b6860b106c32188e30981006e87185950b3615ec34e84b7060a4f6484888af003611f225bd091229e4272182c3a50b510af613d82ab284d09ee14d82ab21c615e42e183050f561fdc309869b099209ec2c98563096e10f40b3954f057a3d8a13dc61313161eac2c984b704f624022bcc29b060a262c1ce829b060a1fdc3a292310c2615e42bd898b0f5e0aac871933d28721ef46808d95066e1d7c32891fa8f7b16dc8488cdd05165b42182d0e305560c1499e83a10fc91dee7548f7103263ca21e4c7550ea633ba182c29b0b360aac871933d074216a423991ce85370f243ef82ab21c61f8c99e93d92122170c14d8305220e24a4a7294dd21c60aac3f1909127b2170c14d877b0d4e4cf43a287c70f0a500c23994b485374cf43a2946707364ce43de878f0f0a500cad7914708e614ac181829a8fc716544028d988fbf0f2463f86b118e2319466f8bea8ef742442c980c10bef4cf43f643c98ef60f249a583c90b6e0aac29a942704d255b42fb8cf119ae344c6678b108bef1f7c67e87150eaa332c6798cbb0d1a17da1e4c77b088216dca1e90910556438c3f187450b1a41cc91886a720ee28c423c878f267a10a41e4856324da0a440b394e52776072c63f83b928611f8e84888050fc62bac1d18f711e5247a40ca8ea91b66379a3f1cacb179a1f8a6ccd33d271d2f3629a867b0fbd1f8e67e87e30eaa42bc6658cf3182a25b45b147e399fa45fc3aa8cee8fbf25c44088973118628146798cd917ae139483f47bda67a1d14a33839b0f1e1e14a0195af017643ec01491292ab614aa3bdc2ab0b6e1dea3c2c7ed0f8e16a23bdd43d21c64cf463f8c4718ca3ec461a921b1b321a3c21b8975014e52b22c2cf1d1eb112561cd933a870331c46328a4918690c5640a8bcc85572a0c64290e32e9642442c285c305561b14a3987bd0f620c5429883811316184c34d859306f242ea1c0c33b074a3b2218ac1870f621b1434f8381062a42fc1e7877f092a1dec3c247bd8b0a170c15586c503821a2c3de87f70c2601cc2c996cd087a1314b3a47bd8b0a05dc3de8e0317d51ef60e182ab0b0a07040bb91a105de1f7c5f542ab85563212365c3910d1a1ef2155c5850b8651cc9ec90910382070c87187e30d960aac2988305220e3714494d43118fd0aae3d882ab0e8a246e1cd973085572014af78df72046392452e96b728260aac7f346cb8fc616142e19473212206fc0e190e30d9614c41ce8ec88d9751cc9ec909112361eac3a286a92d6a1e4c3bd95e30da21b2a48dc8051af657bc6fb8a5d012a0a5c1419413032242f43af90628fc716142e193d92122070c19d85930d4e10f43f1929d0606246c298973b087a070c399892908fa10b48ec856292371d14980839b228e1e3c6ff8a688fc70cec3a287ab0b864f6484887e3060a05dc63f8c7118ca2fac35893531a021b4448d47e38b86164c21e833b0d4e1d143d593d921225d2cae683030ebe046caf181910d06127404a84ff053e11dc30487c7085247e48fd4585a8e642440bb90e30f5e15f42db818f031a161470286130fc636fc64247e3a8723e443f14dbf97d636fc1c88c829b7f319459a87551b7d3816a1e9473212238147078a31213a1d1484886a92e625ad43c790a10021383e9cd95891c1b3ec463f4e05a8e620141d08a5c9c0731c46328c8315f2250c89d86308fbf0d846388c651a021f7a700cc8307222faa6fccdf92cb1246e1b09227123606426dfcdf920952a568338a949b6705b4a494d959b6639d46df81931b2937fe23992369bf3419c1b44df78b365a1a6facc65190a31c46418b9d0eaa416a6f8c2e51eb1297652e90189bdf17f44a395650ea633d2680cbeb190a0ea459a4cbb9a02332a565cd15159633c46898cbb1846335c90d91012c5137ae1f5925293073c9c7f88fcf1dda3e9c4c190b291d3375c74a81991e311b2e36588e89bd3394c7678e7a9bb73ec462584ab1871374682885869b9f3d7c73e83231e8d36a66d48c689b9b28741a78a1d24f608e41a24da99b5232426c9c0350066364a6e4cc3d18f248746364dc3809a0d247ee873307a136ee6d584b11b2136de040807909bd27066c989c11b9136b611f879c9b57316c29b8c689b5330e45d0972318e9369e6368be707162e620f3cdb103cd36966e385c71bf13686213928e9b23310429b8c429b0f096405246498c924b5a6c2c31128c135f636295228c17182c038442b88563a7a6bcc80323aa20126a2c2a71009225e07f86fb112d345e5348ee28cfb19f43418702927f03dca9f893e9a0304945e24cfdaada1f5a575ccfd07320e445754cfd96260e346124cf79492328a3ddcb13197a328c3dd8b78999f1cfc3aa927c999b03fc66645478a8e15045574b8f81f22e3c9394b2396463912666cd252a7e2e3e94893bc964b03a4a4f48a794d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb42dc84b725c231c463f8beb188e31f43f584e902fe10ec6408575238e598225bc5b918e231fc5f58c4718fa2cd427486af02fe10ec1f582490aea242c46e89250292122436c8962875b00041de80910002464c3f593a28123024400096c127450bbe27487e323b9024604893a2819705dc4ca409198fe000406585b90b820bbc33d8cf3149e342466c8cd3197a343c35991eb08761d5c1f5890b1212494c91288dd124a23d429c8489096a43f44b185150db208848df81491062024415880c685df000433d87590b8232f436485b91a1233648f5890b0fbe328c49688810eb20edc1d6830f0d925d0c2e082ef132a1eec0c384b7251519ee000868d0b72170417788ae8a174ecc0e081b923c512de10981bf069d11763da895f22aa05fc2b985710ce61c7422e40cb800219ec2dc84b7184a344c5eb8cd90e8604940a28d0902fe0c2467984e914a2293c2e08cbd019610ec48589090bee02cc46e88950a1614e429e84b506524734b8a44b7800219ec2dc84b712be45542e088af0cc61a3462b90571a0d22be6328c71144e311a357c6b50d5e2dd243ec5f70ae900060008a82903f0c3c4ca47e3a27658ba16ac5930c2500060008c8484d310ec87c96a484bb1af48b08510819733cc68495291979000613480cb0f62000416a87e304ba095c48085c287031a6c3a287f71316510442b425d819609a400082d52a121f8c5ce8b3518ca1af4638912112e244cc4b988c309d21ec42b785112d4a10d40bb8c47070224042628c71224225cc47a84e90eaa09741d78ae28703579c62b83d3252d0b5606582d5115e207c5ce8c6515f20e046388c350eaa13a41c9866d0d764a1c623887d131922be0659509000121761cd90f6903f2cd435e838085ab032c42e800184d2032c16a83a50002207c98b83b32db251ecbc7912e903f0b54065881f15960e9417788af19e6458449048af95960bbc583934280030b54065881f15960e94177801b0b2e22bc1d995af012e378c0d880ab14520002457c0cb05aa207c56582ef115e33cc5bc86bd13c922be16a80cb103e0bbc575481f874a510a18ac97122662b842ba42d5915e207c13480cb04a20bbc16a831519e62de468486bd0a222b860bb912285ab1a7c12883b30d8e0bdc16a8999132a05dc6fa431598ca1d54570895f0f724ad432f8314915f207c06582ef04d22c345758cf316f234243aa86bd115d2bae5758b07960e257a586d4b30b852c1e5708c64896f12dc3db4aeba5f64ad45d54ae3a77655240e59675026a4d12570c75520aa1f5c35e8b6d09d24a1a490cae112be4d0c5bc89211a112b863aa90552cc64dd43eb4acb96262c3458388e315c127963aa87d7115e25c46848811268509a6632826918fd269621e929c931b3a5caa84269931a09a406589a5173a2794358912112ea22044968af907261a4499a91231252090c30a826f0c6e294e0f6910893cb05dc28b8c70934b09a4a8480ca931b032c134885d98ae0f2442e4579831e1ec42c696fd03761cacac794e487930ebcb9d979120a109a600d826919e233cc6658bc50d6212dc346885d072e1c242bc83c884d31d544c68269134a344c66b8b11096e1a54b7387091a0e16dcab649a5931a09a4065801b134a27162ca8805074a40624d2c755134a2f5c66c84e510ba1d0c3aa87a50b6e33f44ba8973110224b444a87bb2c220c1c991956506a2343c32395aa8f772c4c5bc87bb1352194c0f686372b5126360658251131a344c66b96e72b66341a4c6c2ef01961d543d786b11319269635884b714a5263663888151905238e3a0928c915f205467b481f81961ebe12895b281972fac64280cb18ca1d5462b8c71173a05fc1c483090e861b2a3c4c75f103d032e64280cb0f5e1e243f1c58d0c264e8a3c4cc6527461ebc0658789073a262a3c4c7af01961e249d187bd819e184a3d7cc6527461ebc06587450f7a583c1ce87ab215e504c62396090f52315c5ce8c7d09ca0c243a18dee8f7b1ebc41085b70f791f7e34789e48f7b31fc61a8c4718fa3ec4ba347af98ca1e2659a8755197e2e7230ec3eb0c39033e34d86c707720bdc8d08ae3019e034c3e3948b28464c3a365c4e90bee250a330c17f1cc219b4288461f86121cf42fbc7a92d2115ee0bf9528899313a4b2f44c19d361f42065cbeb1906032c642448383fe43f2065d3a30196120c90483c9173a31f46328c57061217f426044839a020e449c28c5712da2d8c3aa896d09820c2458c40cb990a032c1d384831846305461286b10eaa442c4b888112b621cfc60744839c02032c1d384831a2633cc3aa910d12e241941dc83a70cc1120e264839101960ee42418cf089930e4406583a70d1a27141dc8b6328521d54b88895e86d30ea46b8836881974e8c0658cf5184e15ec5ec8d111a2a0c24264457b803615e63a385f6819715ec2bc83c90196344c64383910d6e205468385b71595032e2bc86cb1a1e33cc1e486b1003619ec5eb80cb06121d1c30f86370f11187e3eb897120ca25d449291270c3e32f40ff85b72762342412189a48f131d7c5a646cb87921ac43eb89711022564cb148bbe8bef1d6c3238b4c8af315e42bdcc23182a3094aa989711022564c5c645798af233c468983911042120a2bcc67b0af233cc5eb8755133620845bc45798d621a344e2882116322d8c3a097168993) (ReplayFast.packedGroup 6 0x168c0ce80170b1e20f40bc926507521fec647874d264a25c48998c5b2b4631d20bcc58f18961fec93241238e9a22aa00bc19d0b460e3400b8385212d005e1c681230c761f8c00b83a90eaa4afc65f8bd10e8a2f3c4c5839d13921d7c8fb84d482470ea4124855d0246327c664843702fe22c42bb412387524afc62a40178e761d341d484e5096a14ecb2c817d02f225cc4b888c311ea2514ab0959524ce4aec289830d02460f9c00b455d8752329c2ae8ca4871b1fec3fc8c8f07521d3499289712266263c9698c7486d31fec649419daa8e168c0ce8369167e551c0fb436986d25a4c41e88ff192d0da641e83a9071a19d40bf935306d20e245cc4675907a19d41c48b9a8ceb22b43a68cbf17350e3641e904d18aa42041c48b96833b168c1c6819d0cea2dac5c38b7316be1d444558b1a8ceb551c3fa86750db210e4aba890b227625dc386875b895a4a92386d55316911b665b78b4b086e12b495e97448ceb2d1c5ac8b57086e49ba0ced547033a30fc6288c7b18c210dc25695a3254a242a1b6d62b1106446a0cec2492a8e0ea436c86750d1e06741b683a918ee31144e684372621067634783a9209a31048868437095a06721b6c17f06da1c34a60419d875225d44b888d32cd6419422c871b033a45f233ac3a9185e30cc6168c3109ce58ca1b4c36907520924ae789b519650e362d195470ff21d141c696930cea2d545b58b4513622dcc5af93592aea05248aa8b810eb6224c58d4675849230fc3478c7b18c205fc33a438d871a1f623facb4319be2d023ecc74516662cac4d18b2d16622cbc27395750292455459b875b11262c5a1c6c7452a8e0ea436c8385071a4bbc5778af315ee1fd457a46d98752092431d87e30eaa596436c89710d1e56fc3ec463b8c76310a47fc30518a107de5998b2d03ee2cc2182cc6f060a31ea457c7510cf522b6841817f18ed21f612483a911591fd63aa92448f773dc46f381951e511cfe8dd873f1931195e32b91308e7f59a46368b3d2b9e31e237fc755197d182e1d4855d82fe573a249c74d0eaa306205cc767017100f601e81fb8b56006a05cd48f092502463aa8757191900f600d803d01221fd48e94091807a006c2d180b90122326463c81fb0aba3022241c3eb0bfa13a48ee922504d2242c0618243124a120c16d455d88761aec9378c1a83f731e46368c4f018b517c2bd40918d8e168c06280911842307460596a51216234c98187bb18561a6432891cf0ffa517437f83d317fa12a447f409197d22f9cba78bf124122fb435b97410eaa024440a40c583f6031463783b907221574628843b2d4a242c89d88dd12d218c43058c9716061ce44cf865f0f69182e3638a0d0ebe1a643a38651239e41c48fb930f28ba3f2c305455d8ffa15720fdd709018b03141c881fb0c4e310a0fdc17f07225d3c4a1913b0c62189c6268af10ffa194498740c58b4631141c880c503f61d7c3638a01232107ee1c887fd018902e605c81fb17e50eb6274875529a60fac274873f241907ee05c801b0b4632640fd8c6d0eaa313c2bd913b12ee412c59e41fb99d62dc43aa83ad209502e600d85a3017207ec43e8c21183a302c61593030f7521f65f4887d18321d349418c0c90fb2c7cba79741180d0ac687e82b525a907ee0fd82b10aba31ba33bc7190e261c6c43e455d8722314464b83058ea219ec5d342b1ae1207ee1c881fb0c4e0ac46598b490e7209241d4899c85630e443aa974f21022d420fdc5a3188a0e44062c50f18ed02e600d803d0b461b543b580b903f62ca46108c1d18161afc21d96a51216237449291cf24ea47545f685fd07d6258c87e92d50912088415880c5286a0c120fdc0b917ce02e458f85a30ced02e62d180b918de31441c887fd0ebe31ec0bf857b213644ec31888af13662b640fd84d58ca2481c26a855c915f05fcb1684b786122e9a05cc3910b4602e425b862716c225b466447e398c62cc4629843b09ce276225bc4b7169102e63aa83910fbe2ccc58b80b9165d1f7e65f908117351b666199081165518ee3aa8c4521022cb2287d74522024c7225bc96d194912d61d48df8895f0c2425b4491a182101201ec01b0b5a00f2125c7392db6505a0a4c3eb0d721d5c2fe84e9087615ec485890911ba249447a8491091212d44b1850f0a2a1b64257863b237e569c0a488310496031a3ddd6a5227625a498e41f783ee15ea26ec4dd0a051cfe4859225124a0ad487e43ad92e244cc39f403d80360eb42d187bb183a33b40bf8cb7087634141c88cff0d1a00f466847bb98da1eec6738c1719620e4431347bb8d1a1eec609913918011eee1c88c430c4e318a1d6c01b075a32649818c9318a21a342d18a2718f50eb600d83ad17e61d5464886b10fae25c489985a30e7f313c2bd8c78875b0eb439f8bee8cef448433b897122661eea39fcbe317ca486c39f90ee8f775a945f443ad8036168c1c88755075a31d4712871d8e7e1d045cb46af8e7e1d045d8467b89d205fc30f857a8cef2ffcb738c028a73247431f44b7824a58ea1d6c75502fe337c82d8bb681230e5c1c88b8a80372a0c000d3a3000202441d6801b0fd61d143ac879712fe090425b44f58b26079cac184731bca061c27a8edc896f1fac1db87590fd219dcb5a85b9263e0c3cb9d8187037e0d3c93c95c8875b024400096350002170463280010122)) (q (ReplayFast.packedGroup 6 0x4942604513acaa5d046274399872e0e6456e42ef89ba144c17741e78e8e079a289c4dd0af6144c33bc6270ce30e5c5cc45138a2613722bdd6d50d5e4a32158c3eb0561137600d84dd0af513f690d974519d1137626e9709003513761c6801b0b46318c26e85a31736486cb92897089bb13741d294431889134617b86c709a10c561c6801b09fa0c543388c99074a31b462784e9243610ec4b8913322c215d218ac01b071a19c418a4675870a43da18ac4fd04a232646368c4f09d2486c21d83148ce3006c1c684fd0ce20e5c5ca8ba707da2e62338c01b071a13f431dc63b05df31445d382ef18dd18ee3138513972a238c62144fd89fa168c63c85a31736318c63d8c4515ee511c83544fd89fa144c2bdc5a318f1144e1cb85a3173513f612884fd2b6631e2280c6cd2b5913f62d1851318f6168c28084fd12e2204498e92b517a114063fe85a30a02157695a8a05179d144e2d18c448a03257c82a84fda436318a26ec7af18891356a43820f050a422c16844c18a7602ca25bcbc907262c2216bc6cd05ad124e09280b289072fbc5f489e117c106765f78bf117ca140c0ce8972871b006c2d5801682fb2cbc65f8b9682f757bca39937882f32e6c65f8b32807b2e6c65f8c7301722cca00bc01b0b5a005c00d8179007a302c6148c1d182213942d18c2123d62424461817b185655840928b9082f7473c1e99297172100f600b803d003605ec0be8be5071a30048d18c18871b006c01e801702f205ec0be8be52daa301460387fb09061a6c2738bf7241a24240cec74914ed05f60ce817d09260e345f244838b1e49921c6c4e50b46307c39d853b243625cc46188eb09fa09ceb3e877082f709cc5f3883d09065b2c5f14179802e2fd400d803d002e05e41c6817b1802303460c84dd23d505ee24986b1224225c4899817b23d62f920bdc6b1224225c4899897311d623d446184e917fe301c39d853b29ee499c87489432572525c8ce8411078618e40bd8e8a890710ec21c8bf6871b005c00d82738b462fa20bec5a3180505e641e817918162ff460e8c110b4630848f5890b11a6237447d89dd07a609ca0bcc17d02f109ce1f59749246d05f6358883d02fa10ec9378c0d17f247ac3ad890a82fb05f40cec5a3182505f6358883d0ff2486c4ba88d302fa5ad435485a317f6446c574417d8b162fec21b875a82f31ac441e8c0117ee168c5248c0282931a44170824504e5005e00d85ad007a006c00b81490b4606740be935702f232dc6688d0319da2f2cb4588ab2b46049448488c3112a14043b6832882f34d5c26a81792d2631ec0bf95a3087619dc48488f5071a2f7c93383e507d6413c5ed438d8f5212bc64b417d802e05242d1819d02fa13046298c6302fe139cad1913b12ee0e34ba28bc6871b0c343a68c6a861b0e2418487430bed05f600b81490b4606740be8b97173605fc4a1830d121223d45d1926707ca0fac8278b9e82fb005c0a485a3033a1ea41c48309071a04943a1848318ea1a6c63b963b0bfa05f42ae8c72896b14ecb1d8d2f267a35ca241c75502fe1b2a1c6c3890eaa310462a867b18b90da6123967e833b1fe43a2883d033a0da465b8cd119da0e345e54369833a0da45e18bdd17762f4c363898b00e6568c1ce8bdb12163cac9874369833a4d64b49874506120da425a84b71a1a1b1c4c5839d05ee54921b4d3592d2633546568ce30af605fc21d86c7131601cc48583bf073a338446e83a70d72267a0cec19d06d22e643a28c4318c60e361c484e7096d0da60ce875509ca0da418686bb17422e6c4c595a30876534c1ce890b074e1c5a1b4c19d09ca1d141c4830d096e0e342fe8c7518e61b1c039419d98a62e5c1c4830918821aec3d48c5b18aa1b1c03992bf1cc231641d386650905052600b83690b4605240ce8cb719a2340c6768bcb0d6622ac0bf95a308761d3c43b8cfb07962c2a0ced35709aa05e45d386b30f520e2463d817f2b4610ec33b8877095e067458a44d59786339466a8cad09930e2445741498ff21d1441e9693029232dc6688ced17965a2c25b4149ad261d149ac84d5096a13244e78bd3175e052436b8bdb07962b92264c7452d264d6425a8c7b096f1d0c184817f096e568a25accb9177632740bf8e8706121d0c25a84c889ab33546568a3b02fe10ec2bd86b3029221dc67083cb16090da600b85a306d213542898c5318c6568c89d89770aef140c635451386d21ac42bb8cdf18ee52f40be839d0a261e2a2bbcc550af644ec4bb850318b9144e358858f19be15dc56f8ba90a262f422bbc1250aee593c28145778f523284587824711b2342c350855d8e924c32289c50321d6446a26ac0170b460da435884c119be3112260cca5176632cc0918cae86d31fe441e874506d2314c5cc8c6318621d0c1c4830902fe139caba84b79d0e12d63a585f686d30da41f3c39d212d0da61868369173626e40a483cb173d0da63a292ef070a0c241b4838d0ce217f4730817c871b1d0c27283090eaa1ea43c4436998aa27ac0a4882118b10c361fc8c41172a311488f8c42860b17f434241f78e8a13020ceca5502920f2c68e417d879631ca00bc5a3002e2cfc59686bb03ed005e2d1819d002e31841b4817d107a44741c28179060a325a0bcccb702f232e20becc6104925a4c61f8c7b02fe12dcab44179998e2eec3a888aa802f) (q (ReplayFast.packedGroup 6 0xeb461f843d2db2215a1d6c4e9213212a4136438d96062e9c1d28c9920d6257c8aa948d02ee05fc82c8bf486f307ec63785b718f613a41a58b03174e0e4c6498f3f187e10f41bc86a718c214dc99888ed11ce230c4409155122e5a3ca4685cd17ea065494e8149167d0de65818c930d222e9c1c985c5074a32644028a050e82144c4af845d22aa2fd4a4681772b5d0dce3a3865507c10d2e0fd81a906962fd45d38c6f0f520c241b986c50fee01cc646809106ef17f40668c6086e706a41a58bf5174e0c241c48c6f0f5607ec64985b718f613a40bf83bf198a52341d3893b1216243c469918d06d658b4332866d0ce62cfc06994132cce30fc16e84b908aa1b841e9863728210d862fb948c816302c47e043538e8211720a3c68b009a06440a38fdc849f093c0fc92c886972e9c0fd8c9918de0b5e95a896511864cc463041a984a221740d482510ce906ae1d98c9883531ebc12887b119322e9c6378c7b0e824adc61f89011926564c4af9155224605dca4641a789d21bc205fc6cb031602fc93240d589d2139c62940bf83f61b2c1c6801b0316168ca84834b070a163c3e587c9034e02fc0bb94a1294606a406a82d7225a15cc1b983771216243c89d86970156234c42f897708b606ac1e983532bfe36c422743538d2e02ac22c84a90d760d4c0928b1717324f2c1d68b9e86a71aec82687d685af174c1a941a982ee168c3d2836125be06a46178c2d172630c46198c3723d6139c35d8743024a1d549a9912d0bfa0fac48589090166251c46e892511ea14f418582b1075614520d4c1770b460b5c0d495ff241e5cea0d4c5731216234c89681a90d2e02ac3cc845a85af311457b8b9b18c6315463980ab024a473c1f592751b2d02fe365801b071a176405f40d5985e2e4c6188c3318761d0c092912d098102fe2c787cb0f9202fc8f19093026604c403c8025262e035416b437795b62bfc57a8af308861d0c260437398862e54626857b18810d4e57b8b9b18c631dc62a80ab024a14ec6cd41a995e22bd456b8afb0d760eb205fc0bf0052009ca7d41a78f921f2c2c785a32a120e141a9837302ee528421583790ae6243c42f8377039a06a40d38443015630bc0928b9288872b6c0928af286ef168c1c2858f08560ddc1a5442b974231d457e8c3916ca316a1bccc4515ee2e6c6198c55223602ac092885886ef1ac42ea93df06ee144462184ad18610dde62284ad18650dce2ec83532c2e478a1a9c131005a00aca7d434b98a22e9c6378b0324ca163c2c58c3f18f631849ac843901561a5cb528743024a452448580b31926234c29d93130f32325a0c5c01b0d96062c2eb878a8317006c2f2818a85af0ebc0e5418b8d0a006c1c686cb03f6168c3e387c50f820e143fc87fb2a121a1c1b9837706f2062c1a9842b06964eec5d682d686971f1c3e287c11b8a45ec0df87ad06961d3a215c6cb00361fec0bb870f0ff20bfc6e280a727765284a6f8531088638a4a558fbf085613f44ba8971110224b489981bf1eae382c55181d910ca1f8c36c44fdaaa615da215cc4509fa2bdc5998975110205221a9c373212642c4a3e874f0689062e365801b071a1a1c1b9950905ba062c1a9842a85af0b5c298442b85ba1f143e087f90ff607043b6418b8d0a07ec365801b0ff60e342d1868702ee1c3c35883730316061c3e387c50f821fe4a8487b10dae528c21594df0a6201eca55865d037e51f4369861088571fec0bb870f0d621b5c16e857506a217742f081bf038205d423d9589068a040436d842b21191c3e6348c751896241c90d45758ff21fecb8286b11f7a1b5c3a687d70bc225c423f9589226610d436d85750e1e1dca3f1c6b10d220524371861513464dca16bc2d705a2248c3ecca1d22111b6657891eb15e515ce89685728daf1b5c36c476d85a21d3e50e905c8d0f1a1400d838d0d96168c3e395090f620ebc8a7933522465c74aa186830d0e1d3c9dd9617171e072c0a395ea8e9f1fec17f87c70fb21db423cc74f0db1110e93a84790886431403e909c8fb33d5c78a81951ba51d3e35e874e8eb73d7c78d8e988d0b006c1c686cb03f6168c3e387c10ff21feca84875a8cbb01a403d807d0cba560c34295ea8f133a647af819f1bb11db63e387c50bc211fa3adc38518a228946378c7b1606324c64b843b0d6613a434883af229e452461f875b02ee061c1bc857512162204492892d2cc23234ac1918900622cfcaa5944a8eb72c0c64986910f4e1acc99a912305fe43cc1218d4904d11d3e38686d7ae0a0b8436b470d98d21c3463a474b869e0d24a5490b68e2f375c9d68f5a8e1b292461c46d9967e2ce45988b3313c22caa36bcb0315ea2924577467b962e2cc45998b2b09d219ea365c01b0b560bba35cd26f18f11abe01784028d0b084cae8467baa2e5c4a289c3a505fe43cc7e840cb992e31bc61f873909d20ebc18780cb132d137663488e317411346946974f1c7d0ece1cb8ba685df0bbc18ac5ad00350bbe1778c9905de13741c6851307660c5400d867b09a232d421d975d0d760b4c98782f7133e07fc31b88db21fe2ed44aa8cf889a313a41d984d108761aecb52890b11ba267cbae44d187665d7436a84d105a64c3c64d81ff0c6e48344859757198119ee1778c6d09ba0bbc1c685132daa330c358959d0a21144e17784dd1932144c636457b8e7a) (ReplayFast.packedGroup 6 0xeb4ac5827119222fcc63c96690a2d0e062db81a9000a1aac21e803b03f612143d88251253a42f41c082a998c60aa46344381911611443aa87d712e625dc4758813069615042e683ad070217221d6cb9b09a22e921c0c75508b61cf450d8a17164e322a1a5cc9509a231da0d4c03b0b6e06a46378149992e2e9c63d8bf50ea213a40bf96930c3e5232002c25f007607ec00285b70702052435485c506960e141d6830d98d230c4631830d09f90eb624183dd08aa0c243308c74829300142db8148870317140a486a907360d2e2c982a682930eb41df40cb8e9a0e6201ecc9718de31ec61f89b71925001601e803b03f617140028301192e2e9c6378bf5100e31843d48d75095d00f6128885d0f5e00ec63d80cb193100ee0fd834b007600f421585b702920e041ce8be718c62e644c5859102fe115c6364381873a262c1c08adb17362e245d28631227644921c0c07708f24ad43a08965251a0976461933118a905262db869d087a4a741c08149074a318c6368b3115ea1af434a915720b105263aa869d087a4a741c083a500ee097456d8ba502922c5a12ec45b167a097463c445b8eaa4ad43a0895f251a4154b1f8b32885700ec01e834b085616dc1a9838d18c62e645f38c6d1b4e05fc22bc70b20b510ae362843d0f561fdc4c58e5d23e90e361c68b9b17122e941c886610e224a321c6d58b08ad0d4e3629146807b00f42db803b087a0d2c0fd8c6918c62e641548af507260d4c1c686a7253a2f9c6ee80b918cd0e3657a8b99072617144e24353807a2e641a5803b18d216dc63181fb05522bd41c985c505fe2cc4170835305522bd45cc83930e8a1eac5cc8c53024a1d7cac7960486a720141d28fd085532e6421e86ab0552573494e8c6d17ce369c346835285532e6459882a918da54242158be685532cc435586b1173219c43468737102a2f9c4e187b104a242f20a4c6bd0ac100f601e81fb069616dc01d82a90d4e10f40a4929d071a31d45d08bef1312116a1c6c6b12aa60e345cd8cdf17110e364b988c312e24d3c9988be5198a31521bcc379071a2e6c5d08f03171105263aa814918ea2e84274928711ce4cc462d4149aaa625d44bb88811026117456d8b9b162e145c2608149032e12e2260c19509731734256c537172d1176aa98973118625d449688810d4e1d149988af307260ece5978af3135253bc32942a98b8a201403b83a504e231e4648851702ee0aa40bf95af17e50aa617f92191fa109c613884dd18e900f60fd834b0b6e00ec01e843d2b9a1d54a848379071a2e6c5d0875509d24a1c473843d2b9a1ac466f8b8904db4cc41bc403d807a0e141368ba522b2562a136c385072e0e448ac8b88807b07ec2e2880506961d542db803b05520e846b49413007a13a4943895f04da1cfc5f942a98d561d5421e87b104a24a7485e888b0fae25cc4b888c3102209b45d28275a662317a136c27109ba157201dc34b03f609d436285b700760ecc154869b0fee262c6318c3115ea4b7c1ce8c670d6e09b45988a1507c32874038426d81561a5c122892f095209b2154c3b30b6e0aa2136c69904d90aa615485c50b2e31b46318b9918622bd41d28741221e1a4c05583a708ba378c04b8be6876716dc2e283b313164df43de8c6318620e145f38b31087205fc45889d8876716dc16acc6d18c62e6461886710e821a4c914881508ba1af45f394b3166100ee0fd82750b6e171416a803a86d30da422d8b1c86d31d5435e908114922f8201ecbe90fbe2cca01dc1fb069616dc1d9807707c200ec03b803d1b922fcc580890f2cd20c241b4403d8eaa1d04a38928d0ac22fa435b803c807701dc1d285c50b2e00ec2568b9b16a62e4a01dc5c50b2e31e461e8dc9160202ac89d8de300760e9c04b44ad8eaa1d04a38928d0d2a30cc96580ab074e025c6f143b3869609d42db83b3095a12deac58b8907222e92256c3e108af115c23ccc7917e6116e184866088af1d5495a874112be4a3482a8be90fb605e41d380d323410ece12886750b6e0ecc1f0cb9b17262d4c5d243b3a96609443d8869f0b6e1b14891868902ee10d41d98b3d0d7a1ae21d9c7550e82416c33d8c330d7a1a4cb8b439997ce32fc59842a9873212da13ac34b03f616dc13a8c63186231a434786b1061a1f748b3917f0e2a1c4c633920d0172242c598892d0b3a0aa4b38430d92ea25c44f1897684eb0ecc3a285b7069607ec1ee8275061a4d3c22b8bef18ea2bf41f08c3888af0f749a787550d62554c22a848319be25d4123817918662204aa880d309720ee416e862d08ad0c363aa825f08aa2fbc63a898f09d2250c1868c5a88ab1d543589553090625d44bb8cbf19be24b440989fb13fe30cca169671097208ac2e485cf0a7e150c0e8924e84eb0d2c1d985b707ba1d14a84844f18ea2bf461c921d0d2e02ac48588d311024c4c1e982751672285450e95da84eb0e4c122851d04e9113e0fd86b12aa625d44b88881125a44cca3186910726110c30a96710c6e30cc937867314a609ba221c2dd220e11e2215c38921e90f861848ebe876716dc1a583b3077f318c6368c3118d225749149166876716dc1a583ad87ba36a4aa9897122662044ac98dc8871b1d5409293310e86239c844905517de412c59c437982fa2f921a5c5b7069631bc5818c7b06f21b141c687450d361fdc4c58073073a)))) (q (q (ReplayFast.packedGroup 6 0x23bc84483e520aa245c62587d70fb607ec2e691d50cce1af40e78c4d126a12bc18583aa83170c5405fc18b007a02fc84b403d84b62e6412d803d17490bbe2588904807b0014177831904b600f45cf875707d60c3c5cd84ad24a500f600282ef0632096c01e85b917365a9448588dd08761d84364834b174649545cb434b937e1b0c3238ba12bbe1acc25896508633001412d8b94861b461c92d89530cc65a320bfc17f2d464654b16425b800a00f412d8c4318da0e5c1868c6b263a257c8aa830f18c63884b51817717ce0edc40f430d84b631b400282ef13ee27cc4fc803d18861dac1878c63061a1b0c634430d872e1d04359868d09625b0cad2867928a6258420e822b03a2073c98440ab8a6e02aa179c249253d096e186800505de0bcc01e85b918f25a9412d8908861f16e401e430d85e6001417792b512be4554b52896511864cc4b86803c85e70014627800505de4ad44b288c32662310201ec03d173200f41798ba485af43a416b94f685e700f400282ef174e2e5490d897312ee230c40982f317420c345d187390a82143c5cb85cd03424cba186d1cf172e1c74b7542f3927a2e5a16bc22d29d90b569639330855312ac468908484eb030c9014273865217242e7923f0a8a456a12ec3a905e659e20d5d43f0dc50606aa98977102625d449688dd11a61aec282942d11f62774901916320be421420b8049045603742a1924e81970fac0a440ab83024cc201ec03d000a0bbc05583a12b1617140654149a6624b04847403d800a0bbc055803d029206ac0fd897312e2230c4089331256a317a0fdd17f243631220d5c149012232645fa8c8d0f460c241bb403d8156562c01e800505de06ac6218c6f18da1aec90493bf18d218dc25894528357001401e82ef03f606ac627921b12e6096e4618274835748240d541fb800a0bbc16b8c98815700f412b80052b6602aa0d5c741256a2d3c4af8111189502ae05581fb0356313cb6a8c7883571d0495a928d12be044462240ab815631ea0a4cc6f18da319cb6d92b4815706ac31d8c98807b001417780ab029231bc5988be7075200f20a4c25b02924ad212dcc99167a1bfc5f9414992ca257c46190552662052463040ab800a0c3c1d7899502ee063c05581fb988631bc636867718c502ae055948d227625a44bb92b5189e486c64c41498eaa486c3eb86bd165902ae63d845b18f100162e08004807b31b45f3939d166100ee274830902fe0d82002c03b03f616dc240800518a631bc6318c6b1732139c3a181250e9a4a1c8d54005807607ec01e85b70156120422886d5090a096c3aa8005137a2e6c5d189b9172e13a4b55873b250e244c8a89220800b07ec12d8755007600f405584510daa121400284e9250e239c48989512662120462e89eb13de173413985c8800b07ec12d87550f4a00f405584c508a200ec00285b702921b542e2848515ee27ec4ff8c770726150439e825d060231546ae900b09ca4cc494c88ef122e25648a8425d8eaa10f434d839d253a2ccc35e87d704ba25ca12dc03d0156131422881fb007600142db86d50b8a12145818c97174e288c50f8c7b07261d442a0873d0f4e13a412d830118c2357480596ab2532276c983425b807a02ac0fd803b000a16dc0a487ab120231ec5d38c97087a0e741b896d904b631843a885c52d5645148cd8b69026a18dc1a8834528fa391c1e340ab83f600ec2db80ab1862318c5cc843904db31ac39e84810926314a055c1fb0076001401e85b702921b143d5869b015609b2139c73d13b502ae3aa85c5060212042c995c51bf602ac2749287122617340ca819f1e6e528c75e40ab95ee02ac619426d9606325c5d38c6f187e31ec05587510a821cf490e86971216242446988eb04e64c4a0ced34f089a2e220a4c5c5074a01dc065c803019500f601d81fb0b8a201c2db8301090235dc6ba8149007a318c6358c691732314c06a874d09fa05ee94c8972807b052401d81fb02f61714403803d09020c04353843d0b6e0014136929d073a032c226819c84db1d5417f8fe5035213a494388e712262544b3d933118ba316c39e8b8283535c1463a4149807607ec2e2880702f600f418084811aea35dc353843d0b6e00145818c93192e2e9c637935718c231ec1c986910ea205249ac96ab019a049494c929d0eea02cc43f90f3063219cc137403d8b6e00ec0fd803d061a16dc0fd803b007a05ec2e28807000a0f740d4839d269e032a0d4c44f08862bf461c870d18ea0e4c90e866d110905ee01d81fb0b8a201c00283a500ee032e2e2830109024052002c17b0f5606a400286c5007607ec154843d2826444c2db80cb087a1b1488987ab28261d540bc82d50f56504c21e86c522261d540bc84e9250e239c136417982f22fa2154c17b0352001401d95090b6e0aa46188be718c631ac5cc843906120e240bf874d11524b8c96742a98552034c1dc91a085530aa45cd82d59712182c58b42a985522ccc58e838906d10aa63aa86bd197e2f845248be884e3230c998417b8352001401d81fb0b8a200c0bd91f505ee16dc1a9838d019731ac0658b9882f7001401d81fb0b8a200c26681a90d3e1b142db859705aa35ec1a595110a8241142af817a800b001421e82712b9a16dc0d4803b03f6171440382a90eaa0de41c0d18303864d02138c3810b6e06a4002803b0552) (q (ReplayFast.packedGroup 6 0x33141dc8c63014e2bd41ce9085048e30c41b5817720e5029eb0391a104ea30c200bc03b007a00140538c63188631a40558c6b017e000400b87f9107a519c06a8c3122922bd205fc03d007602ac635874518d2001462180a718c62e643d585c5017e1fac3ac8d1b129e2cc40658af505fe0db41708c310d4e2dec91a958f09ea0e72065d30125de2f9c1c2830902fd02fe00280a70b8a170a055c0ab000216b405f80ab8ed6001401d8c43014e318c21d826d1731029e2dc803b18a602ac0028c4318d200f40538c6b0e8a31bc065960f07920e1425886b313e62e644fb8be7073a0c2412e8b31215e319c8bf897512e625dc4928895102609ca065c0ab007631a463780051732314c0928c4309621acc05385c5007a135c06681110f8e032c99e8eba822300ec5cc8c53024a02ac01e8c6b0e8a1eac088838907262f9c57a818f092a09441d393332692065c7324111a68e3a82066ceb9294e528c09881331f123ccc01280790176565a065c5c509ae40ec81f8ebb0afa529c09881331e6a3e340128079032a02ec6d240ab8b460002053c76b007600146218c69090228bc2dc8c6e812340dc81d403b8316033401e803b0122029c5cd843b2d4a242c8aa88dd122602ac3f58759129e2c5c35f80cb174212c424483eb2dbe2e7a055cba302fa58d45d040918076062c066803d0f56001405380ab0e8a1fac3ac894f01221a9c5bd838502220edc98091f12b1e0524b52890b1212220449688c326620ecc62d414985fe31d462a81a9059214dc0928e8e82231d643f5894f0e8a032c08896a51212243c461918d26622cbc1798be482231d645f48c7518aa0b24998879b11e20d4444c832881231d643f587450b8a04441db930123e21fa48c98ddb0d5a0244274843b2d4a2df40a441118eb21fac4a787450b8a032c6ed81112d4a242c49281ab0a6a1e5c31b89632dbe06020d5d6a522aa244c487918d1216234c21d96010b9606048c983a7038618145f08bef0d1e116416481951e7106065f68c37166e0e24184885a82231d645f48c7518662ccc3d482c904921e5c46c864718e5032e3f591d28157029c01d818b019a00f49ad81810ea204441db80cb01565a94655915518b6244c0bec4b12cc902ae63a8c55096202aa065d2c5019632ac92983eb18b1032e63980cb18a904469ad81810ec60ef449b8111096202ac0be418198ba32ac63b417d98aa13245f24149986e2bec2559098822331d45f784c9191d029e2dc803b819a00ec5d386bb014e5d045cd40a7814e00ec5d380cd031600f45cb87550a6e03145d0861300e616345cf8b9307d644fc91640c5896241ea053c18b019a00ec5d38ba30d765d144b988c311ea23ac5d38ba3137a26e45cb873b28de499cb7481cf03a2102c16b40738fee1b04039409198662bdc4ab8c72807703340c585c5007a001404880a7060212040888c6118ba2f9406287550e7a0e2401d8c5482234cc4473905502221d54ba2965902922fc41d483e507d62cec8278c88822304943d58bf5192e1ea418483892c7612d42fe8d5d1a5a32343e4871e818b12042e2830118c231745f287552e8a28fc39e838902fa25d44b98c2f124a23ac35384410b1a1dc431b93bf092231641f59661200a582c62d40a78122062c06680a7018a14dc9988cab11ce044463d40c598c231540628be4814f00f40c580cd014e4cc4473905503021634309921b015612c46494181a662239c82a921b2662230c48b96c7187d029e0c0803d0122062c0668c6117ca1d5465f80a70b1a184c62d921b12ee204cb2d40a797ca062c066875502fa029c01e4181807a1d14048818b019a001429b82fb18c21d5435d817d197e029c2c6960f0c260e746d58dbb243642bc4ba8c5911ba249449683eb27fe43f4247866303fe030c1dc81aa814f1714617818118b6262c3de839c8123062c06685c5007a001404885c326961504a84830f243628fc4b98271185d02460c580cd01225a94484913b118625dc998921b18c10246066818b0122325c16a8c5c8123062c066803d000a029c0488c7b18aa1d543a18125029242241f283eb18ea475463940918e8a0aa434d87f726fa4b7c918809104b64cc40a488ed07d6234c57d9085186d0aa60c782a908821634b07933927de584417f830b1926316c16ac2d524350c2e220858d2c1e4fbcb08818f267212c405589f115e62cbc6e882e10af10aa62e28ddb06160aa2187cc61187e2c0c998926321090aa60558c2f05522bca185c495074e02ac6308d8d18b5029e3a285350a6e318462a80a70fee4df41c7923104b72bcc62c8957185d029e0c786bb0a6e36ac6dd955312ea234c440892d014e30bc35384410b1a583c99c838527de58441d940a7886e4214347967108b22bcc16e80a70d520e6cb7741fb9d7a3e3c0cf8dfa819b062c002830f188a1e9c12d8c4d0a822e5439e875103f6171401e87ab18820c041859331024a2f8c47380b3076e4554337948d019a05dc183837d0ec64bc498f87c12b1e27b2187c5b903f50c2e5ca830907f21ea462685410b8a1eac6208301024a12d42578d2d1aba1f243b1958e84b707ec0028b95031600f42dc8c450fd6364462087432662049447380b322aa44b4a46968f246a05dc98f8be283f700140c58b9518a21d543d28d91188213943a19331024a05248a288e71186) (ReplayFast.packedGroup 6 0x63c2d388070eba20143df87ab2b1e04820e8cf011c323d944138f66824300142d381210b2505fe13a81759fd62e82090c0050296063c2d388050f56201c2de81750f0a072c239846727764ecc9fd81210f5905d60028009031e169c2de81cd00a32e9c5ca8b9b174200f45ce4009800a063c2d388070eba20143df87ab2b1e01441d7800882431e4491b4009800a169c2c9818f100e20143d587bf0eba563c02881bb03861e1423785bd02fe0022080cbe518aa3104630843b06cd00260c780050b4e20143e388070f561efc3ae958f00a2070c0dd85930f0a119c237847303921f0c2de83b9023a048400482ff21f603dc160818b03de0832004c1bb038607440e38aa3000a0ee40e4875d0ed616f42d3818f0a1238a408081ef016e08fc399833f1c120034a9c8009056605d414a42b3a6ca47f418f423f9ab21cd4027921303c625ba080c1bb0386071c002875d02020c44add40098012104c4dd8fb88203074400285a70a1243346ac8101143a0c8c1dd81931e1904860e181bb038e072400285bd0b4e14243c9879106b60cdc1ae81010a4e048409281931e3e54e462084871c21083611f8d590da60c441064051800a08cc02842a998fa32146238c7118ae1d4c89a84e7292d0836a71801282eb05d436987a10f1e004a0bac75d0f3a05d4a8e8532841708ac7398e191b7a3dac76782af2a6a107425f417f871209d45f18bef09622faa06ad53901a904067508e5f1ca23a8c73980a58b8e4902028c0050b4e164c0c788070eba20143df87c30f8e1eac2de814b014a013488183451b0a1ccc189912f02fe06c40e081472bc6028404a8051269e0e244538f8117ca2f8c5f482c514320af429a8caa80a30d1402688070eba20143df87c30f8e083410588e5058a014451089410f1e156404281011b3d083640287c71b261c5c5518807068a01343ae876b0f7e1b4c30c820d03fa18ac3ce8d9f1c1625042ac822d010a035c08093c1105238d2080c0d71c16364c38b8aa30ed629a43f081011b9a47f42348e6d1382067c88a417f814a013400285a70b26063c403814b1b0a440c189912f068a20143d585bd02fe072c3c293bb27f64eca0bfc0050b7a169c0c781cd02fe0e245f18bf517de2fa401e8bea82ff06e400285a727a61894052804d0b26063c403814b1b0a440c189912f0e6611443ae876b100a1efc3e187c70f5616f4284817f054a239415493c529ea11cc2378a21029a56ec200861704be0f0495882b32c423f24773822911350ace1708e271e223f1476d8fd505650b8607582e1045236d2170cf191fda3b84717898f248212c416c42b3ac322b22154c345009a361c7ee958324fe0b14534417f8c4a0d14403875d14324f1c0fe879d2ed24f140bf41fd8f1e18a4510417f82fe23a4114876b0f3a1e84705862f1c6a29a46e6898313823a1436d826715f9029600285a70b26063c403875d100a1efc3e187c70b7a1e4c3c8835b06ba029415481fd144201449df82b280a3014434587ab05ae025483c42d78d16100421090dd08ed0ace0c780050b4e201c3c985bd100a1f1c3e187bf0b2602943c8835b06ba0aa40fe8a2100a21a2c3d582b3012a0644a1591968567063c00285a7100a1f1c3e187bf0b2602945b385bd100e1e4c3c8835b06ba0aa40a5875d0f56142408d8581056507f6b5e818f000a169c403835d06b61e443c9814b0eba20143d585bd0a121cccbc8912b24260d3caf1809516ce0acc16281fc8567578c68082b3269e0e245348be317ea2fbc5f493c1007a12c487642b39a020acc9e0812105aa171c13942d59d46067c6f041219ce6049409042b3ad7a07f645381fd218d0aa60a587ab0396550c3c293bb08e611bc04993692766119c21993fb07ea465a052c18f000a169c403835d06b61e443c9814b0eba20143d585bd019a4f4c0d881b927ae53d408e80a514425cdc39a912f2552437488495ed03de49ea052c75d0e66149c1a780a5041e361c90940a58eba0aa490994e122a60292154c1e3218d003670c8ecb1e9600347a7427584ea065c0d08e6484eb3c140cd8e7884e73a840cf8dde824339cc7658f6b1f1604844e34271aeee3202136c7d51d921c9c12dc09506f60642123cddb1c19090e20c881c83a33c6474a81931eb5073e1d08191012a3b220d5c4190aa106a621084de831f16fc002418b81ee5e2ca0241818b2a55ac6f181991e4904b6a55909302d604b43a5411182223ca20b4c169249105fe7468dcb03323c420bec23b0d4649420a4c3a1074a2654b8e831725150446b368ea881ab3e243e38f68819f202481f40cd80d25db2065c071050a549205fc6c725b20bdc34d86130fee1492055c06d00d60d7c02640a78d4e269201ec4b10b9e245448991330c4500ee5ad90a8802f1d5c1cf40058316005c01e96350b8a005c01d803d000a310c63780a718d6184c03987f718ce1d4c0559467017e30c42c68c532c62318a05fcaf50ea61e9435d84370956421434b88cf20aa235cac2910b091a090c15983a701862cc436383e105b502ae0398c670ea6262c1c287f70c262e6434d8be7073a266c59886c705ee4b64382845f019d029e01d8c6f000a310c01e876b0e9a029c62984812c6228fc631934b1861029e01d8c6f000a310cba2897120ca25d446e88d30e9a1aec5cc8017007a2f9c1cc83890612))) (q (ReplayFast.packedGroup 6 0x16602c820d04ea466202ccf4f00b239ca04dc7b129b5016601a919880a31da411995e2807f0bc48cc888d081a104c778884912963aba01dce530565002600485b30009004e14182970d11002600994a7000a16f418b818f062a20143a28009007e5cc40098d450d4e4cb401d80050466067402c824700a101660d88012807f00142de801303760c5400993d31fee0014119839d031e20143e28317019a052c00481b1023a00fcb09894900b25404a4281f9200500fe08e88050f8a01d43a2875d068a36141a496c50e6607f429990dd0c2e00fc1488059848e363a01fc47b225e0452009c005007e0c5400985bd009736dc0994013862a0164004818f000a1f94185803f001201643f680f90fca0c540c780050026012c17d93bb0126547c1418297052211848d388070eba0c84bb28fb50e66484c9fd81ea80270c5401f800900b21fb43f2818f000a16f4403875d100a1f143a291a701f2135c8dc81a908c21e740a581cb07720ccc009882480b300fc004818f000a0c5440288070f561d143ae80591a8a0cfc3538ec916b6492202cd4a3000a063c18a880700ea20143e2875d0f5600fc00482e1061e021c04d80951a8e0bcc2de80050a12135ca6a80d701fe070c6e2920103f6291c4e9897b02760abcb4a403f8012063c002831500b200fc3f28805100e1eac3a2875d2b1d00fe02c803f062a00240c78005100a201c6a2833f0f561d143ae86a91d92412492442438e6613bc12d4059807e0c540c78005100a1eac3e088070eba01d402c82430653563c3c24243800a0c540c788070eba20143e087ab2b1e001401f818f062a201c00488050f821d7403a80592b121f142de8233061e536412340598516249c6d696ae807f002401f805903573b24a51959a80b3001418b875d00b20c540c791a7100a1d14ac74059862a063c002830b007e002418a8317000a1dac6e295890fda14240fd80590f22423411586db18fe171c0e081bf13d239f47038ecf13a637cc9504059ab1207ec20c8dc50fda360c3c48161045201642e381c1037e27a470390e080b30014284958903f610640b087ed1b0606ac47e88f900b239f442281bd1296274a0a2cc81028a28cc51a8242807f0c540c78009007e1e2c402403f862a063c002803f061701d4403403f862a063c00291a7100a201c3a2875d2b1e063c18a880706520024185879129ca503c00285091c9e31fc1a988e11cfa3e3c115815b063e071c0e2803e863f0d2c0228ed0807f3aaca0783531f1e39f40ad81cb0a5e00fa185c3290012063c18a88070ed60c2c4024319878a4252185d4e50eb608a40b0940f000a142418c8353061607240e38e0706950c2ea72875b04520c7c9dd81c505220c2a1a5ce7d1f1e3b4401a92a1108a362218cc75b02c25394a0780eb024a4eec12f933905220724a72875b04523aac6428b9d17d6373c1d4888e824b08a40b080eb000a142402c8c5714062e7418c812508323af201fd40f1c7a00fa18fceab29ca1d6c114940f01d6058428481cb0a5e38f418f834b007f2c8c157803f06a7171c75e81931e6d00fe7c18e7d1f1e00fc01a950c8697058402c8a3d11fa00d475e4329862a00240c78329067f20146a286a90d4e5282194c005062e1d7404a8315031e2014119830e863f106420690308633076443288fd2e16206a02cc1611c523d7c73e8f891eae3e3c70e8229006a106402c4317862a063c40343158b4e0012187c7c11c560e72001c04510c22194422800310350c2e7688dcf1ebe4d9c73e42b39d9e37a40aa8e4c852b0acc14a9039082e409a02cc04300b109d601a80391ced08361068efe83a309d40e842d585aa3e1c20a8f7885ab10642098f7a8567106415941618b4a058416a419983323daa17dc49b03510bce0a5800485c308cc00242d59eba05640ae8e7a8567104c20d902a852b105420e902884e7156c2ac808484e3191c307423f84660e82105cb9d07122faa0e8d5391ed10666b0d8f228027004c369403d84e206640e884b10b9e2454489913320aa082c8f5803d1785082e5e9850317a107465ee8c8f17822edca37419984e22eec5dc8bb1176e5be4a10417f81e642aa0bac20b0456394c16a841d22da212c09d8e51033e368a090c14b039501467908ea10332377a004c121294600142d38593024200142d38009031e20143df87c30f8e05fc028845f177a063c00285a7100a1eac40385bd046607440508b890d1211342758a6880a305fc0c780050b4e201409080090f7e201c11f818f000a169c2de805102ea43b20bfc18f000a169c40287c7024200243df87c302fe117c0c780050b4e20140bb88070eba1eac2de82332bc62e9c5ca8b9b17422e5c5c486ad23d610ec27389d91bba21dc58b8b9f24ee2b6a0bfc18f000a169c402880702fe08fe04a81d18eba1eac119957282ff00142d385bd02fe05d4139417f800a16f42d3818f00a1048600285a70242164a06ac27501a9048609081bb001200140c785a7100e1d7440287bf0f8e1eac2de958f0f0a11cc237817f03a108360cd8e6e83a3063c00285a7100e20143d5875d2b1e06ec0c780050b4e20143c281c703921eac2de83b903a205d4a9c41d18a1239cc7808e191d963da47b281d1006a041c06f814f082643ec10c8a4283a338a42848e731d963da40e8814f0a5a0cfc0064121800a) (q (ReplayFast.packedGroup 6 0x5504145811529061f9208ac00d01ee002437986ed02320266bad800480d700143b481c30376026408a959b0fda04b48d3806a822b06ec04c80050ed2070cbad87ab0f7e0ca204cc00d038e0ee400282330392070c0dd85bd0b4e16cc00486f30df21bf4376818f0a1203dc092812d0f561fdcb8d8837013254443f2825f050e54fc0b0845102664cf4098814d020605141508114828b0a5410588e116463e940218015802a036c06f8f88802b051440b8a4310d622ec76a80151de5051601c80371f5504b60028233038e070c00681bb0b4e002437e8509096e0e843f2933d05423c94775900d2482404a092c0f72eb604663d5810d83165442006c0050b66003201fc1e92ba9004e31492d6801b00141198769029600242d38013036206e40dd800d234e0e741d080cd0c4a1a7c8d087f70f8205a4b95811d2206286439983110d8200fc08690030232538caf0935c822b2614640410d8d821a7c13f900f270d00fe07a8283201e5442006c013037606e40d880050b4e08cc004803f001a0d44b9587f7096e0602006c00d001200148818727021a002436a800d000a1da4881872702961cc40b4814506260c441a28233031e0bb434f91a11ede046489e94e31af100fe00981bb000a169c006800901ea4f5c8818727007e043634d87d4807f004c00281bb0b4e03d49eb910302960c441a28009037204340c780f527ae200c9e286492b55004e00282330ed2052c006800903321eac34d87f7002607040e1868b2d7a00fc0d587c1073a0c3c02c91a101460284236847f227a0d14a5483e3052500fe00282330ed2003404a830f0f15004e00481990f5600142de85a70ed2052c006818f0026072c01f87ed2b3601ae3e0958e807f1fdc05587ab0ed2547c9dd809327660934363825b041e4b6408a96bb08ea482c8978dc3025a0472009c1990f5600143b4800d039e1f04009958f0fd9004e0cc8005046600240e7839d04be1f040e487f70d361eac0a5800d05220a0cb2594e5022a38a4a07801329520ccc19783370a5a43340f584ed007600fc3729519013201ac909403f800a052c70480090daa1424111855326ca00fa009c005001206640e78233073a0a0c00981158d361eac0924013801a00140c780090296169c2de81990f5607240e787c104660e74b2594e50eb608a4551829104be0e141dc869b0daa1424714940f03f61b9404c801302c24d9408a87a11c1600fa0fdc0050332073c119839d0522442208ac00d281e53943ad8229000a052c5518233031e142418f811506a626120e7c199001a1e2a0ccc0050b4e08cc3b4800d031e12dc1d088030332070ca5181cf004a051c6b0877c83331dac0028233074212dc0a5800d0a121f947928f6d1f9a3bac0a89047026621340b588a31fde08a41ac4191a2ea3ff20bac133026201e4ab1416188ca54da0a2d72f1fde3f3471b8de304520dba092c6eb01f2132a08ac75b007653940028509281e0c7c1a98124821b4684948919e81ab1dbca9740598d820142027c68b267a42d408690b1144202040c8834508020284864400d800a16cc00680090b321fec2c940238f7e0142006c0050b4e00340048023000a1b9434e876904660cec3d585b30f7e578a006c0050b4e00140a5800d27a600240028023009e51243fb82cb0f7e1eaca3480cd0dee1b9434e80590ed216f40dd83490e66403c2998319068d0166a348174809f008c0068625000a0024372847328921eac3df81fd28090036006800528921eac3df964b0f0900360048023000a00340a5847308ce1b9434e94490f561efc02792d907721d92027c769009e1a2404c958f03d2047496b9213006218a41e8400d800a052c004800d0772096a006c0090d3a008c37281150f5600143df80990ed216f49d9800d2b4218d41fd938b0a59003600280090d3a008c37281150fee382437b8e290b7a1f1c3df87690f56563c06a809908ce1a2411984730b66114436a818f0a1207f403d8219048208ec957909d1aca0584195825f060e01640cc800d0b8e051202cc1611c5207ec12191a505d61afc02c424385aa104c0cb81a11cc507f61408a2a822b5124002402383fa17c431280230012001412184690229090e34e87030d8e1b0410b81e3221251220fec0050b4e002413a81fd000a063c00480230486200c3e3829708d248da14bcd170fb109d600285a70566008c0029449009e1eac3df8785026200b401284ef20f1090e23981158b660a5a011c0050296008c00484d30bda04549eb817583760d1208ac0230bda002408a817503fb1fdc19d4175804611a42f6818f246e200a08ac009004617b400281150fee512208ac0090046133c23785ed000a47441e3818f10061e14098933d005a13bc08a4023804617c40048005037651243fb972b0689008e00480050b4e07f40e081c31c52008c19d94a30fee1f1c68b8d9f04662d9c3f08e09000a14240ce8d93068a49640ba402383fa070c00285a70b66002434e87030cfa16543e387bf048608cc04a80050b6619fcabe868b004641e20fec0050b4e16cc004869d0e0619fc15981fd0f0a16520fec5950f7e592a02cc2a900b209d40fe42b3800a16cc2d38473052f48dc2ca427580b246642e3819700723cba12dc2d105a64eea106c769143107f62e381971e2507ee106957f032e396a08ac4011441) (ReplayFast.packedGroup 6 0x243cb90a723c608cc2d385b30a124da404e91f88163040400287690466016404c87450012169c354950500ea1e5c32c85b303ee16f42c980bf070a00341ae835b0a12478c2858473016e11bc8fc90a723e6027604e80b113be272c51b8e8714890406002823300b202642de85a70b66003400494a92956496408a84df23c64e3c8f98593020211cc14887c925450456002823300b202642d385b3001204548f1938f0522164c3e484731455045600285a7001a496411980590b6600242d487e50b2611bc0e881018ef6082c0588f9e813300241d0814c80b3520c006404f9742323c6498c7517de048c62d404b8c963dfa01ec19d022100360028009013208cc1f38099001200142d985a7007a00340dd91030e4e1aa43e68625036e0c4c188873327a606e40d885bd2bc2164c51081ef29c6083486e91a10d4900f63ae87450f3601d45c287d0801b00f400285bd0b4e02640048233001a1a6c35486a727920e740ce82472021003601e8005001a070c505823122061ccc3938769046616cc0a380a1014602540a585bd0b4e02643d580091a8e0b14027820d00b2432498c93c1144257dc23e824727bd003604c8009000a1da401e800d23c61eac9bc802b00961eea015c02b2cae3c2a015c197034636e2006c00504661da40a585bd0b4e16cc2df8099001203dc035828b0d524bbc13e82870fa61c9c00685932206356434082c708de0e9c0e482c1046225f402986e9042e00ac098816115461dec19581d1041609ec116841b022a0404b498bf4822b0fe45f1410189664384a76874d020258c40bc406b873a06740ba877a807b001411980050ed2052c04c8191073a1aa412f803d0b7a169c2d985bf0f560024284806b038607040a39103141635fc05180a10e660a74117804f1d5a37c40b48aa30452045415282e9111a212408c813b1da504561068bb52192288402f809f8942324a035c0050ed202640c8803d0f5600249bc91e300971f24ac7403d800a08cc0c880050b6600f40e18d9c807b06441ce829104be00142d385b30012012c9c794dd022a5d4c8f9814b154603ac0048145045200142de85a70b6616fc284806b10ca2234178803d00be02c404f41158012012c0a294dd032202641ce828305221aa412f80050f56142436a814902962a8c114806b111a4814a1b82f080d7227c424835502760452025c09903220e7435480050b7a169c3d5800900d64cf451094f90332002400285bd0132169c0258769267a424c08f87ab0a12563c3e48efb1e7a32a45259241207d06660cd80f908420664155419b8e0e1c1421281998d8210020c8c0990012425a0c7c7691fb90266002823f000a02641198009096e40620c5c993002506062ca8a5c82c305840a281692d6e3fca0b4c4bb1ec105867b081a11d39053625b877a8293547c8fa829b10d905165bf8f6082672ef4092412da3d2066c785412591aa4b0c6e381a51d0100f67b08e811e9200f2090c1971cd504667ec945a822b395c1918ed682273b0c79e819b203104360a98a428047008c7f040b18b8e591c79c409f9b82076204ecf0b1b16387a035c7250e5e1cacac740239fb638b47eb88271e2d00560fa80b11d2500363d580f702190026004800d0de61bb400285b3002a008c03581b1013a3b248d3876904660e846a3830e813b528c035c0050466001400685a7002a008c04e87ed031e002437c806b21b2027c089839d050a442204fc023002a027400680050b4e1fb486c806b0012063c04f87f70259027e00285a7002a008c04e87ed001a002486c81b728da01ac092409d8046005403580050b7a169c004800d0df2063c84994b72b36072c04e954d02d6044a04ec09d234e1bcc37687c1013e0e741c1872d2b1d027e17b809e8227200c1d080752b562652011c0050b66002400686f30dda044c04c87ab0045044e00680050b4e044c86c80090b660054a41806b0dda550c2d4878502924e42089c0050b4e16cc004800d0de61bb42ca87ab0f7e01440028009001a16cc2d385950f7e1eac00a806b0de61bb408a878501f606dc31280cd02260bf42c9876922060d1415d900e822700142d3800d0012005437c85b30b2a04543c28625036e06e43e3806b25ba164c0f787692206286408e831129c6044a08ac0050b4e0034a5b9093000a002400685b30b4e16543e387ab002a01ac2de86f30dda072c1ca92dd013d005603580050b7a169c2d98009001a1bcc37c86fd0dda063c28480f70232045411e814b27ae072c5d696b7273642c412f827d23420a1c22881212a6604cc3d587f704da45e487384750206061c0a68295032234041508b23008605141138014828b3a240d08f468267169c5d6828700e2200a090c5950f56062a08ac00d00121bcc37681210f565c6c00285a7022a048400487f700d6063c096cded22e1048609080050b4e00340db946d00d60024092c6f9031e04b44014121822a0034002806b024a04845d696b71bda5cc2090c009001a00142de811900d60482092c1150012003400285bd023203dc03585a70df2063c4018125037e2eb417c812d009a09ca096d5ab28c10496004800d0de61be437680051ade072c39190932e361f9208cd25f276501ae0068009000a06ec0e1823300d6046409283a10132566a092c7f726da1e1208cc00d00d60ee40e181bb01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c01b804703da35340468fd7082e45b4425937121623c5a139c0e11f6e0224a81883110ea5062136c1ed0c49038e0f68d4d01c600847f3425d88a2164a12dd0931d25091e2178e9e848708b4a19423f81c2036c6ea93271c5907b611f81ed1fc908fe7f385350131088e041821907fe0f04934420fa9ae49d471694bb090a4daa106d53d1fad082e2e294e683fb547c71641fb893249d20fbd39910c107d620c840d08263f947ed8fd7094a146c93a41ed8ba63f9a0f5cd4d01f211acb994021917a5d8c9ee802b0d3e00820f4c005130d079e54581d9871629920e8c3a9151902be044804301c200cc0579450839f0abc08041ab8aaa0b220d3c49910550696868924a834716fc00d41a18a6e06620cdc7eb28cd066689d881311ee52342e685c9164a45aa0cbc84b055e20cca684191838e464a0c0c43b034d05160a28ac10ea22b520bcc1ed1c6105a654681811501051e2e98098826b1a7c85f4099826a02642c58005150104d62d680050132163c0a381910b4e065c0bc81690b56066409a8a9923462a3a09ac1450ff616ac21c90cf121644ec46e89772096297c1dc8a7b0d76267c09a419994e65b5453741698b56169c0b441798ff605e20cbc5ab153a2adc0cb8ad50b4e1cec5568ac10ea214ec8e092530e920f4c1f5864515a1065e3fd9688832300140ba8a870132163c0028a790d62001421c926f0b4e29fa0c7c0b9261905e63a2875f0f2e29f42d384e70f4e29e45368a7f14ca433c3a18309121255943238a8482eb00145464147800a02642c7858b02ea1f1c546823320c2297c35e814682eb001404c858f02ea0ebc8c18a8d2d1229e411983af026b051453e8a65151229fc86787430a7624248e088f511d60f4c95d95dd246e04d450e86370eee0d120bac0050132163c2c5817502f22a745488a99234616ac54741798f4e08cc546814502f2323c5598a6b25562aec867853b121235d494c41798d62051a0bac0990b1e162c3a2946704665cec3af87972aae1eac35081e6826704cc02741498eae187204cc5d5013205240ba8589150105d62d681491516052404c817514fa139c94a81792dce169c55e41798bae4a0c3a981790d3a51945424179adce16ac2d3817883032a1c4c88a7a82f32aec4c88aa082eb05245464169953e5b5455741618fae45fc3aa8ab8829b1b1cb3b41498b8a169c3654147950229e45248a7e828b1d34b79413194be04b61d48a6c824b01340c741238d7a21f2090c6bd04b900362f1800c823f054cbb3411d8b1a28c208cc039275502be02180ae822b1a7442b411182be46d207ac0f5292d040606d91b681eb19a44eb40cd846256d205fc157239502ae20783f28147089459040a181fe10b4486409d800a299204cc5a30b3101d62aa8074812b0014541406f8296170a035d01f0b8e4082034d093039501663e5914a804f03f48554021804e0084012825325990146210802a809f1dec09681211d0100f6adb87cc8077109c26c402b88de4e82006c49d1fed002602f82c8800f00ac3dd4005800a08cc01e81b1001a42c401d8009073a0494006804f000e1e34002803b073a16cc01e81b12162169c00494a124460602003c03b033a0e7401e81bf038606c400690b1000a16f42d385b3001204941ce96bd0d1614c45d6809529be55f403e806924264e2c8cb9211000e288484a84010e0e4bf4494404f807a06c400690b100760024a55839d0a620492025c221286500f60028233009600ec0048059073a00f2025c0050b4e0034b09800504660024035803b800a16cc00480510702013c0fb85a70b7a01bc354950500ea164c3ae87450f2e38ac3d595e32d7a02640e1803b09fe436c693914d08ee1ccc9b795fb21b900ee00285b3001201441c0804f03ee169c2de806f001a42c4354950500ea164c228875d0e8a1e5c0df81b1007602643b585090c1209c402582d7013a516c2dd813b08160f0c9cf409d9da63e4cb5883cd1f090266002804f0eba01bc2d9800900a21eac1c08745023655f2028c005046601bc0d8800d216200142d385b300120e840c0404f817e0024002800d00de42c40d882330132027435487ab0b665af43458769295652a40e180ab038216f4af787c91c56014405180a12752013c11e80f50606155c16284010199013e03781b1001a42c4a5481c301560264a558009000a16fc2d38233013a1aa43b480bf0b6657bc3e48e2b01424ea405196bd0d1607042de829d0472164c07a84df08fa18248f2804e81eb1da48d0897d0802085c066d36f0e66453205fc009001a01bc85881b10132049204ec3a102490266006806f2162002400285bf0b4e06c40e18233295606fc3b480ab0b661a2c04a938b0e9605cca5485bd2d7a484c510840122ee02643d5874920f102661d084b714ba3ffc5de92111a0101be00285a70b660034004823300de06e40dd809927ae436406680fd01ea02743d586a9212e1d140fb94a700ea164c08e81ef01625cdc5109079225e0f1423e40b18e66484c01f914c813b03d41d084b7294e044204cc06f001a00142d3972a80df02c400285b30466002402c8099020207dc2d385bf0b7a1aa4a8280750b261da43a28797070a00341ae835b0f56478cba98291050611cc05b8467016a47cc34490a714420274037864f2426521c369409d801a0d741ad80050ed2) (ReplayFast.packedGroup 6 0x3b7c08480231fca0a644258833037238b400a8fe1297606ec7e9808f29a20a9401285bf03da490406484b10e0e08cc04f404d884a0fdc7f4898129d23e8a012c1b11e2e06dc76f810900463f9414c884703da00547f09241037238b44258833011e52ec06484ab090a0a8c7ed88bb041e4f4c7eb8fe507fe0f0428394a72d6500560d88f17004600547f24023836e3b7c0d88f17021206ec7e981b91c5a073400181ed0a6a05c402c8023095203f40428e1b1f6e0b4415a89af1356586409e85d10b6616f441c804d229a08cc4268917135a269c1a8830713aa00144d08879112a515c1b180a90a420c9a011c171000607b4011831d0a364242011c1b91fc252ec0db8edf03623c5c0848e2d03da35347ed802303ee103401282e310963a4ca7f808d1f81016621684290846008a012c8331196549c15195811baa3f840f58fd6802b06dc76f81090532211c41d80fd02ee14d40f681dd27ae4f4cbb08fc101c63a4c8f380a927ee3f9c7e896b31f4611a4975860904ca1b1402c8700800701b474980251fca000c78b80bd06a208640df8edf002a041411d80d51fd101b6001975f1e2d009603f808303da15ac0018f17017a51cc749806d1dbe041410c876b004901b603681ed0a464f62001c0030231009676f81532a59000e0128003015e03062378fe6815f01b40578fe103da171c7f2851b27b102be0578e2d00da07b400d80050a12036c8e181f4815f0094001806d2776030405784a5276503062338fe6815f034c03680bd06a2020c6a693cf27f61b343ff8404804b000c2288177017a37541368f590b0a05744fe91af10c6434a001c06d017a01ec04181ed027e014c716826d0006126426c40039eb2036c0ae8177043201fc03d80831fc2075c05780bb00060094242936b1062206c01a812f1d2502be7ac8dd50b0a02ba001cf59018202ec01483ff0a12000c0fac52f1dbd000e06d815d02125264001884b28120d347e882911f45075e209820c827f01fc03d81ed027e07747ac413f80da07b41fe8fe12a3e375410c81c51dbe07d409f406d80da04661368f5880db08047ed8049017a08640ae81d71baa3c7401980e100da3f84206916e80db020c036807b00fe086405e8fdb0232080478b81d71baa3c7411f8e2d03da25e211fc0e1006605740f6825b1fc2136411f848504c63fa212dc40d015d08fe02481ed09b21384242865b26d620c440d8ee508163f94afb8fd683af3f9c11f808303da353401085b31fc2006c2e381d6847f04640f68592840306fc08c8fdb00f64e6c10081b11eb108066ea8edf03da03841008edf000a23ca103c1c51c59046608c8fe68403142428681d7a7b23f9208ccfdb009202f410c81191baa00cc0eb8f59036e3b7c0a982011fc251d4206916d0362212c78b810929fd080605e81d71eb206dc76f8153023237540198fdb08d23f5c0d88f170212080406c81b91c5908062058049043207b48b6884b277204e47f2850927b1075e08c8dd5006611447ed8049017a086403f815d01c2075c7f084691fae102c7118f17216a3a4c172902483af3f6c024840d1c464fcc78b882d03ae549c0fec1c11c59075e0e09336823311447ed8049017a086423784731fc23f5c209803903fa3d640ae80e903ae04644078fa3090a4cdc438823b045e4ecc7db861b054a081a0fecfdb017a06dc76f815303ee04640dc94ba83ef06e499b41d79fb60f0c01c8413009202f410c807f00f6020c0ae80e91a56203c45d88712d3a3fa474f8fb703c20464242933727660a940fb41198092104c01c8219101e2314a0a807f010607b40eb84bd02325b820fbc219040102f603f807b01063f0485b823904823edc7d18fe903c209b47ac81f704e602f47f0823f1fb607f42288fe708e63f5c1e183d9118222e443c88c504064fd4152848527664cda0fecfe1048209cc11c8fa300f6020c03f90b71f6e086403d939b1e2e07f40a8815704b63b7a0fec0e9006e011c407882d054607f211fcfc1048207dc13982391f4600dc03d808300fe42dc7db804704da3d6405e8fe101d2086411f81ed000a51442e38fe50a363e8211fc07b00da020c0f6815102be3b7c7f291f90ad102f60fb808303da02f40158fe6817b3f0412081f703d63f5c139826d1eb23fa403d808300fe42dc7db81ed090a02f42708451047e3f6c1e188c727e908fe7e081f703d601ec0f6826d1eb242ac05ec485047209047eb82731f4600dc03d808300fe42dc7db80471fd208640f686d523ea1b149f380bd047e4c9c78b8e2d26d620c445b88c910364fd4321815102be3f6c3b58edf0ad23f920f5c1ed23de520436281ea84e73fa40f6841b082e3f847eb91ef1afa52020fbcfc104da3d6411c8fa3006e01ec041807f216e3edc02382411fd237540fb8273038e070c0e48edf1e2e38b413d841b083a105c2088fe11fca3f5c7ed827f8a3607ea13dc0e1043201ec04181ed101e04fc711882d1fc21144a93848509b109ce7ac8151066a3b7a0fbc26d1eb2375411c8fa300f6020c03f90b71f6e078410c8fd304e638b40fb81c51dbd07de10c807b010601fc85b824104723e8c7db81e104da3d646ea8fd304e638b40708fe902a207dc7f294e910964dc413ac1c11e2d07de0a88dd501c209047f4807b010601fc85b8fb7047208640f682751d260b940fb81d284eb)) (q (ReplayFast.packedGroup 6 0x29ea031c45104e6583c0ba8063000a02be09896e480df02bc53d4063800a41a436a845104e605d497788070ebe5cc40968a5f00c602dc05a846708e649dc03793d30c4a07740f593d702864764b6283451b861ccc0ff93d5041b1884542406fae62018c2339277049a583c228827320d21b540ba92ef100e1d7c35886a90f5601bc86f957d04c6052c0b0813192e244cc53d8a7d015f47ac540406fae62018c23986d525de201c3c880ae80c7093436a845104e64bbc40397310d521eac14f80630ebe437c1b9824f1042083411f81430505018e12686a9053e1b54228827302ea4bbc403960f00de0a2cb11879106ba0d6c354934d0e8a583c3d5875f0daa1144139958f05ba4364143827906e602bc1068f2d08c60f7c34486d300c641a413d8005026109ee83486b116ce297cb72897512e2221c8998293056e07fc1a78307039a09ec0bb81ee852729d453791eb14e1018eb1187910e8a1eac3af845104e60cbc19980630c650a2eb1187912b510a1eb1187910d5237fc9a642838da60b1c162834484f72a5412d427382ea542413980050f56504c52f812d04f61d145368a6505062a042d7960f14fa29fc1c28b5c85070c24140c7a514fa1d0c3c087550b7a29fa13dc0050b6e09d63d28a8914da29945408a7d0e9a1cec3204273800a29e2136c4352b9a44b2131c3b90ebe0d140e594610e620806167820084bb052cac6416982d22a2a12dc6bd2de108fe08c93ce83d31ce418640a183d2028210bc1e922bd083e0f48656816307a4058420d83d237f2103c1e9290908060f4900e83fb07a494541f783d25dea0fac1e9133107b60f4918e83d707a4abb41df83d250720ebc1e920f107360f4938a833307a4225418983d206220c5c1e929e906160f493ea830707a471d415383d244c209fc1e9242504f60f491f8827707a469f413783d22522099c1e9214504be0f48444823307a4897411183d2432a018c1e9006102160f4808481c715043a8819881ab04cc52e40d38d62384a064c6b32ce503063b09624817b1d643f59304815f1a8c30740a9921625d4516856e813f11cc7a6406b80d63dd203fc90b12ea41d2036c35f2822284202ccd4102510066023924c802b22f4a5f802080070164716827500b238b404f8fe1002a3d640368dd501c200648d780031fca01fc76f815103da04240ca89fd08a20ff47ed91b32771027e0368019235e000c7f2807f1dbe016471680151eb207b404f8f171eaa0294284850d29ae3f6a034c069022101b60018fe5002a3d640548fe10b8e01b2054c0591c5a02a40018fe500fe3b7c2868fdb03da03041fe406d83da01b4054c0591c5a547c0018fe5002a3d6403f8edf03da027c78b80a501823f8204fc05903f9006642380151eb201fc76f80591c5a013413a4003a67a016471680150382537400a8f5900b238b40018fe103823c5c074807f293e3b7a001c0151eb201fc76f80591c5a000c00c816d02e63a4c7e08105299221344238845114620ec430826b09160cb47d18fd12a42375203fc20700b3016478b807f002a3d64a398e93000a036c0df8edf011b20d4a22407f80fe142402c8f17037e3b7c00a8f59000a036c479407f80b23c5c7f3807f1fc22ef46ea857d000a07b4046825d2725023602c8f17002a3d647f3807f1fc22ef46ea80890066070c7e981bf1dbe15f47f2815f000a010c00181ed090a170c9708a5f23260ad48eb8fb71fb6085c28681df2b222ae409d90b107d2211c7498105101901fe00a8f591fca001406d81ed0b8e1064088806d8a12006a034c1510b8e10640008509027647242a6405983da00547ac806900b23b7c002806d02a2036c1de804d05b2211c24288530b8615b44e8406d800a005402c8edf1eb2054406d850921a90166849805880d301640bb80c3002a01a202cc177002a3d6406d8e9329ba016441d88632889016674980151eb2055c0bb94dd094e00547ac8e9302ee537406d944500b21afc2428e93002a3d649f4817729ba01b476f8107011e030c6a5886110c621448d78183030a15b4273807f266e3f849f296b303d647746ea890b13fa4a149f0407f83da14bc2e19275032254c4b59406d802a3d640368861108a0132036ce93002a3d640bb94dd01b6511202cc0151eb255ec418884900b2013476f4059a12600547ac957b105a21840bb80db1d265374a22404d82a24dc200ac1b9037638b47e980151f6e0b4415a8025800a297a00ac015004a01b47f24015809a0a9400a81b71dbe06c478b8109037238b402c8fe502aa14347ed84211fc252ecabc405980fa07b42af404d837238b40d88f17000600947f28059042e1864036842d0852108c026406d802a14240f6916880b300947f280150a1206dc76f81b11e2e04240dc8e2d008a07b401781df03c63e8c01b82132d9a3f6c8b4808f085a10a47f08fd705460f0c91e404d9fb63f847eb83c3098d00960d88f17036e3b7c08481550a96005428481b71dbe14347ed815503623c5c0dc8e2d000607b4419804d27a604240dd80252b7a04dc42388530b8615b400289d0809b38b4242849926d652ec7f04025805e084c2014023884a004c31486ae802b06c478b81b91c5a023c0db8edf021206ec7e980231fca0a644258833002a3f84a5d82a32a0653440648fdb1f6e0a942428025009a062c0d88f17036e) (q (ReplayFast.packedGroup 6 0x21cc02390931a5200d42ff81ad1a6a041c054880c8087424c69483390682353c02b8d370296010c214806b22d1010e0d68d35020e00d430085ff016e1c9400281b30146348c69c8043011e28740f1822f0a56202c12f81851046283c69040b78bbe016c68f85fd060245a43b5877f08120d646b18539114102be118813a80af0ce46a78167000a02f402b8d550852147c0b380af0acd015e0b380bd000a0ce46a790931a5200d428f8931016e1dac02480571aad02de05e805b016e45bc20b8d62817b03a40738d5b1a8602e611881ec816f10c474f856701ae02be3b58930815b347c10f822d044a34f46b18d3906820d0c69d406b8bd6357a02dc05b1a6e055c0a8806a8153023c048c1b31a45016e02d8d5d02b60554035cd29212634c202dc05b1a62053c02f40618372348a02dc05b00c218042fe81ad036a06cc69a8d531a46023c0358d3d040a5dbca81406b8672353c0ac805fa67a34a201fc2051a7900761928a8680130074546801d00121b540b4803f14f6486c2d98a7e807f29f40048a7b12e244cc408926b00be16cc01f405fa3d62b1201fc977102625c44088a7d001229ec9358abf2d8e168c541401d8012114400e81470b3500760048a8b003a29ec3598daf0d1e00fc53e926b12ce234c49688fb0dba0f4c31b8a8903561fcc3cf9483205900fe0048a7b1b5e114436a84d714fa1e8c21b86b30d1e1b54935903f1ada259c469892d126623ec22c86dd0dc609841e986371012504452b401d94f6002400e8a7d0d1e2a2cad28a80803b1dac0048daf08a21b542d084d7019d002653d8daf003a002401f805f150610dc35992a5123229f4b7c85c880bf1fbc84b4009803a00240a3878a8013007400486d500d500763a4801d007f0024544401d870a00246d784510daa007426b803f00be0244b7c8a7c803b051c00e403f9506151c1808090803b002453d8daf007e0e1400e85ad15022a24541908714f900fe6d78a7b00120e142dc801d95122a343a684370d1e5d140698975015a24b4b3786370c7202ba004ca7b0d6636bc22886d50e8a1a8400487cd0faa5e4c3f5838509ae2a0c54687a5007e51341f2801d150201fc6b680a8807f10dc34788dd11ae25d449c917f285a03245428637277e02b200ec7a50d661a3c05b86372d0200fc36f8939150a415446b916724061c4c00e904f14bd02de1c28745086e1a3c2d98a7f0eaa5d1c06980ad0a022a12056c32514be246c0918a6c815310dc359868f11a62374496893308b2480c05680c8801300240a38a8280131a843a28a7b086e1acc6d78009151a4a94054897514da45fc12d8a851042297a004c5c50e8a11443f587cf001202f431b8647150a5d4453f85b10b2502a64ba80a924362a04b218a7e816b2aac87e8ace81631b3410a904f04ba0b6c1fd80d1039902be9df8a84814f1fbc546407d8172297a037c7ab087a1b148fa806f1cba0e72037c0a7022901ae403909680c7001453e403f89621d4ca0f403d8e72487a018c0310b4e00c42d180310b1e20f4228817504e600140a28a890d6200143eb8971007a29943c5838513360c2452f8a7d07962a04a638a84807b4e0c5364031815e114413986d50d5201bc01f858d088204cc01e858720e61a0c403873309e613c48ec806300fa535405a82910062521ca2586d280c71634220858709e213cc83986a9007a1f04099868300c64f6c526918b053a07bc0fc803080c713c4220858d023a5bdc05b8291041e154a01fc06f08a209cc0ba8005015e170c3b4814b038600fc0dc81ef00c6282c1a481ff0e660c4c18886211442538c54240638c4a4f4c0a586a90f565cac0b790d927ae1d14a53818b01621934510973703ae04641e292a8807f114413985c30296070c0378005150602bc36a86a90f56072c01f80b527660934035806303525484a43813f28ee075a035c14b0ed2282c1a4860d040100fe057845104e6170c0a581c30ed205d4002806b007e282c1a481ff0e66083201fc06b015e1144139806f0b86052c0e581c30ed2001454186d50d521eac03181a9007e5d9439a973702fe4374189811908f900fe0a587690e660d3c9f6803f29c20344058406b815e1144139806f0b86052c0e580c303861da40ba80051506579436a86b10d521eac0928063035201ac299904f0e66297c1a7812d03fe5b944ba8971110e44cc15c8249052501ae54195e50d521eac0bf85270a5a0fecb9b8313039a081c06887c714be04b4035412582961da4505834904261ccc18997650232538c12990c880df02bcaf2845104e61aa43d581b103121a2c2e181bf0ed2070c0378a0b024a0d2430680b51a8e1ccc510862b05ad01be0e18769015e5794b5e817708a209cc0ba800515061b543d58063070a06a408d8119031a49dc53e8a8522fe25c4899806e83531d143e087c9264252ac0d48a4a80c705d400280af2bca018c3a28274838702bc02f80630e8a4964306418982ea05dc00280af2bca1b54354858d054e0e140c686d503121c843af972c831b297c8418a6c831316cc2c686a908a209cc36a82a70b0602bc1e5895b087e06340c481cd09a902be00286d508a209cc35480af0b1a11041dc81c9038607bc83b813309e613c434186d3006207e4a2540af88a209cc057817480c7018c228827302ea583c00280af874e02ba098ca7d23d6) (ReplayFast.packedGroup 6 0x992028cd5f0bda359a015c0131aba002c6af80bd1a52010c69885fd216a34d408480471aae02640154047a7724f8c061402b808e002c0098d5d017a34a42ff841507b211446af802b1a6e010c69890b51a6a042401c804500b618041fe842100a2348c26c8d211b02023c07f8195101a202c6a1882f102e208cb7d82df2a69011e00580131aba02f469480431a6242d469a81090bfa00be24280ab0932355a015c5ef2ec1004e00585ff005e356c21680131a6e05c42fa802b07b21144699856b1abe262c2cd402b805e356c21680131a6e05c407e808504324cf469484170816028c6b18d5710e6085ca8e886b1a9e02b469c4013805e356c00985e71abd004e0178d5b085a004c6a781730ad61e4c6b340139abe17fc005802b1a42004c22883d90816355c20b8d63005e356c22f80e1267a34a402380431a62041402d8d1f065a435c39488630646097c1ea8d3902fa348c373817e802703840178d5b008634c499e8d29020a00e4009840b1aae0ff469183d514b500ae99e8d29005e356c023842d0072016c5de93dd08de00ac69a848500ba004c2058d5707fa129c691405d8d8a347c07380db1a86348c37a8497127d004e02380431a62011402d95450026350a017c00b0072010c698804500b617fc2fe841307b2114c6af8d21005e353c02b8d3701d201743b58d670f1e358c116882880bb002c2ff841307b211446af84531a42017469a939b028e544a02ec00b0bfe104c1ec933d1a52357c2298d2100ae34dc07480431a62064c02e820b060101760218d310bfe17f4284833d0a36355a017c5ff0016104c1ec84531a42357c0178d3700af17ac9e2402f82e6357c02b8d6308621e54017856a80af03a42ff800b08260f642298d21267a34a46af8039008634c4022805b0bfa015c3b58829044208ac1138d3d1a86033469c405788a2010c6988105008a016c30085ff2a3e348c02b80bb2736021c69a880d0326218c4178e3280af544c017c5e91acd004e2f98d668017230445c8879105a002c2048065082a104c20b840b1aba356c6b18d5700ba350c02b8d29007e03cc07c8d231a4254d4a9382a5055a121469e9095005e004a01fc6010bfa05b474f803e80bb002c2058d57082e358c2098d5b082a357407f86fb1abe179c855400b80ba34a4005933d1ab9017645c8057908a010ca648d308017015c69b88b51086010c698800b1a52041427c80051d81002e2fe80431a6222e446280c31aae00e445a80571a6e01ac69a8845105a2304488886f008a016c048807902d6353c0548d6300ba019c112821f045234e469e8d4303c6004c15282c31a4653fc00580c68187143411a405d8c02017407380e11a863484298940104be07c469c40b78a120002048d0b5012234d202bc8b90072015a051c5fd082a104c20b840b1aba356c6b18d5702e203f4123951d1a7a3ebc69c4091917201ae42280431a62016c9b84057808634c402286010bfe06c40dc8d351a460424047880a808308f40204047833e064c6908d35177a357a021c05b0086357402b8d3d016e059419a8d5300d635548498d29008e0864110821d1ac6350c0a9818301f603c407b8d5b1a6e348c69085c7033e0ad43d94047a12634a401a806b1aaa02dc02b8d3d008e010c6ae805b0c0217f41028879014608e40618d430082356c20c80911031010621380ff0081030e05b80a3047218042fe80571a7a08144388861212634a401a806b1aaa011c0218d5d00b64a846ad842702c6010469b80f9065a3482051c6010bfa015c69e820510e621ac0358d55016e05940218d5d1a723bdc12f80a3083210746ad8d63030609046a184fb04ce3482051c6010bfa015c69e820510e621ac69c8ef7016e424c43d892b10f234a401a806b1aaa0594023805b1032035c0fb8d630c7e18f43b582e72b8e350a035c06b0086357420a80b7066a354c0b280571a7a016c30085ff0bfa13e405188c1117222d443c88c5108608141048221043a0a9415a8d631a86348cacf8425037a355c69a83ef274a12149d98d20816f015c69e80431aba18042fe8d4f043e081443988bb212634a405b8d55017b105405140b79a9e015c69e821f0c0217f410288730086357443d892b0152358c8498d2910d602b43048d38815b18040ed40a98bfa1dbc116841d0c7d015e19c8d4f0086357402d85fd00ae358c3b7822d083a18fc49588a506b1028e2ff956e80af052c02b83391a9e0d0c1a08d1f0c02028c39a8607212634e4694832303e621ac44e826a81470d0c1a08d1f0e4a02a40518d57084a485a054c0a91ab6024607480df012234da054c0d70286091a051c0431aba103c02480570672353c02d8601014635543048d39212600dc694881706463d12051c0431aba103c024805b0bfe00e403388b507b613e4035d0931a51015e19c8d4f1a3e02b41128229022e34e46a181e321b614a450e828903320f3a021c1670086015c69e83391a9e02b4116822504521c9428c8d631a72350c2188e9f143a078c304856705ea180c138913c80af010c68f821f0436088402b8d4f1a72358c3b48519066234ea02bc21f0442353caac8d628087424c694803502ce016c30085fd008634f4023820510e2015c69b851f038a348c06d880f0812159c9f28d5b0826103420d8d551aae4e546b140578c0217f40218d3d040a)))) (q (q (ReplayFast.packedGroup 6 0x1040c19001203600e401b94d11062006401540519ee2012480a815f004648442e2804d008e3fcc0df8f29038e07147ff80531c72023c0e988b3039e21942428fd11a4e406cb0f879f14263ba2024c1c5037e3ca47b8804d008e38e4047804920124cf4754803502ae014419a8fff039e3f440509011081a0a8c4188f3b0672406c00c8fba80a3012480481bf1e5238e40b3804700ae071c7ff404982ce008c2e2814b0846158a011cf71008e008c0df83351e523ffc0e28e390092055c8498ea8809335ac01bc2b50055008e0e28049201200dc80a8f711fe605740a5804d008e38e40e381bf1ffe3ca40ea8d6b10ca0a9415a889f1f760504011901a806f3dc47f9815d009240240a5804d008e06fc01b8f2903aa2184432882d038a014c71c808f1ad64dac15284852a62071c82c81911ffe3404a8185db1f76404431493732035012602d8ff300a206fc794933d1d523dc40ab803502ce0124026804700aa07548f6886110ca20b491993e520364044218823b081a0a8c04295451c7203c47e8405b80a24cf47548f7102ae00d40a5804d008e075443395592036012c0154057811e3dc47f9815d094e04040e78487056a3f4480880b91f750146023804e805f3fcc112802f1f51013e80c80991505013606d81c51c71011e84981bf009d00de2118167007200dc8008fa911120dd42b34043a12e166a014c415083a103c0149001203640242348499034e225c5da84d6807f4c9c12f80931ad24ddc13e828f1f5253cc9d984db054a0bdc161901b2f1a3eec80481e1236221a410140339ad203a407380db20223f4471c951f27761aac230827d29e60afc9d9402f9fe608b4016c609203500ae19c8fba8053103c20a9009078a400200dc2370275004e213846b29fa299a005c00b0052006a005c0431a6200ac69481050052357401f8299108e004c2fe802f0bfe18040218d31005634a40828033008a20340058d550026109c8f78d210112357c6918469123d00a6026802b1a52004c0288d37008e00a4691802d1aae010c69880451ce2359c0e086f70dfa34d46b18d43082208ac05f405180520182023c0130052127c69140298bfe18040218d31005634a40828033008a00a46908089101a211ca64402d8026002c13f8d548053002c6aa801314c600a4009800b14ce3552015d33d0026002c6aa80431a62357401f8d5f08d228e49d38d57005a103c01593fd119a34dc427904700a234d201fc5090026002c6aa80431a6214340fd8d568067002c6aa8013006a34a401b8d390066348401f8d5d01f211ac2fe8a09084e010c6988fc311be36843048d5702224d746b1850d1a9e0af43b78a40807f03e4213816d11be0212009c0131aba00fc01a805e807f011c0e0803e808f00fc6ad80431a62348c0238d29020a019c0448d211abe004c6ae8d5b001635540218d3108e64854a9e8d5700d214242e99090809b17746b34047802651cc6ae403f9ab6010c6988d35021200fc691808f00cd00fe69a803f010e022c69080ed0016011c6aa403f807e34dc0218d310212011430085ff101a211c0264047aaba357a01fc00b1aaa004c6ae84291ab6010c698804500b618042ff817100ba34d408480571a4200cc072808b101a202c411806b1a4603bc0428219007e205c694840d008e559a035c0431a620424033403f8bfe18040218d3100ba34d408480571a4200cc022808b101a21cc6ad80e5001635540098d5d0852016c03d8219102e00fc20d8d6280af004c6ae80571abd01760058d5500263574214805d0a12177c8b4405d808634c49db8d29020a00d402286010bfe252c423884b101a01ac03c8d210112017203cc00b1aaa004c6ae93b71a5200d42148d5b008634c4022805b03d606bc10c8d2301be45b2035c00b1aaa010c6988d5b002635749db8d2900d2355ca9e84511296211c8d7884d10de1804032841b1ac6077c3048d431a7207c413b825f0bf23482034c5ff0bfa15fa02ec1af1a45011e228953d1aad004e0098d371ab6002c6aa80431a62011402d86010bfe01746948d5f276e027c9fe8d351a42040c019808b101a019c4238d23008e04e2033c0df001635540218d31008a016c30085ff101a01a44238485090e04e46ab850924e901760058d55008634c40228035020a0174284850d008e355c691927501be121403480671abd01a630085ff2e71019e0058d55010e0224aaf8d2080bb010c6988105006a002c6aa80450c0217fc4a58847101a021c6af955f1a4202240458d23038234d2009cd5b083203a42e380131a52002c6aa80431a62019c690805d0a1a355ca9e84731abd01760218d311296357c02e884e80cf067c0218d31020a00d4022805b0c0217fc0ea8861108a202c4a58089008e348a02ec53500b6240c04c854c808f002c6aa80431a62142428694d71aad004e6ad80130a6a006a015c5ff0bfa14341f8401b8132357a009c5c701d210640218d3118ae5be464080690a6a002c6aa80431a62347c284850d1aae107c1e290f10e8e542c0d282bc801717fc00580131aba105405e83d91a5211446af802b1ab6114c6908f4d1a6e02642e385930b66006a015c0131aba010c69885fd00ba34d4084802b008e355a02ec00b002635742ff84151abe0f6422880518132430a015c00b0026357401585ff082a0f6422880510932) (q (ReplayFast.packedGroup 6 0x141db8a890eb247c43f5819b0055001e002801b1506001c03180050b8229ec3b183bd126e2a1c84385b91501001e00d8005150605d401d8a81000e29f201dc5b3000a006c546874d0f4a1dac01d873d14fe15040248a6d061229f418084e5060a2a1402589732e8a412c03e8a7a809713943b5801b2c8a251c4038d74809300ec0028a8d000a29f402485b714f501260028407269629e201dc0050091001e3a6873d26c65be4003831b007619ac059404980362a0a022c43b029100ce1ce819d000100760048a78803700cc2eb878b0ff2011c00e87c10bae006c48d800514ad006e024874d003a1f143e08385008a018c2d185ad003600c435880051502585453c401b8e761d3456d8af715ce0c24273899b15ae0c1457d801b031d007612f839d0ff20014544825f0f8a1f040248063008a08cc53f801d26aa063ca4d401d80920114281897504be011402486b10ff6297c00e82450d220e14440892d02f209ba024c005014d011e0028a88808b1fec02040438eae37aa00fc01f100101060028a86807f1b3c882403b8e7a1d343d284e72d7e05ec38c871b01e900e60d0897680170e1c0059602806f2a4c0048ac280470e84011401b80360974827825504b20c4ca71403589ca48b41f58537222100ce0a39264805f2a4c54e8a8f03022a5a016d0b12496043c1be402ba282000a014c0e312d1009e3aa84e9250e257c3dc865f0cc649ba011c1e70001008654d800915a5000e17f801d0005006e1dc80b080330e440ec4015828e0cea006c7a704d1001e3d387808003000400380291ee1001e00080d71ad206e471c80df01b203748088de71fa2178c003801527a6003200acb8f1a4a09f49de40078dde5ccc2308ccc8003009c7f98001002a40540108537003648440118e390b8a006477780071d52041486c8003036206ec14c8f29032e3ffa013c007002a0084afe8001202a14dc00d9011083200647778ea9020a00d41a8802f0219008600c8eef000e3aa4082814f0042006477780071d524e0441c4021800a04a200dc0010b8a006477780071d5200cc00d80d50215006e00085c5005a00cc00d90090842005480a80191dde001c7548105029e01146b480fd004e136434e84510042142429f927507fe475c251900107821b04111926907ae1a2404288b502de210c7f9812b045208b48f68fd1203609e40be40218002171401980191dde001c754932b0002171400d9009084206c4010401b8002171400a901500323bbc0038ea9020a053c022840f0a1a00cc00d803701fa00ac800800500323bbc0038ea9020a053c02c4037800e3aa400c8eef01aa4caa019c015000e57f480c8469008500b60118e39002a405400c8eef000e3aa4242802d09322bb4804402d802a40542078499201100ae21380328047000400a8023201200b40154033843200bc0b78084805b005480a80191dde1434079849f0372171400a80071d52006477780d520324cacafe84690075008e00085c5002a001c75480191dde1294011802d03724844079842109b2406423495fd265500b601184a50b8a005480a80191dde001c7548105029e142429b94d7200204a441f88bf005603cc210884109b20f04228850680470054011802b83724842011c00701aa07042f184210041000601580230a1200b40038a5d028e0002016c0150056142401180070002051c2f185fb022500ae0118015202a006477780071d52041401594a5004600ac00a901500323bbc0038ea9020a40644f381472df100ae00a901500323bbc0038ea9020a053c0328419082a107480890012036035410b8ff30272213442388a3107618248f68fad0a920d5a011c04f002b00542e9901880370014a624015802a006477780071d52006c04080830852108c21890092992406c80880191dde001c754814f006a212c011804b222e090c7dd8fa91fe6078c036402381d2037c7b881b91c71006e00a901100323bbc0038ea9020a053c01a8045004605c48b4856b0a121dac09c884d1096228c0158ff30036047c7dd80af000603ac114916d081a0b34804402b80323bbc0038ea9029e00d402281370f2a000c80d80eb08361f9a00dc0191dde001c754814f006a01147f991ed0036000c075822922da049c20d802d2001008e002801520223dc40748022802b0054794802b1ee210b401080191dde00a4a4f402b82e210b42b5876b085a03f40b88085027a086400c8eef000e3aa40a78ff32a565322010cf29000e3aa46b48021022500567e380150a12006477780071d5204140a78139108a21847b8802b065a379a015cbbd2031005618080150e8a262c91190912921008e00c8eef000e0234754401586764062003d4a700323bbc7b8800729463ca400a85c50046539a00ad4a31e52001c99e90151ee200647778d6920322a0c90880151bce00ac284850d2012126421094f907fd00ae8238847235e054404589fd10aa11442b68592800f528c99e8d691e52001c80c8099002a3dc480c809900323bbc80a9011242202dc052402381d2008c808402981c200cc6f3402381ce038406d80231fa2379c71c84c3007d008e6b480e701c2036c7e88de71c72547c9d9846108e20afa010c0212cd900660db8f71008e013401185c5009240549089019005201440df83351e523ffc0e2816502be38e404781cf1fa2) (ReplayFast.packedGroup 6 0x11c5448a8114fe1e1c01487b680130944891817721ee0e1400283af04661ebc00482850016297ca068a8d008e2a24542878714fe1ebc540804704a243dc1c283af2456092c53c801b0039002e002814514fe2a3435e80110cc6011c3c3870880130014119814504a2448c0bb90f7070a1ebc04e801503fe0024012800d14fe004c35a800a8027008c21a8a8d00231af43eb8971226600aa006c1450d5a004c008800d14fe00b45638aad00ae2b42016c7d712ea25c44929133102201643c387b50cc600aea358a8080271ab40a2800b951a1f5c4b8881128f2011a004c01503fe0944891818702ee43dc1c28005075e08cc3d7809d290e0854016800900161ab4009802b005e0584546402f92ea25c4492881128f20162015cc6b0092281c560400b83824b6a004c00b058a00240fe802b186100b60c391070da204bc146809a802b09441d79123046643dc0df89f5068a1c843b394a9005a00549fc402d870a001400e8025151a1af40b0897114fa011c40892e48033001453680010b7e16f42d98a7b1502011c54680190c4d001e36a80068007000c020402b8daa00ba011c135008100862248040803f4e5c020401d85a6010200dd5d70081005ea598040802b1b5492b40138d8e0102008c6c500810036360804080170bdc0204007800e16e41db8017070a006a003c013003a001c0e0800c800f004c1da80150062004c00e8007076a0054005801f050a004200ec2570d9e0ed498a80510d5607d2003c0130f62002c00f87830c6e0ed400a8385003a095c3678763008205dc76e811b09c6070416d800703fa00c2003c5ad042217042df81a3004200ac01d8039000e0112010c68d140a259c4af892d22aa15c463896811889004e2dc85c10042004c59980410d1a004c59695a5165d0086009804a803b0ed4af880310029006e02085c1000a16fc01b8021003601540048a27186100569d790612636004c00e8053002a4bcc58b951b165d00760098890802f4c6c00b85ad002641849d78a5f006606c404b802d1d91005e2d6801320c215949d783b114be00cc0d8809721263b22009c0410b5a17042dc81a3000a02740238a810e82007453d400f8b5a0252006c3b5007d002e3b19140800329fc0008a5f14da011c0068a8d0eaa412c4b8906524762992000c047001a2a340008a812dce29f2000c00d00162a0c0098001001e000c5444001833a0134000400b8016004e2db8a87001a2a340238a6d14f6486c4b8881109ee2992005c0030b3e00345448a8d14f6486c4b988f514fa591429d800a801f011cb03824d14f2003c01e8a7a801b29b400980170eb2253c52f8249006a17040238a8714f61a3435a83bd232616e45428a810bfa003200bc3bd006a170428485ad1506008c6478aa70a8216e400b8ac28047011c2d68a830b82008c554893d1569008e023868d0b5a2a0c00991930b821ce43a8854100461ed44b288eb0ee218e4552893d156100d68e98013808e16b454180130fe22a243a885410b8229ec2dc8a8103d2010c92986372e062a12009c5c114f616b45418047150e24f453e40018002000e53680030fe2004c0ce803514be29940e8894d231a25ac0278046806b000c009819d0fe248240238a650e82295c5468a850d2a1adcb8c4013808e00d432891cf00b6053400992dc80b7299400187f114da297c0e8939c8007000c5364057ae525a92027d06b25ca2962000c04f0001008e02b8a6c8007000c0114059800602d2010c0030041015e00181e680ab000c8f04053800601da028c00306fd013e0018802803f000c00f404d80060e8a025c003167901260018abe808f000c54540458006322a01dc003189d00e60018c6c806b000c1d040338006166a00ac003002900c600183a48057000c63c401dab62259c49688dd0d1a12c4a2c909f0e32298200dca8f00122a9a00bc75105de4aac8ee8deb1566242456686c90181002e00b8a848007000c04e400789620112001c007008e000c002801b00562a3400587f7150e2a0c00e8a7b0b6629fc0628a7c803b16dc005c00500562a34540803514da0c241408005006a29b400180330f8e2a040158a8d0fee2a1c3588a7b003a10ec03f800b0062295a01ac00300360014541802b151a2a043fb8a870d6200d2019c01b000a2a0c0158a8d1502000c3fb8a870d6200cc01ac063046629fc3aa8039224100ce002802b00061fdc543874514da0c24019839d0f1500ce54686b12e620e140908a5f0062007413685bd24de29fa001c00500361d14001923114f200ac5468a8314fa00cc53d801d150e262c0398a850ea600d453f875d007500ce00d8745000648c453e8a7900562a3454187ab088e16bc53f906f150e1a6c4c586c50d1201c4a9280cb03ca153a001c01b0006164c9324003809229ec3a29223000601cc03740038d4e00ac54380310066269400140499502013421d801b00562a3435d84851506242c89d88dd12ee486c53f8049150a01cc543801d0962122401883e5209e000a024c75d00562a343a99167150e262c01dc075240d00ae015804900761fac0028a6d15020c242e0877914f6297c124804b009e242c48788dd124a46341b283a7232616fc54282b114fd013e2e08130809b47ac53e404b870a588c0ce4049800e011c00285b528aa0074b608a868077001c023402b800e))) (q (ReplayFast.packedGroup 2 0x241f68a808007000c2d98a80800708cc004800700062a243a6800c8013002454685bf0001002654685ad150616e400780110012014c0054011800e007a007c5bf1519001e023800f14fe001c9408a7c800f003c00080071519003e1198018801b4a0c53e400984a2001487b87af04660e14004800f0017) (q (ReplayFast.packedGroup 1 0x1e2db80010012295c53d921b12e220448358a648003000c00082512b66000c000825100121ec4003800b14f6008400b843514be1af49378a808017) (ReplayFast.packedGroup 0 0x5008e000c53f80090002001c5408d51004d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38131 : (runProg 6 (evenMask 217) (s38131,get4 s38131 0) p38131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3312 u96 96),(R Z7747 u64 64),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R (R Z4440 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,Z5533,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3531,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1975,(R (R Z5635 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z7081 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3730,Z384,Z384⟩,⟨(R Z1232 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2159 u46 46),Z5814,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2907,Z7297,Z2907,Z2907⟩⟩,⟨⟨Z619,(R (R (R Z3997 u32 32) u78 78) u96 96),Z619,Z619⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2330,Z6721,Z2330,Z2330⟩,⟨Z3088,Z7468,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7790 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z4466 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5565,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,(R Z6958 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3585,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R Z4850 u78 78),Z1127,Z1127⟩,⟨Z2013,Z5684,Z2013,Z2013⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7131,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z446,Z3786,Z446,Z446⟩,⟨Z1300,Z5226,Z1300,Z1300⟩,⟨Z2223,Z5989,Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z7356,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z664,(R Z4192 u90 90),Z664,Z664⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2430 111),(R Z6747 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3104,Z7502,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3418,(R Z7842 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4609,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,(R Z7023 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R Z280 u78 78),Z3639,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨Z2056,Z5745,Z2056,Z2056⟩,⟨(R u117 Z2833 117),(R Z7168 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z523,Z3830,Z523,Z523⟩,⟨(R u91 Z1381 91),Z5249,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,Z6425,Z2248,Z2248⟩,⟨(R u57 Z2953 57),Z7399,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4266 u90 90),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1659,(R (R Z5378 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6787,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3197,(R Z7642 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3469,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1079,(R Z4777 u78 78),Z1079,Z1079⟩,⟨Z1954,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z7059,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,(R Z5081 u90 90),Z1186,Z1186⟩,⟨Z2082,(R Z5782 u106 106),Z2082,Z2082⟩,⟨Z2882,Z7238,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z566 4),Z3874,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R Z6556 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7443 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4405,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1750 114),(R (R Z5509 u32 32) u96 96),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u111 Z2488 111),Z6843,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R u111 Z3243 111),(R Z7677 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3316 u96 96),(R Z7753 u64 64),(R u1 Z11 1)⟩,⟨(R Z943 u27 27),(R (R Z4449 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u114 Z2602 114),Z6904,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3545,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨(R Z1998 u47 47),(R (R Z5644 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7091 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5163,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨Z2911,Z7305,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4009 u78 78) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1506,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1506,Z1506⟩,⟨Z2376,Z6732,Z2376,Z2376⟩,⟨Z3092,(R Z7475 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7806,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z4488,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6976,Z2649,Z2649⟩⟩,⟨⟨Z242,Z3591,Z242,Z242⟩,⟨Z1131,(R Z4856 u78 78),Z1131,Z1131⟩,⟨Z2030,(R Z5713 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2788 117),(R Z7136 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z462,Z3797,Z462,Z462⟩,⟨Z1311,Z5234,Z1311,Z1311⟩,⟨(R u111 Z2228 111),Z6129,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2935 121),(R Z7361 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4214 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1568,(R Z5355 u90 90),Z1568,Z1568⟩,⟨(R u111 Z2435 111),Z6764,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4642,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2697,(R (R Z7033 u46 46) u64 64),Z2697,Z2697⟩⟩,⟨⟨(R Z303 u15 15),Z3645,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1165,(R Z4884 u78 78),Z1165,Z1165⟩,⟨Z2062,(R Z5753 u106 106),Z2062,Z2062⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3839,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1390 91),Z5259,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2256,(R Z6477 u46 46),Z2256,Z2256⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7410 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4284 u90 90),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1694 65),(R Z5388 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6796,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3203,Z7646,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3488,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z4792 u78 78) u90 90),Z1090,Z1090⟩,⟨Z1961,(R (R Z5621 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2727 53),Z7066,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3708,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5107,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z5793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7252,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z583 68),Z3878,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,Z5283,Z1471,Z1471⟩,⟨Z2293,(R Z6568 u64 64),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7447,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4426 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,(R (R Z5513 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2492,(R Z6852 u46 46),Z2492,Z2492⟩,⟨Z3259,(R Z7687 u64 64),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R Z7758 u64 64),(R u1 Z15 1)⟩,⟨Z956,(R (R Z4454 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1828 4),(R Z5550 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6922,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u1 Z187 1),Z3550,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1119,(R (R Z4839 u78 78) u106 106),Z1119,Z1119⟩,⟨(R Z2003 u47 47),(R (R Z5648 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2757 53),(R Z7114 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5174,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2212 u47 47),Z5846,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2918 57),Z7333,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4030 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1510,(R Z5339 u90 90),Z1510,Z1510⟩,⟨(R Z2395 u106 106),Z6737,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3096,Z7481,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z7823 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z4557 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2661 u113 113),(R Z6988 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z251,Z3596,Z251,Z251⟩,⟨Z1141,(R (R Z4863 u78 78) u106 106),Z1141,Z1141⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R Z7148 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3803,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1370 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2235,Z6193,Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z7382 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4249,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u91 Z1592 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2439 111),Z6769,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7562 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3441,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z4667,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R Z5607 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u114 Z2703 114),Z7043,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u79 Z321 79),Z3672,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1176,(R Z4897 u78 78),Z1176,Z1176⟩,⟨Z2070,(R Z5760 u106 106),Z2070,Z2070⟩,⟨(R u117 Z2848 117),(R Z7198 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3858,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z5265,Z1394,Z1394⟩,⟨Z2267,Z6509,Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z7426,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z773,(R (R Z4369 u32 32) u96 96),Z773,Z773⟩,⟨(R Z1706 u113 113),(R Z5394 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6823,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3207,(R Z7651 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3498,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1099,(R (R Z4816 u78 78) u106 106),Z1099,Z1099⟩,⟨Z1966,(R (R Z5625 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2732 53),Z7071,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3715,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),(R (R Z5116 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z5798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2899,Z7265,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z590 68),Z3882,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,Z5290,Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6669 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3073 u64 64),(R Z7452 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1789,(R (R Z5518 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2496,(R Z6862 u64 64),Z2496,Z2496⟩,⟨Z3295,Z7695,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z7765 u46 46) u64 64),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4462 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1836 4),Z5556,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z6936,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3570,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z4846 u78 78),Z1123,Z1123⟩,⟨(R u111 Z2008 111),(R (R Z5652 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7124 u46 46),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3761,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1290,(R Z5201 u90 90),Z1290,Z1290⟩,⟨Z2219,Z5852,Z2219,Z2219⟩,⟨(R u57 Z2926 57),Z7343,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,(R (R Z4138 u32 32) u96 96),Z657,Z657⟩,⟨Z1520,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1520,Z1520⟩,⟨(R (R Z2399 u78 78) u106 106),Z6742,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3100,(R Z7488 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,Z7835,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4579 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R Z5594 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z7000 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R Z275 u78 78),Z3632,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1155,(R Z4871 u78 78),Z1155,Z1155⟩,⟨Z2044,Z5731,Z2044,Z2044⟩,⟨(R u53 Z2818 53),(R Z7159 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3826,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1375 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2244,Z6361,Z2244,Z2244⟩,⟨(R u57 Z2947 57),(R Z7391 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5370 u90 90),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6778 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7589,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3454,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R (R Z4758 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2709,Z7053,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z335 4),Z3682,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,Z5072,Z1180,Z1180⟩,⟨Z2078,(R Z5772 u106 106),Z2078,Z2078⟩,⟨Z2871,Z7220,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z560 4),Z3863,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5269 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2276,Z6544,Z2276,Z2276⟩,⟨(R u121 Z3026 121),(R Z7433 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4374,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1735 u50 50),(R Z5402 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u111 Z2484 111),(R Z6835 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R Z3233 u64 64),Z7667,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3505,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨Z1971,(R (R Z5630 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z7076,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3725,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R (R Z5120 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨Z2903,(R Z7282 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z605,Z3886,Z605,Z605⟩,⟨Z1481,Z5296,Z1481,Z1481⟩,⟨(R u111 Z2322 111),(R (R Z6697 u46 46) u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3078 u64 64),Z7462,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4436 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1803,Z5523,Z1803,Z1803⟩,⟨Z2500,(R Z6873 u64 64),Z2500,Z2500⟩,⟨Z3302,(R Z7728 u46 46),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3313 u96 96),Z7748,(R u1 Z5 1)⟩,⟨Z940,(R (R Z4441 u32 32) u96 96),Z940,Z940⟩,⟨Z1815,Z5534,Z1815,Z1815⟩,⟨(R u114 Z2599 114),(R Z6897 u46 46),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3533,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1976,(R (R Z5636 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z7083,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3732,Z387,Z387⟩,⟨(R Z1233 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2160,Z5815,Z2160,Z2160⟩,⟨Z2908,Z7298,Z2908,Z2908⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1499,Z5308,Z1499,Z1499⟩,⟨(R u111 Z2334 111),Z6725,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3089,(R Z7470 u46 46),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,(R (R Z7793 u46 46) u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R Z4467 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z6965,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3586,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z4852 u78 78),Z1128,Z1128⟩,⟨(R u111 Z2014 111),Z5691,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7132,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z453,Z3787,Z453,Z453⟩,⟨Z1302,Z5231,Z1302,Z1302⟩,⟨Z2224,Z6061,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z7357,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,(R (R Z4201 u32 32) u96 96),Z666,Z666⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5349 u32 32) u90 90) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6754,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,(R Z7844 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2692 u50 50),(R Z7026 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z281,Z3641,Z281,Z281⟩,⟨Z1161,(R Z4879 u78 78),Z1161,Z1161⟩,⟨Z2058,Z5748,Z2058,Z2058⟩,⟨(R u117 Z2834 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3833,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1387 91),Z5250,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6453,Z2249,Z2249⟩,⟨(R u57 Z2956 57),Z7400,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4273 u90 90) u106 106),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u1 Z1663 1),(R (R Z5381 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2448 111),(R Z6789 u46 46),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3198,Z7643,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3470,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R Z4781 u78 78),Z1082,Z1082⟩,⟨Z1955,(R (R Z5617 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z7060,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3694,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1189,(R Z5084 u90 90),Z1189,Z1189⟩,⟨Z2083,(R Z5785 u106 106),Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7249,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z3875,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1450,Z5278,Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z6561,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7444,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4421 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R (R Z5510 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2489 111),(R Z6844 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R u111 Z3245 111),(R Z7678 u46 46),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z7754,(R u1 Z12 1)⟩,⟨(R u91 Z948 91),(R (R Z4450 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2605 114),Z6910,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3546,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨Z2000,(R (R Z5645 u32 32) u96 96),Z2000,Z2000⟩,⟨Z2753,Z7107,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5164,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2197,Z5829,Z2197,Z2197⟩,⟨(R u57 Z2914 57),(R Z7306 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4010 u78 78) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1507,(R Z5329 u90 90),Z1507,Z1507⟩,⟨Z2377,Z6733,Z2377,Z2377⟩,⟨Z3093,Z7477,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z7810,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5585,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,(R Z6978 u46 46),Z2658,Z2658⟩⟩,⟨⟨Z248,Z3593,Z248,Z248⟩,⟨Z1132,(R Z4857 u78 78),Z1132,Z1132⟩,⟨Z2032,(R Z5714 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2789 117),(R Z7141 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z464,Z3799,Z464,Z464⟩,⟨Z1313,(R (R Z5235 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2230,Z6145,Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R Z7366 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4220,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5356 u90 90),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6765,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7542 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4646,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,(R Z7036 u64 64),Z2698,Z2698⟩⟩,⟨⟨Z304,Z3647,Z304,Z304⟩,⟨Z1167,(R Z4885 u78 78),Z1167,Z1167⟩,⟨Z2065,(R Z5754 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2844 117),Z7192,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3840,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1391 91),Z5260,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2259,(R Z6489 u64 64),Z2259,Z2259⟩,⟨Z2999,Z7413,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z752 79),(R Z4288 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5389 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6819,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3204,Z7647,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3489,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1095,(R (R Z4795 u78 78) u90 90),Z1095,Z1095⟩,⟨Z1963,(R (R Z5622 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2728 53),(R Z7067 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3710,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨(R u121 Z2121 121),Z5794,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2893,(R Z7253 u46 46),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z586 68),Z3879,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,Z5284,Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z6577,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z7448,Z3052,Z3052⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1782,(R (R Z5514 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2493,(R Z6855 u64 64),Z2493,Z2493⟩,⟨Z3291,Z7691,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z7759 u46 46),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R (R Z4457 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6928 u46 46),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3563,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R Z4841 u78 78),Z1120,Z1120⟩,⟨Z2004,(R (R Z5649 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u53 Z2761 53),(R Z7117 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5176,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2213,Z5848,Z2213,Z2213⟩,⟨(R u57 Z2920 57),Z7338,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z653,(R Z4042 u78 78),Z653,Z653⟩,⟨Z1517,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1517,Z1517⟩,⟨(R (R Z2396 u78 78) u106 106),Z6738,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3097,(R Z7482 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,(R (R Z7829 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4561 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,(R (R Z5590 u32 32) u96 96),Z1865,Z1865⟩,⟨(R Z2663 u113 113),(R Z6991 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z254,Z3611,Z254,Z254⟩,⟨Z1143,(R (R Z4864 u78 78) u106 106),Z1143,Z1143⟩,⟨Z2039,Z5722,Z2039,Z2039⟩,⟨(R u53 Z2809 53),(R Z7151 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3806,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1372 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,Z6196,Z2239,Z2239⟩,⟨(R u121 Z2944 121),(R Z7384 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4252,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1593 79),(R Z5364 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6770,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7563 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3443,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z4702,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1937,Z1937⟩,⟨(R u114 Z2704 114),Z7048,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3675,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1177,(R Z4899 u78 78),Z1177,Z1177⟩,⟨Z2072,(R Z5766 u106 106),Z2072,Z2072⟩,⟨Z2857,(R Z7201 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z554 4),Z3859,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1409,Z5266,Z1409,Z1409⟩,⟨Z2268,Z6533,Z2268,Z2268⟩,⟨(R u57 Z3010 57),Z7427,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4370 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1712,(R Z5396 u90 90),Z1712,Z1712⟩,⟨(R u111 Z2481 111),(R Z6825 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3208,(R Z7659 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3500,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R Z4817 u78 78),Z1100,Z1100⟩,⟨Z1968,(R (R Z5627 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2735 53),Z7072,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3718,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1209,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z5800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2900,(R Z7268 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z592 68),Z3883,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,Z5291,Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6673 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3074 u64 64),(R Z7457 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z4433 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1790,(R (R Z5519 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2497,(R Z6865 u46 46),Z2497,Z2497⟩,⟨Z3296,(R Z7696 u64 64),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7768 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4463 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z6940,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3581,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R Z4847 u78 78),Z1124,Z1124⟩,⟨Z2010,Z5661,Z2010,Z2010⟩,⟨(R u117 Z2781 117),Z7126,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3762,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1291,(R Z5207 u90 90),Z1291,Z1291⟩,⟨(R u111 Z2220 111),Z5866,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2927 57),(R Z7349 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,Z4142,Z658,Z658⟩,⟨Z1535,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1535,Z1535⟩,⟨(R (R Z2400 u78 78) u106 106),Z6743,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3101,Z7499,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,(R Z7836 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4585 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2673,(R Z7015 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z276 u78 78),Z3633,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1156,(R Z4872 u78 78),Z1156,Z1156⟩,⟨Z2047,Z5734,Z2047,Z2047⟩,⟨(R u53 Z2820 53),(R Z7162 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3827,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1376 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2245,Z6377,Z2245,Z2245⟩,⟨(R u57 Z2949 57),(R Z7393 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u91 Z1597 91),(R Z5372 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 Z2444 111),Z6781,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3183 u46 46),(R Z7596 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3455,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4761 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2710,Z7056,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z339 4),Z3683,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1181,Z1181⟩,⟨Z2079,(R Z5773 u106 106),Z2079,Z2079⟩,⟨Z2878,Z7228,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z3866,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R Z5273 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,Z6545,Z2278,Z2278⟩,⟨(R u121 Z3027 121),Z7434,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4381 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1736 u50 50),(R Z5411 u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u111 Z2485 111),(R Z6838 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7672 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3506,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1972,(R (R Z5631 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z7077,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,(R (R Z5122 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2152,Z5810,Z2152,Z2152⟩,⟨Z2904,(R (R Z7289 u46 46) u64 64),Z2904,Z2904⟩⟩,⟨⟨Z606,(R (R Z3922 u32 32) u96 96),Z606,Z606⟩,⟨Z1495,Z5303,Z1495,Z1495⟩,⟨(R u111 Z2323 111),(R (R Z6700 u46 46) u64 64),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3084,Z7463,Z3084,Z3084⟩⟩,⟨⟨(R u114 Z903 114),(R (R Z4437 u32 32) u96 96),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1805,Z5524,Z1805,Z1805⟩,⟨Z2506,(R Z6874 u46 46),Z2506,Z2506⟩,⟨Z3304,(R (R Z7729 u46 46) u64 64),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3314 u96 96),Z7749,(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R (R Z4442 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1816,Z5538,Z1816,Z1816⟩,⟨(R u114 Z2600 114),(R Z6900 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3534,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1977,(R (R Z5637 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7085,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R Z5156 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2161 u46 46),Z5816,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2909,Z7301,Z2909,Z2909⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1500,Z5310,Z1500,Z1500⟩,⟨(R u111 Z2336 111),(R Z6727 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3090,(R Z7473 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7797,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z4468 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,(R Z6970 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z225,Z3587,Z225,Z225⟩,⟨Z1129,(R Z4854 u78 78),Z1129,Z1129⟩,⟨(R u111 Z2021 111),(R Z5708 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7133 u46 46),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,⟨Z1305,Z5232,Z1305,Z1305⟩,⟨Z2225,Z6077,Z2225,Z2225⟩,⟨(R u121 Z2933 121),(R Z7358 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,(R (R Z4202 u32 32) u96 96),Z669,Z669⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2433 111),(R Z6760 u46 46),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7518 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,(R (R Z7845 u46 46) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4624,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u114 Z2693 114),(R Z7027 u46 46),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z291,Z3642,Z291,Z291⟩,⟨Z1162,(R Z4881 u78 78),Z1162,Z1162⟩,⟨Z2059,Z5750,Z2059,Z2059⟩,⟨(R u117 Z2835 117),(R Z7172 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3835,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1388 91),Z5257,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2253,Z6455,Z2253,Z2253⟩,⟨(R u121 Z2973 121),Z7401,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4274 u90 90) u106 106),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1689 65),(R Z5383 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,⟨Z3199,Z7644,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3471,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1087,Z1087⟩,⟨Z1957,(R (R Z5618 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z7062,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3696,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1195,(R Z5087 u90 90),Z1195,Z1195⟩,⟨(R u57 Z2086 57),(R Z5787 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2890,Z7250,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z580 68),Z3876,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z5281,Z1469,Z1469⟩,⟨(R Z2291 u106 106),Z6564,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3039 121),Z7445,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4422 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨(R u111 Z2490 111),Z6846,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3246,(R Z7681 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,(R Z7755 u46 46),(R u1 Z13 1)⟩,⟨(R u91 Z952 91),(R (R Z4452 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),(R Z5542 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2606 114),Z6911,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3547,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1117,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨(R Z2001 u47 47),(R (R Z5646 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2755 53),Z7108,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3739,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5165,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z7310,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4011 u78 78) u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1508,(R Z5333 u90 90),Z1508,Z1508⟩,⟨Z2382,Z6734,Z2382,Z2382⟩,⟨Z3094,(R Z7478 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R (R Z7814 u46 46) u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4506,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,(R Z6981 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z249,Z3594,Z249,Z249⟩,⟨Z1135,(R Z4858 u78 78),Z1135,Z1135⟩,⟨Z2033,(R Z5716 u106 106),Z2033,Z2033⟩,⟨Z2806,(R Z7144 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3800,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1314,(R (R Z5236 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u111 Z2232 111),Z6149,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2938 121),(R Z7369 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4224,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 Z1590 91),(R Z5360 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6767,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7553 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4663,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z7038,Z2699,Z2699⟩⟩,⟨⟨(R Z306 u15 15),Z3651,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1172,(R Z4894 u78 78),Z1172,Z1172⟩,⟨Z2066,(R Z5757 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2845 117),Z7195,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,Z3841,Z546,Z546⟩,⟨(R u91 Z1392 91),Z5263,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2264,(R Z6492 u64 64),Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z7423,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,(R Z4303 u90 90),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5390 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6821,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3205,(R Z7648 u46 46),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨Z1964,(R (R Z5623 u32 32) u96 96),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z7068,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3712,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1206 u32 32),Z5111,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),Z5795,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2894,Z7255,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z587 68),Z3880,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,Z5285,Z1473,Z1473⟩,⟨Z2295,(R Z6657 u46 46),Z2295,Z2295⟩,⟨Z3062,(R Z7449 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z864,(R (R (R Z4430 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨Z1787,(R (R Z5516 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2494,Z6857,Z2494,Z2494⟩,⟨Z3292,Z7692,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R Z7762 u64 64),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R (R Z4458 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z6931 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3566,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z4842 u78 78),Z1121,Z1121⟩,⟨(R u111 Z2005 111),(R (R Z5650 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2762 53),Z7118,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5191,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),Z5849,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7339 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z654,(R Z4046 u78 78),Z654,Z654⟩,⟨Z1518,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1518,Z1518⟩,⟨(R (R Z2397 u78 78) u106 106),Z6739,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3098,(R Z7484 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3388,(R Z7832 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4563 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5591 u32 32) u96 96),Z1871,Z1871⟩,⟨(R Z2665 u113 113),Z6995,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z1146,(R (R Z4865 u78 78) u106 106),Z1146,Z1146⟩,⟨Z2040,Z5723,Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R Z7154 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z3809,Z493,Z493⟩,⟨(R u91 Z1373 91),(R (R Z5240 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2242,Z6253,Z2242,Z2242⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7387 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4257 u90 90),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1594,(R Z5366 u90 90),Z1594,Z1594⟩,⟨(R u111 Z2441 111),Z6773,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R Z3180 u64 64),Z7568,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3445,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z4725,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u114 Z2706 114),(R Z7049 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z330,Z3677,Z330,Z330⟩,⟨Z1178,(R Z4902 u78 78),Z1178,Z1178⟩,⟨Z2076,(R Z5767 u106 106),Z2076,Z2076⟩,⟨Z2859,(R Z7211 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),Z3860,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5267,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z6537,Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7428,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4372 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1723,(R Z5399 u90 90),Z1723,Z1723⟩,⟨(R u111 Z2482 111),(R Z6828 u64 64),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3209,Z7662,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3501,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R Z4818 u78 78),Z1101,Z1101⟩,⟨Z1969,(R (R Z5628 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2736 53),Z7073,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3719,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,(R (R Z5118 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2131 u106 106),Z5801,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,(R Z7277 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z595,Z3884,Z595,Z595⟩,⟨Z1478,Z5293,Z1478,Z1478⟩,⟨(R Z2320 u46 46),(R Z6685 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3075 u64 64),(R Z7460 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4434 u32 32) u96 96),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1793,(R (R Z5520 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2498,(R Z6868 u64 64),Z2498,Z2498⟩,⟨Z3298,(R Z7719 u46 46),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z7785,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z4464 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,(R Z6942 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3582,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R Z4848 u78 78),Z1125,Z1125⟩,⟨(R u111 Z2011 111),Z5662,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2782 117),(R Z7127 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z436,Z3763,Z436,Z436⟩,⟨Z1296,(R (R Z5222 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u111 Z2221 111),Z5867,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2928 57),(R Z7352 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,(R Z4149 u106 106),Z660,Z660⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5345 u32 32) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2428 111),(R Z6744 u46 46),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3102,(R Z7500 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3415,(R Z7838 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4595,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2689 u50 50),(R Z7018 u46 46),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨Z1157,(R Z4873 u78 78),Z1157,Z1157⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R u53 Z2821 53),(R Z7163 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3828,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1377 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2246,Z6409,Z2246,Z2246⟩,⟨(R u57 Z2950 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5373 u90 90) u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6783,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7633,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3456,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4764 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2717,Z7057,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z340 4),Z3684,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z5079 u90 90),Z1182,Z1182⟩,⟨Z2080,(R Z5780 u106 106),Z2080,Z2080⟩,⟨(R Z2880 u64 64),(R Z7234 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z3868,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1430 91),(R Z5274 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,Z6549,Z2285,Z2285⟩,⟨(R u121 Z3028 121),Z7439,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4382 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1738 u50 50),(R Z5414 u90 90),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u111 Z2486 111),Z6839,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7674 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3527,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1105,Z1105⟩,⟨Z1973,(R (R Z5633 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R Z7078 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3727,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2157 u46 46),Z5812,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2905,(R Z7292 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z607,(R (R Z3985 u78 78) u90 90),Z607,Z607⟩,⟨Z1496,Z5304,Z1496,Z1496⟩,⟨(R u111 Z2325 111),Z6716,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3085,(R Z7464 u46 46),Z3085,Z3085⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4438 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1808,Z5531,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3307,(R Z7737 u46 46),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3315 u96 96),(R Z7750 u46 46),(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R (R Z4444 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1817,Z5539,Z1817,Z1817⟩,⟨(R u114 Z2601 114),Z6902,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z175,Z3540,Z175,Z175⟩,⟨Z1114,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1984,(R (R Z5643 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7087,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5158,Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z5819,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2910,(R Z7303 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1505,Z5311,Z1505,Z1505⟩,⟨Z2346,(R Z6730 u64 64),Z2346,Z2346⟩,⟨Z3091,Z7474,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7803,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4478,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z6972,Z2648,Z2648⟩⟩,⟨⟨Z228,Z3589,Z228,Z228⟩,⟨Z1130,(R Z4855 u78 78),Z1130,Z1130⟩,⟨Z2026,(R Z5709 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z7135,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,Z3795,Z461,Z461⟩,⟨Z1309,Z5233,Z1309,Z1309⟩,⟨(R u111 Z2226 111),(R Z6100 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2934 121),Z7360,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4212,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1553,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1553,Z1553⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z6763 u64 64),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7529,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,(R (R Z7851 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4630,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),(R (R Z5601 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u114 Z2694 114),(R Z7030 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3644,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1164,(R Z4882 u78 78),Z1164,Z1164⟩,⟨Z2060,Z5751,Z2060,Z2060⟩,⟨(R u117 Z2836 117),(R Z7187 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3837,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1389 91),(R Z5258 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2254,Z6456,Z2254,Z2254⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7407 u46 46),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4275 u90 90) u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5387 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z6792 u64 64),Z2472,Z2472⟩,⟨Z3200,Z7645,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3472,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1088,Z1088⟩,⟨Z1959,(R (R Z5620 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2726 53),(R Z7064 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3707,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1198,(R (R Z5102 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5792,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2891,Z7251,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z581 68),Z3877,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨(R Z2292 u106 106),(R Z6565 u64 64),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7446,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4425 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1776,(R (R Z5512 u32 32) u96 96),Z1776,Z1776⟩,⟨Z2491,(R Z6847 u64 64),Z2491,Z2491⟩,⟨(R u111 Z3247 111),(R (R Z7684 u46 46) u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,Z7757,(R u1 Z14 1)⟩,⟨(R u91 Z954 91),(R (R Z4453 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),(R Z5544 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z6916 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3548,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z4838 u78 78),Z1118,Z1118⟩,⟨(R Z2002 u47 47),(R (R Z5647 u32 32) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2756 53),Z7113,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3741,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5169,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2210 u47 47),Z5845,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7331 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4018 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1509,(R Z5336 u90 90),Z1509,Z1509⟩,⟨Z2388,Z6736,Z2388,Z2388⟩,⟨Z3095,(R Z7479 u46 46),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R Z7822 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4534,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2660 u113 113),Z6982,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z250,Z3595,Z250,Z250⟩,⟨Z1137,(R (R Z4859 u78 78) u106 106),Z1137,Z1137⟩,⟨Z2036,Z5717,Z2036,Z2036⟩,⟨(R u53 Z2807 53),Z7145,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3801,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1368 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2233 111),(R Z6153 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2940 121),Z7372,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4228,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5362 u90 90),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2438 111),Z6768,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4665,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R (R Z5606 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2700,Z7042,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z315 79),Z3671,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1174,(R Z4896 u78 78),Z1174,Z1174⟩,⟨Z2068,(R Z5758 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2847 117),Z7197,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3854,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),Z5264,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2266,Z6493,Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z7424,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z771,(R Z4309 u90 90),Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5393 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6822,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3206,Z7650,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3495,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R Z4815 u78 78),Z1098,Z1098⟩,⟨Z1965,(R (R Z5624 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2731 53),Z7070,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3713,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),(R (R Z5115 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z5797,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R Z7256 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),Z3881,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,Z5289,Z1474,Z1474⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6660 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3072,Z7451,Z3072,Z3072⟩⟩,⟨⟨Z885,(R (R (R Z4431 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨Z1788,(R (R Z5517 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2495,Z6861,Z2495,Z2495⟩,⟨Z3293,(R Z7693 u46 46),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7764 u46 46),(R u1 Z18 1)⟩,⟨Z966,(R (R Z4461 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6934,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3569,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z4845 u78 78),Z1122,Z1122⟩,⟨Z2007,(R (R Z5651 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u53 Z2763 53),Z7123,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),Z5851,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2922 57),(R Z7342 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z655,(R (R Z4137 u32 32) u96 96),Z655,Z655⟩,⟨Z1519,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1519,Z1519⟩,⟨(R Z2398 u78 78),Z6741,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3099,(R (R Z7485 u46 46) u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3390,(R Z7833 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4564 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,(R Z6997 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1151,(R (R Z4867 u78 78) u106 106),Z1151,Z1151⟩,⟨Z2042,Z5724,Z2042,Z2042⟩,⟨(R u53 Z2817 53),(R Z7157 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3823,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1374 91),(R (R Z5242 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2243,Z6309,Z2243,Z2243⟩,⟨Z2946,(R Z7388 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4258 u90 90),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1595 79),(R Z5369 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6775 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7577 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3451,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1946 u46 46),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u114 Z2707 114),(R Z7052 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,⟨Z1179,(R (R Z5060 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2077,(R Z5770 u106 106),Z2077,Z2077⟩,⟨Z2869,(R Z7214 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z557 4),Z3861,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u27 27),(R Z5268 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2275,Z6541,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R Z7430 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4373,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1734,(R Z5401 u90 90),Z1734,Z1734⟩,⟨(R u111 Z2483 111),Z6829,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7666 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3503,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,(R Z4819 u78 78),Z1102,Z1102⟩,⟨Z1970,(R (R Z5629 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2737 117),Z7074,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3722,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1212,(R (R Z5119 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2140,Z5808,Z2140,Z2140⟩,⟨Z2902,(R Z7279 u46 46),Z2902,Z2902⟩⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,⟨Z1479,Z5294,Z1479,Z1479⟩,⟨(R Z2321 u47 47),(R Z6687 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3076,Z7461,Z3076,Z3076⟩⟩,⟨⟨(R u114 Z894 114),(R (R Z4435 u32 32) u96 96),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨Z2499,(R Z6870 u46 46),Z2499,Z2499⟩,⟨Z3301,(R Z7722 u64 64),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R Z7786 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z4465 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5563,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,(R Z6945 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3583,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z4849 u78 78) u106 106),Z1126,Z1126⟩,⟨(R u111 Z2012 111),(R Z5663 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2783 117),Z7128,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,Z3784,Z440,Z440⟩,⟨Z1299,Z5224,Z1299,Z1299⟩,⟨(R u111 Z2222 111),Z5914,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2929 57),Z7355,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z663,Z4158,Z663,Z663⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 Z2429 111),Z6746,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3103,Z7501,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3417,(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4602,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u50 50),(R Z7021 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z279 u78 78),Z3637,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,(R Z4874 u78 78),Z1158,Z1158⟩,⟨Z2053,Z5744,Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R Z7166 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z522 91),Z3829,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1378 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,⟨(R u57 Z2952 57),(R Z7397 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u79 Z1599 79),(R (R Z5375 u90 90) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6784,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3196,(R Z7639 u46 46),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3458,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1952,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z7058,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1183,(R Z5080 u90 90),Z1183,Z1183⟩,⟨Z2081,(R Z5781 u106 106),Z2081,Z2081⟩,⟨(R Z2881 u64 64),(R Z7237 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z3873,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5276 u106 106),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2287,(R Z6553 u46 46),Z2287,Z2287⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7440 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z811,Z4396,Z811,Z811⟩,⟨(R u114 Z1744 114),(R Z5416 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u111 Z2487 111),Z6842,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3237 u47 47),Z7676,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3530,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z1974,(R (R Z5634 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z7080,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3729,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2158 u46 46),Z5813,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2906,Z7295,Z2906,Z2906⟩⟩,⟨⟨Z609,(R Z3993 u78 78),Z609,Z609⟩,⟨Z1497,Z5305,Z1497,Z1497⟩,⟨Z2328,Z6719,Z2328,Z2328⟩,⟨Z3086,(R Z7467 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z917,(R (R Z4439 u32 32) u96 96),Z917,Z917⟩,⟨Z1813,(R Z5532 u106 106),Z1813,Z1813⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3311,(R Z7740 u64 64),Z3311,Z3311⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38131 ok38131)
