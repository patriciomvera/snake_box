import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25050 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 9298194954321929224270) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 5903633721598635327502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8560172059089269456956) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 9298077834343338311710) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 1135043453861691504) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 6125012668180596998164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 113643491687329514818043960)) (node (node (lf 14698143899) (lf 116555749425198) (lf 14698143899) (lf 14698143899)) (node (lf 9224227823600260169882) (lf 1022421579353014298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 8117315072439892623382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 122606352326799) (lf 9372062982216054931510) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624729795) (lf 1044959920737026108) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 7010609512704666730528) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178821))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 119861129461846) (lf 12550758563) (lf 12550758563)) (node (lf 52232104501263) (lf 7231817309306648477710) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 8560289163674697580624) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1144008871808188460) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1022431474018287628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 7674638249566820237332) (lf 48934106587159) (lf 48934106587159)) (lf 8389566525)) (node (node (lf 12684845197) (lf 1144040757645852718) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 1022420480512458788) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353243) (lf 7010609507207108591638) (lf 16980353243) (lf 16980353243)) (lf 3522847)) (node (node (lf 8191210140627843072142) (lf 12483166266) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369674949) (lf 1044959922079203408) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 792724797640802342) (lf 66528037642341) (lf 66528037642341)) (lf 3408207))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 139652607492186) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 7010510423617259749390) (lf 62127843434573) (lf 62127843434573)) (lf 2056419)) (node (node (lf 30238650343447) (lf 954857686519414828) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730988573316399126) (lf 1022399588717477908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 8560145015501272629268) (lf 118211661586583) (lf 118211661586583)) (lf 140204511576254)) (node (node (lf 990895282853200012) (lf 963869283820683316) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 34638576082975) (lf 1044959919260631078) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364353055) (lf 720660606532976666) (lf 69825364353055) (lf 69825364353055)) (lf 3440941)) (node (node (lf 1351717) (lf 927853680941187148) (lf 1351717) (lf 1351717)) (node (lf 1630405) (lf 6493929530858903093260) (lf 1630405) (lf 1630405)) (node (lf 909355) (lf 936845484885475376) (lf 909355) (lf 909355)) (lf 3211609))) (node (node (node (lf 13758734477) (lf 774706004842872862) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943850287122137102) (lf 17046683760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 8191327224318187470862) (lf 14698602707) (lf 14698602707)) (lf 7852433461)) (node (node (lf 5972893719) (lf 98963563118638) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399027) (lf 1022408384944848918) (lf 34638710399027) (lf 34638710399027)) (node (lf 136354006221012) (lf 6936696430122569564182) (lf 136354006221012) (lf 136354006221012)) (lf 3178761)) (node (node (lf 52228882915351) (lf 102266795671606) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551833759) (lf 124809065988152) (lf 140200551833759) (lf 140200551833759)) (node (lf 827491) (lf 8560145018799807512602) (lf 827491) (lf 827491)) (lf 3178809)) (node (node (lf 30239724216359) (lf 9298185946023162839116) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214667) (lf 990868890009927692) (lf 5302214667) (lf 5302214667)) (node (lf 2056363) (lf 936852081955274808) (lf 2056363) (lf 2056363)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 119860995244116) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 6936651389728249266190) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 8191345264005464424508) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 119857371365406) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1022399588180606988) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 7674566191972782178324) (lf 121510330785989) (lf 121510330785989)) (lf 16712007896)) (node (node (lf 14698111115) (lf 14630469678) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 1022439171539320858) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 7010555464011580047382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461)) (node (node (lf 122606218076311) (lf 113262180548666) (lf 122606218076311) (lf 122606218076311)) (node (lf 55531042086981) (lf 972881979761164350) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 8560145022098342395936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293509))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 136353804124246) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644899552838074382) (lf 6125039686479826386958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584161841)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 1022407284896333838) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106488855) (lf 882786895388934164) (lf 48934106488855) (lf 48934106488855)) (lf 114852565098911132447113276)) (node (node (lf 12684894357) (lf 1144050653250650158) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 1022431475628900388) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7674701301061115166742) (lf 16980353229) (lf 16980353229)) (lf 3277089)) (node (node (lf 158331889238040) (lf 8486529196882861523002) (lf 158331889238040) (lf 158331889238040)) (node (lf 56630151012419) (lf 1044959922884509788) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282196226605860028456) (lf 846767993437749286) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211601))) (node (node (node (lf 11476787339) (lf 102262098051079) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 9372081016405773746266) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252525584) (lf 8560081961807954444302) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 981879284283686956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104465887019158) (lf 124804502323220) (lf 104465887019158) (lf 104465887019158)) (node (lf 972895731106496662) (lf 8191291198819703324692) (lf 972895731106496662) (lf 972895731106496662)) (lf 8523817073)) (node (node (lf 18144022454295) (lf 136351522422836) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216672815) (lf 1022425978875985968) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245099679) (lf 8191075029336124031002) (lf 122610245099679) (lf 122610245099679)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 963882477960216652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712325) (lf 6493974566855176880140) (lf 1712325) (lf 1712325)) (node (lf 109412288176133264657432618) (lf 7674692308155511570480) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342681))) (node (node (node (lf 43432789794827) (lf 6862999530218191224862) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695672337) (lf 9150621013826612281444) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 6051207677487115059220) (lf 14698569875) (lf 14698569875)) (lf 8121147447)) (node (node (lf 3825475609) (lf 1035927976698888238) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 855766399216762902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278171) (lf 8117288050842128351254) (lf 51133398278171) (lf 51133398278171)) (lf 3293449)) (node (node (lf 34636696838159) (lf 9371900852629469298742) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819243169) (lf 855787291548303420) (lf 12819243169) (lf 12819243169)) (node (lf 1876195) (lf 7010510433512864399392) (lf 1876195) (lf 1876195)) (lf 3309881)) (node (node (lf 88859811084653856798556166) (lf 1144026463994773580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 7674692288364302270476) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1044939574134423608) (lf 7584194661) (lf 7584194661)) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 14227996756) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 7674521152677973508110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 8117540274411494113342) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1022408384273760268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510599237781) (lf 7010501419716539875348) (lf 121510599237781) (lf 121510599237781)) (lf 1007707)) (node (node (lf 8043618172539877081226) (lf 917550) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1423205656064065580) (lf 846764697520144416) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725718605901) (lf 8560081966206000955414) (lf 68725718605901) (lf 68725718605901)) (lf 3227927)) (node (node (lf 105014031999119) (lf 954865383100809274) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 1022431477776384068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1071984270166999238) (lf 8560289137286418513952) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3227975))) (node (node (node (lf 335877) (lf 3473789) (lf 335877) (lf 335877)) (node (lf 59927477755949) (lf 1035945569556414550) (lf 59927477755949) (lf 59927477755949)) (node (lf 113813078204559) (lf 7231844330904412749838) (lf 113813078204559) (lf 113813078204559)) (lf 958515)) (node (node (lf 83418980840614172431630340) (lf 9371756731943835041836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 1022424877082640398) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 999880487445397524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139548160517701820)) (node (node (lf 14832607393) (lf 837768494254080052) (lf 14832607393) (lf 14832607393)) (node (lf 12685058221) (lf 124805710282790) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 8560145016600784257046) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 1319071) (lf 1035930176393625658) (lf 1319071) (lf 1319071)) (node (lf 12027736550504384708614) (lf 7674485122781442850828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 1044926379994841126) (lf 16712016101) (lf 16712016101)) (lf 3424597))) (node (node (node (lf 7453250302387237781643) (lf 16643981317) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 138553766936676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 999877188910514190) (lf 5839167571) (lf 5839167571)) (lf 8121131109)) (node (node (lf 100066162565266) (lf 136350985551916) (lf 100066162565266) (lf 100066162565266)) (node (lf 31339772813353) (lf 1022424877485293588) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549287205854937112) (lf 693636809745448982) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3260675)) (node (node (lf 18144022421519) (lf 1026919678603984948) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 1044959919931719728) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579599) (lf 7010555466210603302938) (lf 140202699579599) (lf 140202699579599)) (lf 3309873)) (node (node (lf 125906229436579) (lf 126457528238156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1908945) (lf 7010510422517748121612) (lf 1908945) (lf 1908945)) (node (lf 1941707) (lf 7674737344151785357360) (lf 1941707) (lf 1941707)) (lf 3473755))) (node (node (node (lf 10604372106) (lf 102265185058846) (lf 10604372106) (lf 10604372106)) (node (lf 1450156) (lf 9298276031209849946212) (lf 1450156) (lf 1450156)) (node (lf 51133264076869) (lf 7010438369321756573716) (lf 51133264076869) (lf 51133264076869)) (lf 7986798647)) (node (node (lf 50031738740763) (lf 1144016568389681198) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 972859989528608790) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 6494001593950499291158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 86441664369572614550765582) (lf 119858981978166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12752224416) (lf 891816086956720188) (lf 12752224416) (lf 12752224416)) (node (lf 1876069) (lf 792721499105919008) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 15436406946) (lf 117661569302606) (lf 15436406946) (lf 15436406946)) (node (lf 14698504387) (lf 8191237151226128269324) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 990906273405468728) (lf 8389501029) (lf 8389501029)) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 9298185950421209350228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232238784583) (lf 5903651735997144842254) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 8191291225207982391364) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 9150611968144450551838) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1022420478901846028) (lf 31339638464533) (lf 31339638464533)) (node (lf 972894631594852500) (lf 6936723450620822208532) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056411)) (node (node (lf 14832378011) (lf 1035953265466703918) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 1022408385884373028) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766869) (lf 936831191234314262) (lf 139103053766869) (lf 139103053766869)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 119859250413626) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311491) (lf 1044959921273897028) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 7010609514903689986084) (lf 1908841) (lf 1908841)) (lf 3375437))) (node (node (node (lf 9740061028098951397380) (lf 3383707) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 97318390292645) (lf 126458467762266) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606491791) (lf 8117288046444081840142) (lf 131406606491791) (lf 131406606491791)) (lf 811091)) (node (node (lf 117110136283283) (lf 9371783753541599313964) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 1022435872199081998) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881991) (lf 7231979442191768993812) (lf 122610110881991) (lf 122610110881991)) (lf 115457101795695841518534718)) (node (node (lf 14832607373) (lf 927840486801653812) (lf 14832607373) (lf 14832607373)) (node (lf 1564735) (lf 1022424878693253158) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 8191327228716233981974) (lf 69825364451359) (lf 69825364451359)) (lf 3309863)) (node (node (lf 12013838499) (lf 9298276008120105762874) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 7231790286609372577804) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 7969849215037097885734) (lf 893003) (lf 893003)) (lf 3424599))) (node (node (node (lf 9887797105876965343236) (lf 138546787516421) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 138553901154406) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 7969849201842958352398) (lf 14430150867) (lf 14430150867)) (lf 8389566549)) (node (node (lf 963870386419851410) (lf 9372080991117006307372) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11511025036863824265240) (lf 1044959918052671508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384981) (lf 8117261029244364079126) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 52229017165839) (lf 9371981916323250487348) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 124807320944696) (lf 17114325151) (lf 17114325151)) (node (lf 1004422578034032798) (lf 855768595756941338) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408183)) (node (node (lf 125356406513826) (lf 139651667968076) (lf 125356406513826) (lf 125356406513826)) (node (lf 5302231115) (lf 8560081960708442816524) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 8560262124484747264048) (lf 1958091) (lf 1958091)) (lf 3244383))) (node (node (node (lf 113260302033034) (lf 9297996769550045495326) (lf 113260302033034) (lf 113260302033034)) (node (lf 3959873587) (lf 1135033558256975974) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 7969669061156398088212) (lf 51132995510293) (lf 51132995510293)) (lf 8121032793)) (node (node (lf 10404368998033136959498) (lf 1035941170838618158) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150620029098) (lf 1022407285701640218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 7231871356900223533078) (lf 122610379350171) (lf 122610379350171)) (lf 3211535)) (node (node (lf 122606352326811) (lf 136351656640566) (lf 122606352326811) (lf 122606352326811)) (node (lf 1597507) (lf 1022435875286089788) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 846764694902865952) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277117)) (node (node (lf 2751782949) (lf 13825343566) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 666610813934665742) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 8191210156016643063868) (lf 8389500973) (lf 8389500973)) (lf 3260777))))) (node (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1135020364117442638) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 6124994650483552600078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 8117459208518689669180) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 113260301500446) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 138001326563388) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 6493947549655459119124) (lf 121510599237843) (lf 121510599237843)) (lf 16712007896)) (node (node (lf 12550627475) (lf 14362001454) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1022424877887946778) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 8560036930209727168534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 122608365609119) (lf 112162668904506) (lf 122608365609119) (lf 122608365609119)) (node (lf 14161600707) (lf 1022424880303865918) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 8117414157129253093408) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195205))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 125358687682646) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 7305604285601620901902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 12013756563) (lf 7527082324569524437036) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1022435872064864268) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 8560081965106489327636) (lf 52232775721031) (lf 52232775721031)) (lf 8389501021)) (node (node (lf 14832328845) (lf 136347495825454) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 1022421580024102948) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717709) (lf 8117414151631694954518) (lf 139103053717709) (lf 139103053717709)) (lf 3178785)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 999917871176597592) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 6936768496512700645414) (lf 66527500738601) (lf 66527500738601)) (lf 3440975))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 8486529214475047567450) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523155985) (lf 7674638246268285353998) (lf 44535523155985) (lf 44535523155985)) (lf 2056403)) (node (node (lf 47830836387863) (lf 117659287601196) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 1022407285298987028) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 8560172037099036901396) (lf 122609976533143) (lf 122609976533143)) (lf 1148555359906676926)) (node (node (lf 990895282450497676) (lf 119858847760436) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 69823216705583) (lf 124806381371440) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 7231844337501482516506) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3457325)) (node (node (lf 55528357437477) (lf 116561923440716) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712327) (lf 7010438364923710062604) (lf 1712327) (lf 1712327)) (node (lf 811083) (lf 972874282441310256) (lf 811083) (lf 811083)) (lf 3227993))) (node (node (node (lf 112161729912970) (lf 837756396002197534) (lf 112161729912970) (lf 112161729912970)) (node (lf 91277957943849737030778894) (lf 138555109113976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 8191345238716696985614) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 2214797333) (lf 1144013269854748718) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 792716004433461270) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 7231844335302459260950) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 34636696870927) (lf 9297996782744185028662) (lf 34636696870927) (lf 34636696870927)) (node (lf 1144019321196298398) (lf 124809468690488) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 843875) (lf 8560226083593100328986) (lf 843875) (lf 843875)) (lf 3211577)) (node (node (lf 56628003266595) (lf 1035940071998275660) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893214411) (lf 999876089398886412) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1044938474622779448) (lf 1663147) (lf 1663147)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 8412697198885266473044) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 7010438366023221690382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 8560280145480326545468) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 125354929586206) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1022401787203895308) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785941) (lf 8191075026037589147668) (lf 121510330785941) (lf 121510330785941)) (lf 16712007896)) (node (node (lf 14698373275) (lf 1135026961187029038) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 1044959918455324698) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 7674638250666331865110) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 105014032031887) (lf 927843785336537146) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868503918561476612) (lf 1022435875420307518) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 8560226086891635212320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 138552827412566) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 6493974567954688507918) (lf 114912858267791) (lf 114912858267791)) (lf 7583965233)) (node (node (lf 46732801155093) (lf 810742498443296812) (lf 46732801155093) (lf 46732801155093)) (node (lf 846776247694688404) (lf 1022408384407977998) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 891794094777892884) (lf 47834326425623) (lf 47834326425623)) (lf 139105000063196)) (node (node (lf 14832378005) (lf 1144052852273938478) (lf 14832378005) (lf 14832378005)) (node (lf 1548461) (lf 1022439172210409508) (lf 1548461) (lf 1548461)) (node (lf 1135028616763703500) (lf 7969849206241004863510) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3293473)) (node (node (lf 158331889238032) (lf 1026922977138868282) (lf 158331889238032) (lf 158331889238032)) (node (lf 56630687948871) (lf 1044959923018727518) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 855775192826708006) (lf 136904835916005) (lf 136904835916005)) (lf 3244369))) (node (node (node (lf 13624270987) (lf 14227767303) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052884082704) (lf 846754799298215950) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 1728691)) (node (node (lf 84023517438318590189256710) (lf 125355869110316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617260679318) (lf 846758100450377748) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917328870719638) (lf 8560226080294565445652) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389599345)) (node (node (lf 18144022454287) (lf 138550545711156) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672799) (lf 1022431476434206768) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 6494001596149522546714) (lf 140202699612367) (lf 140202699612367)) (lf 3506479)) (node (node (lf 88255274414894044227608580) (lf 119860458373196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1777861) (lf 7674566187574735667212) (lf 1777861) (lf 1777861)) (node (lf 1958125) (lf 7969849220534656024624) (lf 1958125) (lf 1958125)) (lf 3359067))) (node (node (node (lf 43433863667727) (lf 98966650126366) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 9298194966416557129828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8043744303020015894674) (lf 6124994653782087483412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800663)) (node (node (lf 5972959257) (lf 12482723886) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1022424877619511318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 8191075027137100775446) (lf 51133398212635) (lf 51133398212635)) (lf 3326217)) (node (node (lf 52228882882575) (lf 117659958689846) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685025441) (lf 1130507972691607612) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 7969741125347505913888) (lf 1892579) (lf 1892579)) (lf 3326265)) (node (node (lf 88859811120682653817520134) (lf 9298276018015710412876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 8191201122429109239820) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 936856480001851448) (lf 8389533805) (lf 8389533805)) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 136353669906516) (lf 3154468899) (lf 3154468899)) (node (lf 8707854107422429315212) (lf 7969669057857863204878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 8191327250706466537534) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 138549069316126) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1022413881831981068) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7674584206371291693076) (lf 119311307415701) (lf 119311307415701)) (lf 1007675)) (node (node (lf 10805797013) (lf 16643981358) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 1022424878290599968) (lf 12685107381) (lf 12685107381)) (node (lf 68725718556749) (lf 846759197344727062) (lf 68725718556749) (lf 68725718556749)) (lf 3277079)) (node (node (lf 122606218043535) (lf 117660227125306) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565911115702276) (lf 1022435875822960708) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1071984270166999206) (lf 7010510435711887654948) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3260743))) (node (node (node (lf 204817) (lf 3506557) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 9298194958719975735382) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439694991) (lf 7305631307199385174030) (lf 122609439694991) (lf 122609439694991)) (lf 974947)) (node (node (lf 10182981059645284720644) (lf 100067101294636) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 1022425976594284558) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215052822) (lf 1044916484390191124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548160517701820)) (node (node (lf 12684796045) (lf 9371783757939645825076) (lf 12684796045) (lf 12684796045)) (node (lf 139100905971885) (lf 846767996055027750) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 8117450180428713984022) (lf 52232909938719) (lf 52232909938719)) (lf 3309861)) (node (node (lf 1335331) (lf 1116994970223247418) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 5534689831825006821388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 7010609516003201613862) (lf 136355080093924) (lf 136355080093924)) (lf 3473749))) (node (node (node (lf 1155085) (lf 16643981319) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 139653278580836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 7010609502809062080526) (lf 6107603027) (lf 6107603027)) (lf 8121131093)) (node (node (lf 117658348609682) (lf 138550008840236) (lf 117658348609682) (lf 117658348609682)) (node (lf 31339772813337) (lf 1022425976996937748) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691900403601495457816) (lf 7010456384819777716246) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3293443)) (node (node (lf 34636831121431) (lf 9150611980239078457396) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325179) (lf 103360737280056) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 7674638252865355120666) (lf 140202699579551) (lf 140202699579551)) (lf 3424565)) (node (node (lf 125906229502117) (lf 13691125836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908953) (lf 7231916387398939181068) (lf 1908953) (lf 1908953)) (node (lf 1941675) (lf 8117504237917893689392) (lf 1941675) (lf 1941675)) (lf 3490139))) (node (node (node (lf 113260302033034) (lf 8412553054010376405022) (lf 113260302033034) (lf 113260302033034)) (node (lf 1466419) (lf 9372063007504822370404) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 7231799298206673846292) (lf 51133264076821) (lf 51133264076821)) (lf 7986667575)) (node (node (lf 50031738707987) (lf 13690830894) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559987) (lf 1022438071759241238) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357895706) (lf 747680005273993238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260685)) (node (node (lf 86441664369572064459407374) (lf 125356540198966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 104466222547104) (lf 936852083230507068) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731139018789) (lf 7674638256163890004000) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)) (node (node (lf 126456052375714) (lf 119860592590926) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698504331) (lf 8191291194421656813580) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 1044956066809086008) (lf 7315693645) (lf 7315693645)) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9371981933915436531796) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 6493947546356924235790) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 8191345268403510935620) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 9150620975343705309214) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 1022421578413490188) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 7010510426915794632724) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056379)) (node (node (lf 10403094669) (lf 1144039658134208558) (lf 10403094669) (lf 10403094669)) (node (lf 103916399665325) (lf 1022413883442593828) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853205) (lf 990874387568066582) (lf 14832853205) (lf 14832853205)) (lf 3408159)) (node (node (lf 8191075032088930599054) (lf 9298140900131284402234) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377182403) (lf 1022438074980466758) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 7674692301558441803812) (lf 62129454243941) (lf 62129454243941)) (lf 3440973))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 14630649946) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 8191075022739054264334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811059)) (node (node (lf 14295670933) (lf 112161729380396) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 990869989991612430) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 7305766418486741418004) (lf 122610110881943) (lf 122610110881943)) (lf 140203773386943)) (node (node (lf 846764701211852940) (lf 116560312827956) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 1022425978204897318) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 8191345243114743496726) (lf 69825364418639) (lf 69825364418639)) (lf 3326247)) (node (node (lf 11476983971) (lf 9372062984415078187066) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 7674512144379207122956) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 8117423167627042734118) (lf 892971) (lf 892971)) (lf 3473751))) (node (node (node (lf 9887797121270329483268) (lf 138546787516423) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 139653412798566) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698586323) (lf 8191210130727875624974) (lf 14698586323) (lf 14698586323)) (lf 8389566517)) (node (node (lf 1677910037) (lf 954862082686615598) (lf 1677910037) (lf 1677910037)) (node (lf 94300641405253634983526424) (lf 1022401787874983958) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043093) (lf 8559982887014198624278) (lf 136903762043093) (lf 136903762043093)) (lf 3514795)) (node (node (lf 52231030448159) (lf 1116991671688364084) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911309471) (lf 124807723647032) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144036915530088606) (lf 1044919782925074458) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3424567)) (node (node (lf 1026919682631049378) (lf 8486529206778466173004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6107537483) (lf 855760899175546892) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 8560280138883256778800) (lf 1958059) (lf 1958059)) (lf 3318163))) (node (node (node (lf 1140973581) (lf 9371783745845017919518) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 9298276032309361573990) (lf 3691405347) (lf 3691405347)) (node (lf 64327672045589) (lf 8117243013746342936596) (lf 64327672045589) (lf 64327672045589)) (lf 8121032761)) (node (node (lf 10671579283) (lf 113257214492718) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 1022408385213284378) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 88521357582479) (lf 138550679928886) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 990895278759051324) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 972865486348288032) (lf 128108474179749) (lf 128108474179749)) (lf 3309885)) (node (node (lf 3288670247) (lf 136353267253326) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7231790287708884205582) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8560145037491505184828) (lf 7315497005) (lf 7315497005)) (lf 3309929))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 117661971955796) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 6493929531958414721038) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484269) (lf 8191291220809935880252) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 116558836432926) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1022395190134030348) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 693635710233821204) (lf 119311307530437) (lf 119311307530437)) (lf 2040040)) (node (node (lf 14698111123) (lf 117655261069358) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 1022425977399590938) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029609626) (lf 792716001547780118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925)) (node (node (lf 87421577519247) (lf 918836586081779770) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1022425979815510078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8191201133424225517600) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 7674539167076483022862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913489)) (node (node (lf 14161240211) (lf 7822230229749414133804) (lf 14161240211) (lf 14161240211)) (node (lf 103366241173668) (lf 1022439170599796748) (lf 103366241173668) (lf 103366241173668)) (node (lf 52232775720983) (lf 846758097833099284) (lf 52232775720983) (lf 52232775720983)) (lf 8389500989)) (node (node (lf 14832607387) (lf 138546787516462) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 1022424878559035428) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 8191201127926667378710) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 1297054836638023696) (lf 138550948364346) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1026937276964839618) (lf 1044959922616074328) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13282196222757368004648) (lf 7674638259462424887334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457359))) (node (node (node (lf 10403029131) (lf 12080021511) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 9298194960918998990938) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434513) (lf 7969786151448175050766) (lf 62127843434513) (lf 62127843434513)) (lf 2056371)) (node (node (lf 47830836371475) (lf 963864885774172204) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 1022408384810631188) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176198) (lf 7674737328758622568468) (lf 999917878962176198) (lf 999917878962176198)) (lf 8523849849)) (node (node (lf 990895282853150860) (lf 126455917625396) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705567) (lf 1022420481317765168) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 7674566195271317061658) (lf 122610245099727) (lf 122610245099727)) (lf 3408175)) (node (node (lf 55528894341157) (lf 954875278705459276) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777863) (lf 8191029985643268849676) (lf 1777863) (lf 1777863)) (node (lf 811051) (lf 990888681219227696) (lf 811051) (lf 811051)) (lf 3277145))) (node (node (node (lf 1171471) (lf 10603577374) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8560289127390813863950) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 3825410069) (lf 837769590141796398) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487963) (lf 1022413882503069718) (lf 33539064487963) (lf 33539064487963)) (node (lf 52233044189211) (lf 7674566193072293806102) (lf 52233044189211) (lf 52233044189211)) (lf 3227913)) (node (node (lf 52228882915343) (lf 112162400469046) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341489) (lf 127558583386168) (lf 12819341489) (lf 12819341489)) (node (lf 811075) (lf 8560289133987883630618) (lf 811075) (lf 811075)) (lf 3227961)) (node (node (lf 56628540203047) (lf 9150621000632472748108) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1044912086343680012) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 936853181466918968) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 7231799294908138962958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 7969885257028256448574) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 126454441230366) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1022405085738827788) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 8560009907512451268628) (lf 117112149942421) (lf 117112149942421)) (lf 1024123)) (node (node (lf 102815008776339) (lf 15301640238) (lf 102815008776339) (lf 102815008776339)) (node (lf 1423171021246464044) (lf 1022407286104293408) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 51133398294605) (lf 7969786155846221561878) (lf 51133398294605) (lf 51133398294605)) (lf 3162391)) (node (node (lf 122606218076303) (lf 9298086856935755857978) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940561512599404548) (lf 1044959920871243838) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563297027211302) (lf 8191327234213792120864) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 720654009463209998) (lf 122609573945487) (lf 122609573945487)) (lf 958563)) (node (node (lf 10182836929063844724740) (lf 9150395803058917769260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366241058964) (lf 1022413881966198798) (lf 103366241058964) (lf 103366241058964)) (node (lf 52232641372183) (lf 936830091722686484) (lf 52232641372183) (lf 52232641372183)) (lf 139105000063164)) (node (node (lf 12684894349) (lf 100067638165556) (lf 12684894349) (lf 12684894349)) (node (lf 16980091053) (lf 1044959919126413348) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 8117423158830949711894) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 1297054836638023696) (lf 9150611983537613340730) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12027664488512300269574) (lf 5903597691702104670220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257893) (lf 936839987327336486) (lf 15638257893) (lf 15638257893)) (lf 3260753))) (node (node (node (lf 11476885643) (lf 917509) (lf 11476885643) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 15301738596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027440332) (lf 855761998687174670) (lf 14027440332) (lf 14027440332)) (lf 137454121795762)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465886920854) (lf 1022420479438716948) (lf 104465886920854) (lf 104465886920854)) (node (lf 1777753) (lf 5903651740395191353366) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 34636831121435) (lf 139650057355316) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216607263) (lf 1022438073504071728) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610245034143) (lf 747682204297248794) (lf 122610245034143) (lf 122610245034143)) (lf 3522863)) (node (node (lf 99517413499043) (lf 9298140910026889052236) (lf 99517413499043) (lf 99517413499043)) (node (lf 1908933) (lf 8191075021639542636556) (lf 1908933) (lf 1908933)) (node (lf 1941731) (lf 7674728336952530599984) (lf 1941731) (lf 1941731)) (lf 3391835))) (node (node (node (lf 81605370651179753903570950) (lf 8412526032412612132894) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11216124826914795094032) (lf 9371981942711529554020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 675621311724306452) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 5973155865) (lf 102262098051118) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 1022425977131155478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909840411) (lf 8560009908611962896406) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 86441664369572614550798358) (lf 8486466144289054965814) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104466222547104) (lf 882808887701962812) (lf 104466222547104) (lf 104466222547104)) (node (lf 1859779) (lf 8191102054232423186464) (lf 1859779) (lf 1859779)) (lf 3359035)) (node (node (lf 127005875298467) (lf 116562057658446) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 8560136003903971360780) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 990899676335603768) (lf 7584194637) (lf 7584194637)) (lf 3424615)))) (node (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 138552693194836) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 8117243010447808053262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 8560262132181328658494) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 139648580960286) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 124803965452300) (lf 33538930286629) (lf 33538930286629)) (node (lf 990910679573217476) (lf 8560027921910960783380) (lf 990910679573217476) (lf 990910679573217476)) (lf 2072827)) (node (node (lf 10805797005) (lf 16912449582) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 990879885596262432) (lf 12685107373) (lf 12685107373)) (node (lf 1567320846287667276) (lf 855766396733685782) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3326231)) (node (node (lf 122608365592727) (lf 963872582355566650) (lf 122608365592727) (lf 122608365592727)) (node (lf 14295802051) (lf 1022438074846249028) (lf 14295802051) (lf 14295802051)) (node (lf 1044962122311188646) (lf 855774093315080228) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3293511))) (node (node (node (lf 335889) (lf 3539325) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1135024762163953750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 7674566188674247294990) (lf 122609439662223) (lf 122609439662223)) (lf 974931)) (node (node (lf 12147925139) (lf 102266124582956) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1022431474152505358) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 7010609506107596963860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 14832279693) (lf 112162266251316) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 1022420480646676518) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 8191237156723686408214) (lf 69825364451407) (lf 69825364451407)) (lf 3162407)) (node (node (lf 2617548835) (lf 1135009369001164858) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 5903624713299868942348) (lf 15503843527) (lf 15503843527)) (node (lf 893027) (lf 8560136018197622521894) (lf 893027) (lf 893027)) (lf 3490133))) (node (node (node (lf 42334217707533) (lf 17046683653) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 15435956326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 8117414147233648443406) (lf 6107619411) (lf 6107619411)) (lf 8121131061)) (node (node (lf 117659959222418) (lf 139649520484396) (lf 117659959222418) (lf 117659959222418)) (node (lf 66524279136309) (lf 1022431474555158548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486510616) (lf 7231817313704694988822) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3326211)) (node (node (lf 52229017165847) (lf 1035926877858742324) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819292319) (lf 124807186710584) (lf 12819292319) (lf 12819292319)) (node (lf 140202699514015) (lf 7969786158045244817434) (lf 140202699514015) (lf 140202699514015)) (lf 3473717)) (node (node (lf 98967590576290) (lf 136353133035596) (lf 98967590576290) (lf 98967590576290)) (node (lf 1044953874766020804) (lf 7674638245168773726220) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1958115) (lf 8191291214212866113584) (lf 1958115) (lf 1958115)) (lf 3539291))) (node (node (node (lf 13825597578) (lf 837756399626174494) (lf 13825597578) (lf 13825597578)) (node (lf 3691421747) (lf 9372081021903331885156) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 7305586274501646270484) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 50031738707979) (lf 112157702848558) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 1022439171270885398) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 6936723451720333836310) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293453)) (node (node (lf 88521357615255) (lf 126456051843126) (lf 88521357615255) (lf 88521357615255)) (node (lf 12752126112) (lf 1022431477239513148) (lf 12752126112) (lf 12752126112)) (node (lf 107598678076773038304280644) (lf 8191147090228696973344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)) (node (node (lf 15436529831) (lf 125358150811726) (lf 15436529831) (lf 15436529831)) (node (lf 8043708269824413548682) (lf 8191345237617185357836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 7969849227131725791292) (lf 7315693613) (lf 7315693613)) (lf 3178857)))) (node (node (node (node (lf 106663500726410) (lf 3408249) (lf 106663500726410) (lf 106663500726410)) (node (lf 12550774955) (lf 1117009263874408532) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 693632411698937870) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 8191345275000580702288) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403111059) (lf 11543101484) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1022424876948422668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679573102740) (lf 8560036929110215540756) (lf 990910679573102740) (lf 990910679573102740)) (lf 2072701)) (node (node (lf 12684845205) (lf 126451354222638) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 124805576065060) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053766861) (lf 999881586957025302) (lf 139103053766861) (lf 139103053766861)) (lf 3473695)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867589) (lf 1022439174492110918) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 8117423166527531106340) (lf 66527500755045) (lf 66527500755045)) (lf 3457357))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781587041621250719886) (lf 8560009904213916385294) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 679987)) (node (node (lf 116560313360530) (lf 9298077842039919706156) (lf 116560313360530) (lf 116560313360530)) (node (lf 93696104730989123407855654) (lf 1044959917650018318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 7674701299961603538964) (lf 119311441649815) (lf 119311441649815)) (lf 140204511707358)) (node (node (lf 990879889287708812) (lf 954862084565925940) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638576148511) (lf 1022431475763118118) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232641437727) (lf 8560289131788860375062) (lf 52232641437727) (lf 52232641437727)) (lf 3260715)) (node (node (lf 12013854883) (lf 9372080998813587701818) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8191020978444014092300) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 8560145025396877279270) (lf 909411) (lf 909411)) (lf 3490135))) (node (node (node (lf 11610988683) (lf 6862963501421172195358) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 16643981424) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916739) (lf 8560145012202737745934) (lf 14295916739) (lf 14295916739)) (lf 7852564565)) (node (node (lf 2214797335) (lf 12080021550) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 720658410395402262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 6493974572352735019030) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 17044242358287) (lf 1144013269855240244) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866551) (lf 124807857881144) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530023070) (lf 7010609509406131847194) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473719)) (node (node (lf 125356406571173) (lf 1026932872743518284) (lf 125356406571173) (lf 125356406571173)) (node (lf 5302214723) (lf 882782497342423052) (lf 5302214723) (lf 5302214723)) (node (lf 1859787) (lf 8560289146082511536176) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 2214731791) (lf 112160789856286) (lf 2214731791) (lf 2214731791)) (node (lf 3691405331) (lf 9372063008604333998182) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 8191029990041315360788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8120901689)) (node (node (lf 10671579275) (lf 1135020364117164078) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 1022413882771505178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 7674593214670058078230) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 105014166282391) (lf 139650191573046) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 999902478013808700) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 999887084515164192) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3350935)) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 7674512145478718750734) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 8117450201319434911804) (lf 16980484325) (lf 16980484325)) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 963886876006727764) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 675618013189423118) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 8560226102284798001212) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 117658348077086) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 1022398488668962828) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 720657307998093332) (lf 119311307530389) (lf 119311307530389)) (lf 2040024)) (node (node (lf 12550627467) (lf 1135024762163740718) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1022431474957811738) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 6936768487716607623190) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 105014032031895) (lf 9298077849736501100602) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 1022431477373730878) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7674701306558673305632) (lf 57731273252903) (lf 57731273252903)) (lf 3260741))) (node (node (node (lf 122887) (lf 3219847) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 14362214486) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 8117261024846317568014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584161873)) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366241173652) (lf 1044959917515800588) (lf 103366241173652) (lf 103366241173652)) (node (lf 65426915254343) (lf 855765297222058004) (lf 65426915254343) (lf 65426915254343)) (lf 8389369917)) (node (node (lf 10805747853) (lf 139646433361966) (lf 10805747853) (lf 10805747853)) (node (lf 1548469) (lf 1022425978070679588) (lf 1548469) (lf 1548469)) (node (lf 16980353237) (lf 8560136009401529499670) (lf 16980353237) (lf 16980353237)) (lf 3244321)) (node (node (lf 1297054836638023696) (lf 139650460008506) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1630279) (lf 1022439175968505948) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 8560081975002093977638) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490127))) (node (node (node (lf 10403045515) (lf 102262098051077) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 1135026961187209306) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 8191147080333092323342) (lf 62127843418129) (lf 62127843418129)) (lf 1859795)) (node (node (lf 47832447049751) (lf 119858310889516) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465887019174) (lf 1022413882368851988) (lf 104465887019174) (lf 104465887019174)) (node (lf 999917878962176150) (lf 8191246162823429537812) (lf 999917878962176150) (lf 999917878962176150)) (lf 8523849841)) (node (node (lf 1302559) (lf 12080513076) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 1022424879364341808) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699612375) (lf 8117288053041151606810) (lf 140202699612375) (lf 140202699612375)) (lf 3440943)) (node (node (lf 88253503491431971867082756) (lf 117661435084876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908935) (lf 6493947545257412608012) (lf 1908935) (lf 1908935)) (node (lf 614443) (lf 1044931877552980016) (lf 614443) (lf 614443)) (lf 3293529))) (node (node (node (lf 25840603766799) (lf 1144001175226794014) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 5903633724897170210836) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 5972893717) (lf 12214255662) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 846759199962005526) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 7969714098252183502870) (lf 51133398278219) (lf 51133398278219)) (lf 3260681)) (node (node (lf 52231030431771) (lf 116560447045686) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819341473) (lf 855787289937690684) (lf 12819341473) (lf 12819341473)) (node (lf 811043) (lf 747685502832132128) (lf 811043) (lf 811043)) (lf 3277113)) (node (node (lf 88858040197222780681601030) (lf 1135019264605814860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 7010609501709550452748) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 990896377800671288) (lf 1941613) (lf 1941613)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 126458065109076) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 7305586271203111387150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 8560226103384309628990) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 10604118046) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1022407284762116108) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 738671706507608084) (lf 121510599237829) (lf 121510599237829)) (lf 1040507)) (node (node (lf 102815008776331) (lf 15435874350) (lf 102815008776331) (lf 102815008776331)) (node (lf 1423205656064114740) (lf 1022413883174158368) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725718605909) (lf 8191147084731138834454) (lf 68725718605909) (lf 68725718605909)) (lf 3211543)) (node (node (lf 122608365592731) (lf 116560715481146) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 1022425980218163268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777063) (lf 8191345248612301635616) (lf 131407277777063) (lf 131407277777063)) (lf 3211591))) (node (node (node (lf 139271) (lf 3441021) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 8486529212276024311894) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439695047) (lf 6936696425724523053070) (lf 122609439695047) (lf 122609439695047)) (lf 958547)) (node (node (lf 10182981044251920580612) (lf 9297969755648862617644) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 846754801915494414) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 972858889278521364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104999932092)) (node (node (lf 14832377997) (lf 102266661453876) (lf 14832377997) (lf 14832377997)) (node (lf 2072765) (lf 1022413883576811558) (lf 2072765) (lf 2072765)) (node (lf 52232909938767) (lf 8191210135125922136086) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 158331889188880) (lf 9371972912422530613306) (lf 158331889188880) (lf 158331889188880)) (node (lf 12027736546106338197510) (lf 6493893502061884063756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 990883183661088806) (lf 16712016103) (lf 16712016103)) (lf 3375445))) (node (node (node (lf 13624369291) (lf 917511) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 136354743648356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 990869989521555470) (lf 1728595) (lf 1728595)) (lf 8389599349)) (node (node (lf 118209782210711) (lf 11543642156) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 1130507970007253012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 6493947550754970746902) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 52229017165851) (lf 8486529193584326639668) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325111) (lf 1022439173015715888) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612319) (lf 792718200571035674) (lf 140202699612319) (lf 140202699612319)) (lf 3211569)) (node (node (lf 125905692565667) (lf 125358016593996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777873) (lf 7674584201973245181964) (lf 1777873) (lf 1777873)) (node (lf 2056429) (lf 8117450194722365145136) (lf 2056429) (lf 2056429)) (lf 3440987))) (node (node (node (lf 113810124955787) (lf 100066161770526) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914660876304) (lf 1135032458745348196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 6936651393026784149524) (lf 48933972369429) (lf 48933972369429)) (lf 7986798679)) (node (node (lf 1269787) (lf 1135009369000722478) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1022431474689376278) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 7010501420816051503126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 86441664369572614550798350) (lf 9298122883533751631926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12752224432) (lf 1022424880169648188) (lf 12752224432) (lf 12752224432)) (node (lf 1859747) (lf 8560036935707285307424) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 12215181474) (lf 954876378217087054) (lf 12215181474) (lf 12215181474)) (node (lf 13893197963) (lf 8117423153333391573004) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 990900775847247928) (lf 7584194605) (lf 7584194605)) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 3154468875) (lf 139652204838996) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 8559964868217642598414) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8191345265104976052286) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 8486529181489698734110) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 846753702403866636) (lf 33538930286613) (lf 33538930286613)) (node (lf 990910679573217428) (lf 747678905762365460) (lf 990910679573217428) (lf 990910679573217428)) (lf 2089211)) (node (node (lf 12684894363) (lf 17046683694) (lf 12684894363) (lf 12684894363)) (node (lf 1548475) (lf 1044959918857977888) (lf 1548475) (lf 1548475)) (node (lf 121510733455565) (lf 882787994900561942) (lf 121510733455565) (lf 121510733455565)) (lf 3162395)) (node (node (lf 122608365592719) (lf 9298122885732774887482) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747289283) (lf 1022439174357893188) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 936838887815708708) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342663))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 125358956118106) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532684431) (lf 7969714093854136991758) (lf 131405532684431) (lf 131405532684431)) (lf 974899)) (node (node (lf 14295408787) (lf 837764096207568940) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 972855591482097678) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 7674692292762348781588) (lf 119311441748119) (lf 119311441748119)) (lf 8523604031)) (node (node (lf 14832607381) (lf 113261777895476) (lf 14832607381) (lf 14832607381)) (node (lf 16980091053) (lf 1022421580158320678) (lf 16980091053) (lf 16980091053)) (node (lf 52232909873183) (lf 8560226081394077073430) (lf 52232909873183) (lf 52232909873183)) (lf 3211559)) (node (node (lf 11208532131) (lf 1144016568390123578) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 6493920523659648335884) (lf 15503909063) (lf 15503909063)) (node (lf 1007725) (lf 7674701309857208188966) (lf 1007725) (lf 1007725)) (lf 3408215))) (node (node (node (lf 9887652990688889487364) (lf 17046683655) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 136354877866086) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 8191201123528620867598) (lf 6107586579) (lf 6107586579)) (lf 8389566565)) (node (node (lf 117659959279767) (lf 9371981911925203976236) (lf 117659959279767) (lf 117659959279767)) (node (lf 66524279119897) (lf 1022439171136667668) (lf 66524279119897) (lf 66524279119897)) (node (lf 1549304248486494232) (lf 7674539171474529533974) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3416479)) (node (node (lf 34636831121423) (lf 9150620987438333214772) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325175) (lf 138001326243896) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530088654) (lf 8560081968405024210970) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3522869)) (node (node (lf 125355869642914) (lf 138552156323916) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 8117360102938608271372) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 8560226095687728234544) (lf 2056431) (lf 2056431)) (lf 3277149))) (node (node (node (lf 13825720463) (lf 9150422816960100646942) (lf 13825720463) (lf 13825720463)) (node (lf 3959857203) (lf 1117019159479058534) (lf 3959857203) (lf 3959857203)) (node (lf 64327403610133) (lf 7674521155976508391444) (lf 64327403610133) (lf 64327403610133)) (lf 66528305946681)) (node (node (lf 10404224882845061103626) (lf 13825065006) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 1044959918186889238) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 7010510428015306260502) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162383)) (node (node (lf 88521357615247) (lf 12214730806) (lf 88521357615247) (lf 88521357615247)) (node (lf 12617908384) (lf 972880880249536572) (lf 12617908384) (lf 12617908384)) (node (lf 107598678076773038304280612) (lf 8560081971703559094304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 126456052375714) (lf 126457662455886) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 6493920524759159963662) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 8117423179721670639676) (lf 8389501005) (lf 8389501005)) (lf 3211625)))) (node (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 1144030862041284692) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 7010456380421731205134) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 8560280156475442823248) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 94565516558380) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1022425976460066828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 7231916391796985692180) (lf 1761367) (lf 1761367)) (lf 8389566557)) (node (node (lf 14832328853) (lf 1135033558256893998) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 846766896543399972) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1044917583901818902) (lf 14832853197) (lf 14832853197)) (lf 3490079)) (node (node (lf 8191210140627843104910) (lf 126456320278586) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369609413) (lf 1044959921408114758) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 8191210142822503530532) (lf 66528037642343) (lf 66528037642343)) (lf 3490125))) (node (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 138553095848026) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 747675607227482126) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 675621314609987604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 7969849205141493235732) (lf 122609976631447) (lf 122609976631447)) (lf 140204511707326)) (node (node (lf 990895282853200020) (lf 9150539922645040398388) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705591) (lf 1022439172344627238) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 6493974574551758274586) (lf 69825364418591) (lf 69825364418591)) (lf 3309867)) (node (node (lf 8338730055520019054755) (lf 113263388508236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865442498) (lf 8559955859918876213260) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 909387) (lf 846773490995888176) (lf 909387) (lf 909387)) (lf 3178841))) (node (node (node (lf 13758472331) (lf 94568603549726) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 16912449648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 8560226076996030562318) (lf 14295916691) (lf 14295916691)) (lf 7852564533)) (node (node (lf 3825410071) (lf 1026919677798285358) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1022407285433204758) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 720658407509721110) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 34636696870935) (lf 9372080995515052818484) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 124808529051704) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915261587614) (lf 8191210137324945391642) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3522871)) (node (node (lf 1368103) (lf 9150611993433217990732) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 936825693676175372) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 855787287454646328) (lf 1859755) (lf 1859755)) (lf 3375461))) (node (node (node (lf 3288473615) (lf 918821192918990878) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 9372081023002843512934) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 8559964871516177481748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 66527500640313)) (node (node (lf 12550660251) (lf 14227767342) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 846761398985261082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 7969741119849947774998) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 122606352326807) (lf 8486529194683838267446) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161584323) (lf 1044938474623098940) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040484) (lf 1044923081459957792) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3547567)) (node (node (lf 7046766631) (lf 139651802185806) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 8191020979543525720078) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 8191237177614407335996) (lf 15906676941) (lf 15906676941)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p25050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4427a45778ac215da2bcc5610af1338e2b68ce29d4f181c7544e4b8d36392a74ec6951d4d39ce34c8e9c9ce31a647394e2b8d3639c2360c6970d811afe34b86be8d7b1a5c35e46c38d2e1b0a282c6990a09140e34c850286031a6c18045098d321422280c6990a01141e34c85069c471a64711451d8a3a391a357c6950d5d06fe2b781be870b15b41c245978ad6165a2bfc5690afd16062b485808b2b15ac2ca45938ad6164a2c8c56b0b210be634d82f885f71a6c17d42fd8d360bf217fc69b05fd160e2b485828d631a5435846ad8d2a1ab2355c6950d55266e346899a94931a3452446cd8d3238aa232c6991d79012e366800e809301c4024804b0bc9118e2ef82230442193423184650039368e2ef85dd00a23a7a683cda31b7e0ad468343f5803200441fa4f17828a04fc78ac04500c53c4e025807293371a44349899a846b17d40e2823494931a443478a489e2315842b18a6a9e1f136c3434d4388b21262671c3c507960e12664c45b0c99331e6648bff0836331a618cc3119c605746a14d479a8e33a40ae8c389e1b137c3414f0b8ac6185c33881e50b151d6e06388210eb60afa3aac29d046a1d543a1c80d0e853c261ef8e329e0f07946d54e39842a38e2782c26504b93a2e1eb8e8a8f4b20343d24f038d26085419d82e89e03116c24d47418fc620843a04eff8e921dca729ce530c7d3a6e30b867103ca3a6c1304ef380723bcc02d4efd869e0b1a3f2c80d0fc93bee39481ac8dcb206c37280389dc30c9c153470d904a1c32408c82d102218fa388c1a71dc21c4277cc089035d3bde3e08703904e1c0a45ac307116922c6458830711713bd601c80571de73b6c3714ef18e4e06ba777ca090a26272a776c5110a1e270a775c091019527c64f889ff0a5e28b24f8c5310a6a27c273aca3f13ae143450a46ef9cea1bba774c8210eb53b9e32f88139042204c31f47c390361f0a772c7230def209437b4ee38f863b8640d87269dbf1fbc3b94edd8e4e069a747c66f095e3a3c2c447a98f523b6e41386ee9db3068c1bb4ed79c761d62373c0390dce1f1276ac21106120bb2769c0df01da12c2359c6950a4e1aca768cebd0a0e17942348467043e086c00e4e4b81fe392a767c28f051a0f92766c69104f203c472284f10eef1ddc3bf87d49d971a5c30f86be9d7719cc75d4e838d323a0a764c6950a4e1aaa3dcc8210f71388e22d8e229003183c22085c91002108a3d3c7dd0f4d3b1e3bf87769d8b1d743f7c80d0fdd3a2e2e48e8b0ee53a26349833f1d113b0e3498279067a0ba2760ce5110513afe34d86ac9d23158c7484ebd8bba191c2834ebb818e0b0275cc3ab0b113ade34d8287069e0c0275ac3e3081538ae1f3845b0a2e141a714c69b1c520bfc715828d051e3a82759c69b0d5d1c5e41287169d631ca4757c6e7007138a634d85e30442088c7144ead8e4e1d9640d87649003200441687a08f8f1f1c3b4c7db0ed124fe22a84b0900b20142e443e98d36192c146828f07d21422415c659127d1b5e36b882a9d570e8c205435b81fe0d6a754c21d063e018412847cb90721f2a753c5270d5d3926191869b0c0614a4358445f8d36392222ec09d01b10d6e34d828706b60bea1f7c45d08be00721f5c3ef07d600722c6c5630b193a962b58621077a165a734c3e31cd11ffe2b5856f03e11b7e36f87ff0b9138b62e4825d100220b43a247d38fa638b472d46db8db61f4a751c06104a51f3641687cc9d430fcc1f4c3f100390f961f483e50039393e72787cc9d3f15b42b7801c9d3b11842a485088f3b20343ce4e698c0e39a23b7c4530a1a13ba3a6c5690c0239a236cc0cf0591107e2b1876f0ee61b5c36c87450fd62014131858d083e17222ebc287062e175a36ec6dd0e993a6e2c58e998e8e1fb641087ec9d2f085412e4e95841e099c12e4e379c6e1722749c32d1cb93a461d5858c9d1f1fbc40687ba8baf176c2eb834f05f13a362e487d11d1720344024e8984f20ba2743c21504f20bc2742c4610a92033c2654e838a321aaa6eec62b0c4e3772740c7cb107220a23a4c80d0e9139fe3a4880d107d39f604c80bc8dcf202c373458f8b1e07c273dc1b703b139e60718093015a06a473bc7031ceb209c3924e7388c2140a018c035006200fc02b4e7185020be2737c27f059139b60db81d69cd739a42f28699022110be2178e2587820f0c205442f885e3892734c69b043a17926c5c6290c56362a733c56b1ccb1a5c326472f904e1cba731c1b703e51e36412878c9cc30bc40b9876f105a1c6a72fc68d0eda13cc17587cb0c621b7c41486a88edb1a343b687750dbe1b6c41487d309e213cc31785b90d5105be1a0806b02dd397634a85fd0d59396e347866d06961ae272cc6590d1e19ac2288e578b6a1aa441486df0eda203c17485c50c7d16d62da85bb1cab18fc1748e53902620843b84e5190721db2727c6d71075389e71385089c9b1a6c725c21d062a0bf22bec5690af9392617e85d30d65391e34a86030d65391607882f09c871a64230854507da1402720c69908c215141f685089c7f15a41d185829c7b20ec71dc82d0edd38e613b82e89c6f20b44004e35850e0a340f94e338d22114c28784ee9c631a4407882ec906f20e441b4e2f81760a9a716c6db108138ae283864b05fd38a62838e2788ce11a400e4e2587020efa711c5190a01) (q (ReplayFast.packedGroup 6 0x3c8613c8f7e920b265448280f10edd24e63468f210cb624e2790cf911e66262c4ca8f93136125062fb8f2092733e4449c894112aa3e4e06383ab09693e4633886731461031644780c514bd3e3e3ea86db1d8e210440a85c11cb51f4e078881b09e217043e94f3588a619b413a86610b7a3cd427740c5818a28ea719c1d30afd0316062855b149229847c689771c663c3c5084e338cda142c32c84531e6626847c2894704ea16f47198f358b7e170c79a8e5a8b7b19b43e786db102621042de8e5a9f1b1b1452e4f8b8ce207947858ec59d8a0af27c4c30b0d513e1e2b1867110253e1618b869b0502118c153811f05fd3e0e52e8f818d8a29827bec0bb09313dee11182fc939313cc27883db08aa27227bbc3df07b627027bac21106123b0a7a1c06b0c3a097a799c0f104f23dea758caf11e852876327865914390316062888e923b3ac40d240c594763df4765850b12ee0314292891d122203c434882150ede206c52f89d314aa1dcc31c85f707b6185c3fe491d922226841a38ecb062e3e0452a89f90d7e079403585db05fa0be478c8e35188103167be8ecb0a1625dc7998f75124a3dd407882790d22240448e865908a6158c33880c49e673df452f89110d22142c4bb83471e660c5c7bb4f818c461afa799c6911d96142c4bb86bf0bb618243118f811e960be44a38273142229544fc866108a63a3c2b186711e653e061a389911362262c74781e500d61f443a4826104ca0dba7beca3b06a6266c28589771efa14944d0891113a603c41ed87778ede1ddc2794f7f84ea24c249fc0c7127d3df61a9850b1ef225da7bdc81b09e217147994f79934224447bacf7514213dde181832706563ddc13c80f11ed93dde4c88931116e196422982750bf21aa441487cb1c663a3c2e1898b0e7e154433989949eeb0854229881a9ee7178c1284a0788aa114c5034f71818e19cc49f4f6f87be01ac30e84249edb1db41754f6b87c615627b4c5cb0d7d3d9e0f28db29ecb02ec0a24f29863e3ca2630cd3902a23182237c46f10253d8e38186e09ec3074c7afc6010b053d761f384109eb7181419bc3370d613d66228847c9eaf087417c4f5587ce147c283445f8646117a7a9c06108253d4610e8e2a9e9f08847a6c22307dd3d2e1898e2a9e93187c35e44118c0e018420845ab88b6125225cc5ab0d0612e40de85949e8f042c18b8e289e8b0e9c2cb45178a2e0f4c7684f438f7a201a7a0c65108aa133c7304f3f8c3e0f141e98590837b06f40f7403987161df401c4f3d8bfa1aaa79dc04908790e7e2ff839f0af93ce61978f378a421aba79ac81110753cce36d88069cc30e247304f31808e01c2797c6851e5b0f4c3434f2b89be1a1a794c21d05fd3c9e22a84cf1c6612be25787b90f9d1d463a886e284db1b8c3a8826c9e4b1674713c5f31c4d39862868e610b113c8e41d87cd0b113c8674086a89e3f17e43544f1d862e0be228bc45b0a2e0e8c24a4eab8bfe3aaa78dc6030d553c6602380729dfb116c2804ef388fa3bae3da87e69dab0cbc72e4ed18bfe0e8c2be4e9587be3a547194ecd8c06148c3554ebd8a52391a75cc6030a521aaa751c4550a223a6e1ed84ee9d2b1f443d284249d1f114c743c3df09dd398623e87b10f9d395e04e80d09c8b1b8c71cc75104dd389e1c485749993085417848398c461af23d1c7a30f7212ba062c8130f9e13c2061c0c3018a012c36a458987b6162220fc61d083d20b600f8ef2904f1a64768480187b22002412c6931cc120863468e56903f158c747481b867a3b322dbc6991c4d16d62db85b49033158c74d48178cde3ae240ac6931c89203e34c8cc8901b1a4c71c480b80523baa404c2871df920163498ed48ff3184474a47e98c0e3a8a3b7c33b1d0d1626348876e85db1a4c17645758ac215d2056c021015907262b185888047008c0e441c78046071a1c8c02507210e36012838c871700941c5438f804a0e3a02bc01f00ad016600f805880b7007c02d40cb8052032a064c029019102c601080b080db009c03641e9805607a20f5c02b03d5079e01581e6816700840594393804a0e4a0e5c023039502be01080ae875f00b41d743b1805a0ec21d6c02d07590ece01683b28b17158c2c547e1905a1f8239fc8390e7d1f7641c87e88433202c10c46d190161b423c3c80b0f0d1cc640587308de7202c37947ad90161fe237ec80b0df91e4e40587ac8f23202c3c9478590361e12382c81b0e091dfe40d87908ebf1dfc3af47578efe1d5a390c77f0e411ef63ee87bc8f6b1f743da479f8fba1e7a38fc7dd0e3d1ff640688048fc7208440f475390421d4a3d8c8210f611e2e41087e28efb1df43c547db8efa1ff23e4c77d0f911e5e3be87968dd31f6c37447fb8fb61fea3bdc7db0ef51d463ed87508e731f6c39c47338fb61cca367c8270d9d1e0e4138782809720940254735904a1cd231fc8190c7d201e40b863e9007205431f473f901e18fa2e4c8090b911cf640385c88dd7200c2e442198e7a0862374c73f043100e637580388dc71ba401c46e18dc600e236ac6e10071003e36a800e8da31b4400746d38da6003a367c6cf001d3aa61c485f30cba100c0298253038215e2174c69305d10bc634982f085d71a4c17542ef8d260bba354c68d0d511ae634786b889e71a4427944f78d2213da277c69109dd13c634884f089eb) (ReplayFast.packedGroup 6 0x23ec4bb8eb7041a24441a6806b04c6077c4044fa78c423e960f685969f4702b4387c7030e1d3e861a68f9f8c361ae2062c0c50a4208c27cec31d05021ab42e982fe846308c451d48fb91f629823bbc31904f70a1c1a782fa818b08c40a38777018a09ec27c8f8f86a60c5c7c740c58a8e031213dca470ab209ec31187d29f3711447bf4f1f8cb23c7a7c7c2fd140f176c35f49e98be627224e2c6f30e0d26461ed8402930b251c52681c5119d240604e80d2918309d415f4847841e3d0a3e9c35d0d7d1a5610a8e30846308c450385270d290cb6302832d0d591a56460850b0d2a14a450884530b1226142784695828e138c2ad88c10a161f54763832f14c21a544a389a104ee29dc48846959cba1a5442c85cd0c0a1f4c4c8884712ee09fc4e247d388a624044e287d312ed271632682a5097e26ae73682ca8fa71f4c4d0490188a61a44139827f12ee16f43e9865d135523b6143834f05f123067c7852711da25dc18c8e5d0a1627a433685291f36396c41d86ad06321a442e985e70c0a3e7431c8453138a23041ed8e37041e24027cec69109e213bc07785c307b60bfc4e289dd04e619744084f9b8b7e186c2778453120127a650f85890a5227a27cbc1c10aed3e3e4768f8f12ed23b618c8287069e23b27c7c6db1082298472d8f898c3624427bcc1c50cbe15da7bbc27510253dbe2e382f09edb0c5c1b84a078462281c7c18a5e9ed302ec4ca4f578c6e1ae279ac4dd0d0d281e5038686943b0c1c4064a07828e138c26e855a932b09fc15348ed85f604641b8489f862a3d5a118c231055e138c2858147018a163c44f88ed0aa22684078899509e2148c50348ed8a16149c476489f855e051c27180c50d221f547638a1d067a09e4078876f05d620541818211113e18143564a1d855e051c27180c51342163e1a9831904df3da435642318b1e28740a389770d2e138c1ab8ecb0d7e172c30485d50c463cd47b680f104de08c422c855884df142c4ca84f30a460f7c50142318fa21f543908ec7046209bc3264f6d9d9226d279ac97706ae1afc31186090b963b2c2c78a1d0a1623b43e887d50e423b1c4d08231124b0cbc356485b8cca204a42cc3290d5909be07882730d5a29dc181832d05de084444f42318f4a1d24348885b10b2249453c8a03068208542b183df00d609bc71887fd0462097a799c28903e13a5613f8e39864e38ba53bc341042a20522c7ca1d12ee163c1ab86bf0c46175434b84e3028e156422c864d0a1609cc29289a101e224444ca8341042a1f547638814936716ec354498b84fe0a92137c34104dd1d4613281a306d9163e50e858e84df0854078861d00d63dbc0b78f4302e6098c04581fb04de03743a8458f92ee142c1ab86bf0c4623b43ea86db1d8e20cc2c7830306560c9c7cb86a90b7617e445588b704ee238607882ee8b1f142c4bb83570d7e188c4768ecb0b1e142c47686db10661f54763898b1f2e268407889b10d5216ec1778e3104ee0d0447049b1860e251a4c5c37106de0b1c0958271055a07340f848ed91da03c44c88e8f1315163e4bb83570d7e188c765858e930b03c44c2458f8db609fc7cb82730d22138c0a385590b1e29dc0788991136226cc22985630cca201a53bc27f14ee2684488894706820c1c6ae4a7784fe051c78c89a1122227e44a3834100d60c1c629458f85121a1434384bb0b1e0b3250ec9770eef0d7414387770d7d27be22984f093930e242bc4995939213cc2a88f76927f0f7c30e84289273077c0f2859714a923b627884f308a60f7c4f7484784f20cf47c745c980d60f6413186dd0b9109ee51d888f04f6211c4768f8d12ee142c292834b0d1a274c4d083db04f203c47b684f30d4216f422a8f0f144d23b6423827b12ee142c336868d1342284432c88ec908f211c13d85251f1a2124346897713a6251c13a865b1e1e289c22a85bd1d45248e23182fe90930c5c1408e2e908f09ec4bb88470d1a142c4a38f351421211e18b8281054e04ac08f837705fe0874138427b84f6223a369c65b0bf23e2213dca61018a25dc3698847109209ea482c5f713a523b62298f3284f709ec20fc3390d8109ee7a4850b0d7a20e4304827b132a3c843468525122229544fc89a113a608540f280f10bee107c17848499e9220e4346850b12ee3de47878f9f0f9e1f543dc8ec7127211544824847818a0d4c36047778bb60c0409282f88da7031449f89228753010c00e427b932a1a3450e827b08a627bc480899107be03c43bb427b8d1a3ccc424884713622644476898b03ca0f7c747806b0fa21f3c74a87490f4a1fbc7c3826304c210a4785827b04fa085c107808d0752082471c86d2932b19c43348a7692473e6c7a4850b12ee26547c88f9d1f421a342858fa30faa3b1c4d080f10ede3ccc32789229f47142c27784f107b603c429289849f3f3e7c7d0c455144d3e7e28584ef0a4a3dda7cec68d143a281c79989a09f370d4c18986c30bb638aa4cac6970a1625dc35e85d50d820d4c7bc899508b2131c326809f01a126564bb850b09b23de249fc68d018a25dc3438f4910721b041a98f9b099a142c4bb8f0f1f2214947bb893f09e613bc0788455132924fe3e787d50f723b1c49f89049f37142c7bc4f9980d620627cbc65b0cb224f247dce5b1f2a186c47d4f958c32396a7c9c1d305593dfe06384cf0961))) (q (ReplayFast.packedGroup 6 0x43061f3851f0a093fe613f8ff88faf154c7e2479390221d6415e4515811a18ac28a844b0f261f5a849c4a3212542fe0c98076831b10b40c68f188af715ec0ec42618126039c13050bd841603b437250bb804a1e143728005071542e60ac81a4a0ef0ffc7d6472b8e0641da027c7330e550136027804d0bc91236246864ca16f0a0c00e4ed784f20b0476b82e88393171c2e087a50fde108c31381c887d70a0c14283eaa16b14a435850b3820e040c74f4f598a263d62858c3d908013fde13f8ff6a15f01f476e50ad865e3a72855c5630c161b7a854c8710aaa2622853c5fd0d614296282850708c2157a851c6c914bd4286063897a86270a0418982a6a13f0a1c1a7889ea13b427406984690a01427678990590a0d426e23085470a0142661d5859d103d425e2a786c0a0e70dec20c90729f6b036c7da5095807a425271fc5ff1c7d425603d8058a12710641d65091804a3aba831c04120c5058e0b19062a03f064c80f4fb7813a04ea12ac29905b9093612685d304a902960528fb69273004400b8938a11f1c541d847c58f8a13427d7c1d5201e0762269c4d31f5e1f02846c0ad1cef39dc0d2508b810e0fec02c5089807e016283ac0e302aa41d2843c5511ddd421644a88930d8a2242388c0dd02921c4406550838a36420622d8506a0ff05d4480507d807a41ee03d806ca0f33f6406950778e4a06ba83ac091209141ce25683aca0e302640c880d2a0df116c28150678312419a003cedb000d41b61ff80588b1b20443f5858ca0d700b41bd8038a0d3273c51b851114a13ec60718fb0a0cf12ec48047c7804206bc39287270e061b9400180ae89af135c3e382dca0cb10740ac806c8a2b1a9c28a5063883601b27e3c0211f8d418601080e71f8d417e1bd8587075d41760c58f30a0b71e0c3c74eef8c461b0a776c551107139d61998fba874b0dfc1d24437886e3bbc73a44379dda39d2218c431086e179282cc1891201415e25480caa0ab024c14c80ac93cb07f44f24ee3834e3b8c268505381ba025c0a487110191414604980e708e63bde0578ef709a13c4e25f80a101a510ce2198f12877f0efc00a8074a09f0d5c2ad855f07da141a826c1f1002601c2825c1f9036a008a824c1a71cee02ba823c1f1002601d23f0c5770fc21faa822c0471d3d410e2ef9042959b2b3458e8b5505362b2255ac07d1569410e8108252a083161c52a503f8f1a0eba81ec29701ca02b24f2c2b105b1254e2cd89e492a315a42b5894f12a6167c4a8503b853608c281cc04300e1256e041803f00ad255e4ad8956959b40e45668295158540e614b8299164140ce81986e0a06f020c0458aa0a06b1b9437086f1000f1c0c00350338e0602ca597cb2f16a207ec5a04b2f841207fc59750318e26032a377c083007e1bba817c7fd0ee60bba816c4e515e5256e2cd895a8ddf015c37781a6a05740a452585a114a940a62ce859f1499409e2b98b12a04b03740654b61a04a19e433d8b60a04b2d9433e8ba4a047171c27a50218ad215bc0ec501f885a3ea2371c7fb0dc540765968ad905322d9280dcba10c562d4280cc09b202f011474f42eb8faa3b1c1755015947a153c44850138212041400e50118c46155436146e78dce1342807c6010af9403625e80d48f8b1e1c3e2428d836e0752110c28d04420be2805c1ef0b2d40262ff83990b05401e30382529fc719447f150058216147c71443e98c960fa22dbc5e30442088c2db5003863a1ab24a0cea30a22250240bc563102d3a0674084f4a003189c2114fff86a61afa7fec5470d850fa628483f307d13bc63728ef09ff70c644764ff983a63fde19282a48e9f07c4163426b810a09ac02b8edb0e9d3fd614382f89fe71ff44014ff18fca1f427f7c4030f3e1f9a7f6c2750e7d3fae1d5881e9fd31a5c7f3c27f0c993f9610882e89e9b192c7e98f4d05fd3f8e2d085749fc30a1405a82a69c671804719475f9e1607943f9875f05813f7e069836101a93f7645f88c70a1e234a7edc07d029606927ecc0a1013e193237fc3ad0f2e1bfa7ebc17b00e13f5625e80d2882b172c2ec840e881b10542e8840c9fa70a3411082fe9fa302b47e7c2d90ed21c220f4c58703d13f36300857e9f971c340648fc9828e01c27e3cfaf0dc11c563cb87149f8b187c3614fc3890619327e0c0af1f7f1df43854fbd84fe0b1a7ddc6050d611216242864c9f73010c03a4fb7814619327dac091015d3ece0dc81d8800f02b400380569f63024c0574faf8e0602ba7d6c03d1f591c3e056870f01953eb603686f91db601627d5c03f00ae03e438b86ec9f53010c0394f858c920b2a722c3ed0a9a14224b7c04300c524e61f7849891f719a4333896e901319cc13c8820897301fc03e8d7288870104036442581160204615426188e602ba12fc21504bd08c60da81c6818b09040eb40c18462148452f851b1422031453084f9062e09ec4bb89110cda3e8441e8f8d0f7203045138451018e12c42668686818308c40628a6109f20c5c13d89770cda24447d0883d1dd220fc3d287490f3a1f942908a5f0a16147c4e9851b14220d2c7c6861b109a213c2a28f8513f220244a383d900d6089410e8f2904ea10942148443074e12e416080c104c112e60f2893914aa172c25c8ea91499098613082bd040e3912404ca5f13f2251c46786190da620c44148749106e) (q (ReplayFast.packedGroup 6 0xdc28bdc531110d45e6085831704f545de2d08a4aa1ab147c86a4f2793f2289c52a83df0a5e0eac7934f099e1244bc4c480f1110545d64cd8653147e26944a5889313fa29642298277150245ce42d87ce8d2b03c43b68694a19f0f7c2b190ce8d2b0d0434a516fa2de24d2263c461019e152426351178512445a8b8d1711ff945ae080916aa2e304048b843338c0a0ccc3564e758a4239d28b8c5d922cd45be4a38441126d45b61f6854d0a0945ae2a48e70a2d315b42b7901308c9459e23085470a11459684d85d92295458e03589fca1f329342ce8a54877b0ef48054e2d8ac6185c0f28e2c9d531e743f285610be643e475451618a7e288287bc5610be643dc4e44eeb871217cc77589c886b70c8c1ad45c58d2638ec2e2515d913a24340e285f50af115068ae91610a8214e44f95161948214dc4ff515f834206740238074a2bb22544448535110538ce10d81b71c65066e7dc819aa2b7158c1ef911aa2b309dc49651458a9e45128abc5470d8145562a58838a2a70d8484b51518a5a3d228a7c5530d8134764a58d1d12f5453607f85589273180c49c514b8a8e1af22e2c5c5102145262a79147820243028a2c3610d85450e0788f50a233154c88c4fa38122036c7d143bb8776402a7f6c6691fd9450630f8590a26f0f6c28684530ac217cc1c491370dd544fe0788d82a27b14b427750f3a1e6438a89dc0ff05f53bce32983891de644421afc35f1c9539862298e60a273260c2868998a26f1ec423e485b8ac6216a3d5c7d90a851c1638287aaa26b0a14899c5dd0c9944a613c865922510a1614182848b8b171431d82e8a2531144894513183822722167c0bf03be0b3a897c50f13dd43a628790e8a2430e24890512d87b21ff2895c61d0ff944a63398820809f013c01151278a1e3a3e29b8e8ea24b07943fc458b8c16167c332858a9dcb01b477281a69f473e8c064508d8126038c8464a8181e22a02882c5632209448e2b1866f1fe542c622090b08f6717b41ed84530ac219741c4862519d21b7c3d980ef0f3244862408991223f02a4029813a8c4b0e2432e856107b614342f687e50f3a1ff4713862508014476230864ca237185436f49918a1a264288cc0cf0339006e00d839921c1445e145801ca22b171c17650ff8ca643fa888c3891fc52f7e286911097bb2f7c1fc8bdc9fdf0e247f78fe2a227194c1c48fe31dd73bac24051118bd2114c32983db0712360c7f180ef0fce1e7c3da84030902014c887c0a9028544364b7813ca2171dc427a91098b86204a883c45301e23ddc7a851058cde204a881c25d1d32162a880c78b0dd543fe2b1866521c9086e141821aa1fb114c30882150d2617b47a88ce90c6618ec7bb50fb8c3e164a87cc20d0ff9434e77f8f429eef1a4c3e787d510263b1c2e282f09ea3143487c4e8d8d2603c4674c50d07b633a26c8cd91187a05ac676421b8436434a719c5d10bc6094a6f8cf61079a38ca4f0c5ed0bd2278200cc0190221363e05281109b0b37c41fd8be09a3b19a47bb4ce99d1a43e2673cf4315021f343a24ce18bf61ff261bcce702d630da617cc2f19c205ac6c24c39987233a40b58d8e981334746928159181134760aa815118ad31466288d7d19be05ac6164c5198a234740ac8c0686370c6c7a84a8188a614dc1ef84f694f3056460245b78b3e20621f4c5b707d20bfa537ca8114de167453c4a7b8b4229ea87cc45307b613d26c1c50d1b0543de39f87dea1eb172c2ec840a9b0719742f485a108a60e241ed85751fe213d262acc551b06054469150f383a200721ddc3bb003943c613a90e4a1df176428450ed9d1a13d279dc5db0bbe178c79d50eb8b3e29b2874c45309e9439e87083cd03aa15fa872c69108a62042871c57f079a160a870c1d50b05437e10a827903ca437615e825d21b71d243ae50d98132034a2bbc5f10cae15da142c64b050a3a8428450d7a1ae404c281850508d20fcc00e50d788ce0fc428050d587ce01843038412a1a707340df50d187e20fcc809801d016a04fa867c2150c2e40be349902ea19b1f4c2ed835c9d8b079476290cb8b3a3c2a803c1d9200d3afe3028ebe8fc317a42cd87e1218d432633881e51d8a431e2cd8f0a9e8b1e943a4861100d63d0c131862b03be3d142134fe584ee0c147f245c98c3a1722061c029018516362b1858c8f8f038c3e344d781da135a491c69b124542be0ab90ae89a7039c269504981c641227e8c0e51fa13c9e3338f269eff19cc7bf45bd8d1e16f2231c69b08c520062f6880083a70cc40e9507780f641da7acc6591eb11c4604b871082c702040b14fdb81d23f6a3afc6710ebd3e6e3398f9a9cc319747304e79804239e2804c2792011431630f900aa0ab039482a50638102418a832c08120c9415e2b48fe6a077038482b41f983f240ea85fc0e3015d3eb603d8fac83d307fc0f440c18a5a03027c6c6c71f1942d621690be92730cd485a40b9817224e2118c1f904613f8e2f48fe2a087173482148178c2a205a25cc0810971109604684249f2b15047ca480b81b6202a3b7c6930edd430e1b09010a16f06dc0f7500984220cfc1744c5182a20554628435d86ba3fd277bc285216d3b3e1f28ecf02060bfa19bc5e7142217bc45f85ed138617ac50a8529066d39fe73f8f42843f039c77b41d383a61fa4804821f0436007414280b50555) (ReplayFast.packedGroup 6 0x16e2775c1e50b9139d6106827912f6083413c8e4697133aa473a8eeb13362e2451f8f271d96296487f8f1b8fd6297c2cf8f0b12292e2636586c514c219a43298ecb1476114c28788210606295442d87710f9e33a4078888f03620dc2512c67508da13842b18b89099e2892775ce7504f23aa64d286cb134139d61068e4f92f6391e365897699d3408c1784ce18d2608441ec8ce09503194c79247438a721b623a0c1e50b151b6619e82790d26114c07883bf09ee170e2e385c31ca62052231cfed10510efe19e827901e23dda1adc6c913410c76497858f12990a7618e8e2b0ba6400a11ac5e904ce3de43a08234841b118c364829d08c6198c34783bf0ca61b6422987430ac215c4723850b0a522a041ad83890be608344d047778a723c8c7d0435b93061ddc1ad80ef11e621f429c8fa11c9e13c2106cffb0eee427c10680ef1ea233a43e8861b0fca4572723c3bf053a0cbc75989a08e870cbc3a185291cba26744e7877706b603bc486888b1ea214e436d88411f412a0619789a1128e1ddc1438757823e0a9a3a1d0a714991b6614e8a3b22f226822d1c3231e6d0a7623186c9053911fe1aa86d8853b168c14e8453077e0cbc23186630d1e194c3a1850b0a521d5c23f8a4d0ac2213c42689d3128e08dc1ed8277119e200c3028f891d511ece2f983db0ac21a3c329861b042a44dc36f86790fbe389a3abc3bf0e8614a428585a3053a114c197865304fe0a9c15289d30152070423f8eeb14991d0e2d1829d08a60efc19784630ca6429c526884f109a1d0c4a382371f76233a11bc305046d1d0e19790a7149a114c13f89390e86274c15387e70712143405487b509011d0e19790a7149a09fc49c84c713a6179c89882a48b473ce41df44c7866a1ac223fced5077d0a76231826d8d9228ea11bc2770422198c34785610bea0714401863f0fca1d0c3ab8ec71ef208d411b829d05d2168c04282d7068609b2231c3bf0ca60cbc3d984630362298454085210202131c853851d027e28b452989d901521144267911107121f9c3da847e95031ecc52083bf08c606c4530832f1502142c29489d917462f7e72e8a52974717b41ed84531b06444c7f780ef223d2a063d983bf14c20cbc8538a5315022f7c4ec4a819e360efa231c7b3077e0cbc44a846306720d3c4d3891715023cdc5204a81865e194c0788a6121fa1d4675e89d888c71ecc44a83bf065e19d42368751134e0a1c84f91790eee3fec46a8a41122e03bc10685d30d22118c3588a6109c228b42ad85290bde1844267853313b22e8c67447518f660efc19786530d2629843a88521214e294c2b08a81145a11443338e75129a09dc39f87df2222391c4ec4e75865e1484853827f1cea0a9c15290d91cda0b32540c7b3077e298419787510a42429c52985e90ac21a4c72189ff0c1e245c10a851d13b20f648809110920739443ef47518f66225452080f1077e298419786530ea2245c1a090fd13b224e429483e30c062534853827714a629dc2d085e90ee61f947bc8fe311aa0e1c7a94751912a290407889ff0a82183c54087d10faa1d243908ec7122e08541a08a770ea209dc4a647b3877e0cbc1ab858f0d7e1b047658e5d0d5e172c30486230a5a142c290852910b244ac349913f0362453c8ba84532302240c10a87b3099e42647a085ed0b12292c4fa87d10ac6384a84cc9bf139e42644e847b394461ecc4e34903921a23cc7a08902a30329344e98f41144d45d651d8a3913e628841d5859f08a2133c40f513f8d7e188c3048ecb1d1a1b02895c9a1133226744c4898308a63a1c7f891109d1b19d42d9852d0d2644ac2298e8d227e08548ba8883111621f474386250fa145d622986930ca603c41a084f121fa1f3c49a89d104ee216a89fc865121a44fc4794e8d9222295452689d3111e08542b185f31d1944ae2268a3b147227cc48489cb1112167c1a084411c1d44262908ffd866a1aba7f5c0f10d2629dc7bb8771221213da706cffd0bb2426a1dfc3bf1c1a3c9e8518a669c1b0efc1ab86bf0d823b2c52f86090c4614b452c859f13fa38348ab8a2b08a2133c7f54e0d877e38344d28e55862e4332706c3bf147e0d5c35f86231d96296452f859f0d82383416f8a3f08a61a4452c86650ac627f4329894b22ea09dc2a9881114561fac40b4e0d877e0d5c35f862313fa3b2c52c8a5f04fe0c9c163837103be06c42c588930fd61f3454043bf9e4e0efa2ebc6cb1f0116e630e83d90dbd0efe2dc86cb0d8a0efc2eb9179134d0efe2dc86cb077e3e0262ccb891ca90efe33a846d22a6455c8aa8ecb1222223c2708a2713f229541a084cf075601ac70683bf18b116e62dc8f278d9619d41ab8f829e131f44709c3df225516e62dc86cb0cea3e0c2ebc6bf0bae26822dcc6cb0cea16e47098f831d96430c7938a3a9c2719d423685b909c21b146738a41112a28b42ad84cf0a66384c1a0891699cf1afc36086230ab116e636586750b72453c7c145b98d96223c2dc8341122116e636286cb12220b7c329867519ce287418387751d8e1b6c41a8f091482143c07886a90b7243a2784c6c1210e28ec2968f0899cf3e0c10a90871476251c4fc80f1230209946735181864e0dba3a8c27f1cde0b1c05f81df02da1d4412e517f8da21ca2742c5db04a1131e74283c5098d446e2b1911aa2770c5c89d517d864e)))) (q (q (ReplayFast.packedGroup 6 0xa7419786af0a4209b452044cf853a0cbc75e8e5d133a260c36c89992272114c4d086c922222e8c77989a70fbe06c426787cb10e2264c7478eed13111b6679c829d846e0a74754866306b2201c13c84530d2219a43298915112629dc36c87710a5a216c7a48a58900f08dc1ac84530cd20ce4329850f0d96223c3cdc2790d2203c41df910b19d106ae2b2856703562c52231c72303510a7633482370672194c33a846d1d521a4c13c866306b20a742318a3f122a224c4eb82150f3613845158451099e45544fe806b0a7a3e6c3db881100ee2ada3cdc5471dda3d244fe8a5f14b217b43cd4463903a1b2c11b835904f21a4c33483390ca6118c41188cf13a6289c2898451099e44a418389471be229342b08389100e1ed47ac482384f208dc19c86530bf20c2410882e912e61dcc3b885130fde3ba43dc88f310fa271c4d98f9b22a22742231c6cb0d26151c7768f491046274c44789f914aa0854426429d846e198c1ac8ea904f21a4c334820d0ca619d42368463147e245444983e70a3e426c2708a2b08a2133c063829d1eaa4304234852d01b23ac47cd446388c620724c2ceed13e5118e36582370cc60d6475486930cd20834329867508da0f9c28f909b09c2208c231888f144e233c7ba80c708a2133c3b8829d0f7243042968f9a92e725cc174497586123dd44b9cec10d5125ae447910713a5213e19585211f75118e33a846d07ce147c84d84e10c0e19a411b820d0ca624444478a2708a2133c063829d21821aec413429d84f203bc22e876f15e2394a11bc20d046e0a74231897b0b1e28844be44639c8e0a7611b8317046e118c18d829d0b1e25ac4a582d5109e28fc2298691113e09cc33486531c96224c7658a59122a158c0f283470f2525ae14e86c1046e118c72681071c961a34427829d113e03bc14782730442163c329852d12d61b2c40e8a5508a645cc897496b841a187c862896b0ab20ee400e496b841a0eea427c23708c6042c726484d8bee1e6e2b18eea88c708dc14e858f041a194c236884d109e1e6c21b881d1f1e3b2c360869108a603bc07f852d09e2118c3e78a590ac634723cdc84d046e25ac110879a92d7213c4268237053a163c329881d10463e3c76586c101fe118c4698a5114be252c52c81c50fc1118e22986910ca61b2c2878947119e223c0608462909f08dc14e810b1f1d213611b8e2b0bb61afc14e48239712245240eca3f0d9628ea14ec29d046e198c18c8a611d7a2764411881d05f9208e14e82370cc60c64077810b1482360c5ef481d8ba61ab214ec68f046e198c18c86690ca60a7440e84530d923afc72e8e49128e29344c289d304ea43da40fc8f312222e8c486481d846e198c3eec3190d923acc2908a3a853b08dc14e866288c70c2c3698b7b08c51e6e2ff90e68e871b24447466388fa175c533447d8d8a428a15cc3471ecd08de331820d0ca611f415c823712fa3b2c4ba8665104625c4229874312d6133c4bb832f1d721abc72e89650a163bcc4b94743a29e1b0435f886f11ce14b42e583411fd621648ac466388fa3b5415c82790cd208dc329867508da198c3cd84e10fba294c5268a231d96133c2d98a4b205243fc70a87eb103a1d0c2c547dd8f36198c22982b904f219a411b869308fa194c2b090e50e7e1fac40e87df0ea23b2c75c86750b6611b427086690ca6207c2d09111138e2744267858b0e8638523a8c45304f2194c34986690ac21cfc3ef832f0ea11e6e3318669046e0ae4329879b14a6453c360888b0a5a1b623cdc66308a60ae413c86530d2619a42b0873f0fbe138c11b847d065e1d4476590870d5e453c36086bf0a1614a42e5860910b23a323a8ca6122221d423a1c2b10d01198e11b847d065e198c4118a41146e3b2c3578a390a52272c88887df0fba432c4844663865e3cdc51d4237841a2884364847d065e11f472e86530572198c4118a3b0e86223c229833f04f21a4c23e8a4d0ac24394409875910761dc411b88cf0666251c16a82bf017e0cfc0d889110c361dbc35c80ef0a5a067211bc45304f2194c34986630ac21cfc3ef88130f361dc4427884d0bea08dc80489471272274c1c489e904662642510c6c912ed208e79c847c903f29344e98a8114a91eee0f287711dd20af21adc45308a2288215cc47d041a194c4b0866906b61ad4765899f1342167c7088993099e39d415c86c311d6172c78588590fde0c7441182d50d010ae626784510c16167c2b1820d12c219a4329852d103e0eac4c490a90a963dfc4cc87bb0f6e1fbc87282b90b1539d6329847d041a2584334835b1d96267c4d0859f1c22264c267867508da138470a8ed50b653846765899f0ac61ad48ab89990d7e23ac2e58f0b10b21fac878831c86b70d6c4d34c598a1645aa23ec47d18b23aa20d5c6d10e5206a60d48033035531661068e4f0676245419d8b898d962442512cfd901b126ce33481e51e1619ec15e46d79c761b5c4d982e891f71dbc76f8f0a88fb3aa45c488fb08fa3c9a47dc47d0bad1ebe0f2806b188111f673a8693041a194c7659157144a11f44bd8a59145623ec22888111e3511f633a846d22ae13847658a250d26194c72386690d9629545138451099e1cfc3ef87af18b2233c1958df5060e1a9c4a38e1108fa147c1c389d31ec22a045264c598d2608441848c589c8f08347234f23842a) (q (ReplayFast.packedGroup 6 0x176c48983470fa625e210bc21714ca0a1e07f8f8e842f33a41438e6112f1084e1ae8a4f0426298c1908e5c8427427c3bb831f063625244bc82750ae2224432d868d06ba293c300821d10a621441a9889f1c9a088414781070216007451e8a5d06f20e0452b8e350ac619c43058913068e07946d989ef0246046408f825117a235a464d826501060a5c07190dd0f2606bc10b821308ae45fa4f7ce4d021628f41ae8a4f1b7614443ce8e4713a91d361a38f0687030d4c110861f0e9a0e04862435d863e0d742b8c3511c950d76448835d14c615c42d18a3c86bb0d743bbc9ef14c915c684f897906ba2994336857113aa244c3bb8a13162a3bbe53189ef8d8e29721aec57113aa08741ae897906a6163c17e8a6301de29741af810b112228f41ed85111dde13cc3e88ecb0fde27ba777c52d0a6e1e9677789fa8ae315c4030831b043a401c1108ebd0f4927be48990c714ad0c6e18d83330f4b298c291cf8d06a62992273c50b13de13cc50983db0a462752255c6992239109e48984270c3a27ec7768f2508aa28a2213c913042a107c28587a50e9218f431c844f0d261ff41eb84e7147a3c948a98507213614044fd889101de28a42968f4300d6209425584270c5629727b4c303060e3da44a44fa18a5a3e844894e5384f21a3431f8e531d8e2994749c2e9083f107c7cd88910aaa27ec2a78a3d07be0ce48a78a290a5a3b2c52b86931226297410a8f930bd617a42f78a63149e3a4c4684f938c2a0eac2b186eb1c6e1fb43d09001102d3b5632d830704ee0ce44ea85f71daa1aa428585131426116c28385d91f261afc5324ed59daa3e4c5324ed5905e1a4c19c8913067625e476a834111213b562a789f31daa3f14514844f220a295a7ddcf9314ca45244488f9b8682244a7c9c34312253dfe1f990f29ef309fc23f4f7786ae1b027bac3571cdd1f5634987d49edf167440b4bdf88aa03c427b47218e4213da3eac53701e20f7c5ef87730fa229dc31e84f68e3703c41ef816f0e361f3471d84f70c7a3322390c7d50e4205ca784c68d1e113d7619383769e471a4c7914f57881604e42074f53841a285a7a0c1771e313c9e1aa83709d5b3ab416c4e898246102a730c3491225089e2e38226859f0b3c25a4bdf842a384a3d8ceed13f51e762878a128d1f14cc51446139eee13da2d3c68f0c320f643fe8773107e3d5c174440187b6143422985f307121a3c2b08ec10b1239843e887cf0fca1e743fe87b117be100c20086130902081404380e70b4d394e34782791ca63a2244dc59b113529c61aa8a709dbf0d4c1ab89a312263b7c4bc4f25a2aa28f278dc0c714513c2678491269e07031c4124ea38a663a8a779c45322413bae1ac90969dbf03c43b74ed5a28a153c8774a71836245f2371c59f0b3629c2113c2270805169e37185a69d8316247f889e89d7f188c21d4eb387da152c2804eb186ae339a6c7c04d1b1d3aa64e28fb49d1f155441c4e4588b604047224e8d86b21b021b0c3610d8139d61ac90869c9f154c35e41bb837607ba724c7a50851367e0e28d9e9c8f181c10e831f0fd201841d181cf1d9e104a715c08720c1389e22a852f1d0d38561c380a909350cd619a8e9c92130cc44844e1181223f1a6c1c69122b5272632e89c8803717fc00d41638082058a329c66b0ca50c7634c831c9a3b147c7ae49e98cba27a2674c35122752f7e32e8e2693c317ac4f04ba38bea3de20c1c183209d2e2631c902e962b149c7ad4af192e63b7c3a047bb84f21eec4b94867867a219a540c33d15012ade19588d895030cec4334a4b842a434c4b949758bf225d251cc30511b1288e138837694430d6476549f386b245c24d9c33b11c526761ac87d693331b7413149939fb203424c2c359229d1e6e19e879a92e709e4781470f81221c3a4b8c21505d125ae30286b2921302ec7c9485b9c761f3442d48e781760e8c24d864b054d230628d906e90b73dbc27b484d8362040409f457b836e15ea423c5f72259208e349861b042a1ff240fc693042217bc3fe481d8a321aba3d9c7b308f9201e1e5849a8fbb0e1c24d47b38d9242b41368a108ea3146c8b547439d8e210c3ba86db08aa14c435c85bf09ed1b163628a148b8b171441d46d999c21dca29ac6190a6a1ae2329c6190a761ae22dcc2390486179211bc267108d0836106832f0b710836106826d046e0ce432985b90ea225c475e89650e8625f42c7835912c2239c43780f10db11d4679b85b88e8708341368a208db343f44bb45b9841a09b472744cf85aa23021adc21512e50c762b5911c84db08dc1368353062e0d6c2678bdf046e09b41a984cf06b6168c5208a611c922764229869105be194c2b091111b061f7c0778fed1f3a0c72267c26d046e0d4433484cf0b721b6436489d30eee223a36cc6c9122116e61ad8e4904d9133e1ad87dd04d90d6e136823706a6198a14ec59f111909b633482370672194c14e832f1cba3af4267827904da0d6c1ac896b0b72273c883888a8b73114c34986530ac21cfc40987df0ee244444798a7710f90d6e1368453099e0a741978ebd1cba19a411b83390ca61abc285879b06b606c440f85b914a61b2452645b98ea21b243d989d286b71d0c44a426d899e09e4349829d065e3af472e86690ca609b436c8a37139628ec48485610be6444410a87df0e7e16e44c2835a84db) (ReplayFast.packedGroup 6 0x97628985f7039a1ed43cf8991080628f41eb83d913f6390c5148f59094612a47048d230a9a427202ac01b1346196c50e87730fde0ee44bc8749042a09dc149832b00aa0d644488a5d04ba295c30f8f490a5a3d144fd8eed1e4a28a433984551fd50ee6195829307721dda1ddc66b1f410ee61ab805487370e1c7b08a4f071227543038061082638cc1f24323870e0e247b08a4e85cb14fc4fd8e4314510a1662c8549228e1d4408089d5142639cc2fb86590bba1aa44148e5105ca252414284aa85cb04042a491470036268c76a8a1d12250b863638a64839b006c4d182e514c60b841838949061223447c68a65064625e413f8ff706ae0b1c0e683299d9607c2191c01b1346244c10a82e514c63e34532841f05c20c0c52e87f10e961dd412e8a570c3e3b2c7a483590a5a224476f8a3d1e4a151c4fd8a2900d63d147a180c70e3a099476c817084bb184478581e50c520972170c91305c21dd400d89a312e20d0c1cd42e58036268c1728211065a2342172ca5d05ca2994306801b13461a4c1978eb91cba275452785ed0ac21cf41ed8f3714790b9652e801b13461a4c1978eb91cba275452785ed0ac209ec48982150c221cf2170c01b134609cc13b8279129225e41dc82e1064629941728a6306ae0ccc19442e58036268c13c897907720b841918a6505ca0c0c1dd8277129218c452e87750fce20147b488d114263fdc7fc8fe10382073452789e90aee166c2bc89d50b32295c1c3860700c20f948a083c3081d0ee600d89a3077210045318f8d0735100600d89a307720ce413c897904ee2524139840106530ca47de82a51cba39b2200c01b134609dc19989488777006c4d18277129229742f785eb11a20ccc53143b98036268c13c89790646299413b89490c6e18ec3188a5d0fe21dd441986931226085430882ed0772298c2f586a90e7a13ac1ab8a3d1e4a3b2c7de915713f6295c0ef8e9114510ee652e801b1346244c308821504ee252431d8693066623442f7873d04f624e44ea427b87b60f6413d43238036268c13b894904f225e431b827314ba21043f3860d0d723e342968a6310b224e419483230ba217f44ea82a5147a293c0e08e2313d2284a1cdc41f14c90df610a891286f317cc32b85110d510c8e13986370d7214c429c8a2908fe224213dcf2513f509be2cb8223878e164a10bc3392021084e02a801b083e268a02ac01b1346244c10a8a5d12921a4c7658a570ac61b0435f862313f60dbc132826f14c628742f587730e92384c7a190148037084c468821700360c5c7e9827b122625e41118a6506a6163c17d8a6305020c8c4a4837d06160152111c21311a2006c18b891304f625e410b861b0446295c0f2839b05020de417d439b80360c5c13d8979129209d4489822314ae0794336861b0426234410b83b91dd20af41dd8379873620fc3a483788777252400d8317122609ec4bc8a5703ca3f4c0fb8217042636cc14a81d51b250ee600d8317122609ec4bc822314ae079410b821311a21d1c1bcc7f914b9088e00d831704f63f4c1bc894905020bfc2ed900b04460d44448801b062e09ec4bc837912920a044918a29018e14fc489861b073620f43dc8ee90cda085c1d384b3096a18f42288ebb057e078426b43799226186c111839b107e1d243f283511122084c4688401149e2e8c2cc83791226085c10988d10b262974310823713f50de600d831704f63f4c0f7422388021ad400d831704f63f4c17d82fd051e0a042ed8223201600744a4832307760ee45318a2913f614ec1bc85a30aad100600d831704f6084c20082fb05020df2200c3170a463974531437d9fa60bec17e828f0ba6176c11190e120160df400e439b80360d441a7889112f23e5472d89fb0a7e14e45148e4114790e5e0e28a4e8037006c0858a3c8703312c0a88d12844f0f7c4fd405594ae07dc7b3401b80aa2754109822714ca163c53183530206041c18b8221003a0f941cb83810736047c189801a8737014c1108217042623446fb830b046625246ce8f4b03ae174c1cc8412872f0884109850b0f3a0fbc1cb849b0176006e00d832287030c5c2c78a6306a6085c10988d107020c2c4a4828107362fbc08d82a687370a0418b8756870337dc0918be680ab089c532858f14c6138c10983f70a22040c0838e9f00aa018c1c04055844e29941a9858f14c6144418b82170426234402a8df706162524114ca071e95015610988d100aa089c532835309c6163c5318511062e088408181071d3e0f6c1fb869101de085c08c811f0a5611b41f782291b0232d407181af0e4a1c0c05980af0da6115c7404229842623442fc8217061608a4117894905023fa4733891312f238b452b438186a60c5c110858f14c6085c10988d117de2f9c295830b07de25241408fe91cce244c0fb897914ae07945e84227844e14e407f889086bb0e6c24d4227844e3bba191ca4f0442085c10988d11292076c18581c51b31089e07783230d5e0c8c34882170426234442988510a1614a4273852706ba27543e88a130f3217ec72e8a4f0cba0e2476082270c4a10021bcc293042e084c4688a4f03b6367a1aec7cb106e13cc27885bf0c6a1ae21a6c6151d210c867658a56863714b43604217842e224418d8a65069a244a18dc21711220ce418d832112f20d1c4894321862e3fd218dc2171122))) (q (q (ReplayFast.packedGroup 6 0x450c11341ab85d2284c10b8a2901e6298c0e687b50f3e1b6c0d589791ef22524330821311a217bc1978eb9036239744ea8a4f0a1a3d440778ef28357006c4d1837d03562994336801b134609e430682e91426114c0798a630d260cbc75c8e5d13aa293c1ed85ed0ac219747f942e981e642b453142178356299429880f314c6073436d821713aa16248568a12842f03cc0e9ceb914c506ae0798a630036268c34981ab0bce18142fe860311a2293c52e89d5042215841ed831b13f60c8451482e908aa2244861821703a625e440f86eb04f219cc3b988131fca19744a4833514250c863d8831b81e6298c0d5860313aa0f6c2fe8a4f0ac2006c4d1860511a2084452e85cb039a1b6c3078ce10ee60c6c5148e4f112203c429b84f70c7a3e6c178431b8356179c0798a630bfa293c2b0860313aa0f6c00d89a30d261814468821114ba183c375878b0b96073436d8e270a5e142c286880114260e9c1d58a570b2216641e683d31746127405d894885df08547a18eff1c6106ae0798a630356234400d89a3039a1b6c17783df13f63a3c41c88910a5a03c42738f5a85df06ac46880f314c6073436d801b13460bbc4fd83bd01e6298c0e686db1c4e142c7ad42ef9dda0ba4747889085d328a422a81cd0db6006c4d180f10d1e13da109c0f3065a298a0d5c1ab01e6298c00d89a3042221644a48277060a0bbc109832113f60c6c3b888e105d2085c44843218036268c0798a63039a1b6c19083bd9452261444880f10a6e139c355432181e6298c0e686db1c4e142c355431b8036268c34986231dda28a422a88130ce61afc1ab897885df03cc53183db044f3ae44ea421381e6298c0e686db0ac2158c31c8a4f14ae3cf47a4850b227906ae07981ab14c5074e30889128357216476489490cc2284a0b6c05f082503ce00d89a301e6074c4a4816d1122244c1a08f8d00aa29920b6c0f303a60cac3bb8359042503ce00d89a30d2623441848777044e25e413c816d01e6284c32c84531e3e25d441788911f0e0c8452b40f382da006c4d1822712f209e44688777077a27542fc83090422149407982ef1d8e20d435486d30cae0c6a079c16d0036268c113897904f2234452e87770bf20c24108885310a203cc07880f5112206c41ac81ab0642295c1ec83df09da27ec2aa82171c2d0f66305801b13461a4c3fe87731d250c861ac81cd0db62674808841f145105b6113897911a229743bb85f90036268c108816d01e213ac274889106b20c8400d89a304f21a4c2b1860b0ce21a7c7f9416d8036268c113897904f2234452e87770bf20c24108816d10723d244fd8a57219e244a18dc94906f2293a0b6c01b134609e417787711dd207343de871f0db6214c428852d063627ec2aa8551112228a419e84550ce6031c75d82bf02da05cc0fe8ed300fa3bc218dc3df0c1e2e2427b422791a21ddc2fc801b13460c2410881cd0db60d5c18d879d1d2a252413b83d905de1dcc21386c10d7e14b4311822709ed0f66468831b0f3a3a544a4865b0036268c13b877706ae29742fc82110d2603c427584e91122430c4fd860f1eee154c5148ecb2246295a18dc77706ae006c4d183090422073436d831b01de03c444881b1218627ec713911914510c6e0e686db0036268c18d82ef0c7a13d427883df0a5a1e9218dc31b0ed90de619388e684bb18e431686330c7620820e9c1d308ae27541de877683a7073436d801b1346074c448839d01e227541ed8511077a13cc29c8a6483a70c940e686db036211fc4fd825d13aa074c0308777149e100c2f886571c4e0f64514425d88fe27ec1ef84e30036268c2fb83bd04ba2994527856106f220c4411891288ff3a3c3bb4457839a1b6c00d89a306060c2418388d112921ddc0e98061073a293c44885f10cae06c41ec8a2908063a3c20fce2713f5100e2858f650f390f661ac801b1346244c10a8553210e1f5c36189fb14ae176c52e859b1b061fa43ef8f96877b006c4d183bd0612100c46843bd8a220f6c0e686db0036268c1de889101e20f621dec5110bee006c4d183bd0d5220a420f8a291cea267448989fb14ae158c791441f88aa107a1dec5110bee0f6c271801b1346073436d862f0c5a196c32c865709de25245098a4f0a5a09744688211077a28a471389fb0c460d6436143bd8ad21a5c00d89a30d261164326891320ae0a0c4bc89730ee6384c3fe89fb0c12185c1de8a56883f073436d801b1346389c4fd8217218620244bc425d87ee1a74484852b04b9100e20188910a22073436d8e8f13f6389c4c28a2888070f6c0e686db0036268c8a180f114262c54531851107b313cc2968537107227ea1cec913073a28f486a83c91a390e761988ebd14c6074c52785f10ac2006c4d187d501e227ec1f183311d7a298c030860707b2284c292839d08250f663bb81d3149e17c42b0801b1346244c10a81cd0db60f6486a8a3d08a6143c2788f090f621a3a1ecc1d3149e17c42b0801b1346244c10a81cd0db60f041e48d1d147a114c28784f121d23c2429683d71d7e27ea12ec331142619640e687b50db617dc28986a916f620a41918dfd0782380c12e805307b2100c4fd8e43147a114c7a8848101de443a201c01b13461006791891287b317dc32c85130d5220a45bd801b13461a4c0e687b5145211447ac84a709021cfc0548273054d) (ReplayFast.packedGroup 6 0x10747d641bf813203420d5cebb21b6098a0b9c2791e0505c688a8e5e82df01c47988f7a81e7116c28d8eb2818714c422a874310b60bc441d85c10d7102d6337834c80f31a64899850880ab1a642308547226a459a00dc0f3147a006c4d181ab11220b4c02a8a630a423d6c79e88d1149e17d403c80b513aa030c13b865f1fca07143b987710fca1d4c4e485790542284c1c380a91e01030e0798a3d00aa298c2908ffd129102d602a81d280f30c0c357405581e628f402a851f13aa146c509850b03562244169801b134601e44fd80c3060e02d44a440c38bee196400d89a30d5209742008828816b17dc0e6879f0036268c18488d1064642c452e40798eee03cc79240558eee244c02a80ef0356224416980f3147a073438f8f2513f601ac8b28a290a7a05cc0798a3d1e4a27ec00d89a31226073438f81ab112201540779165145214f40b7861d00d601e44bc821505a602fc06187730e9202d413140c38036268c50e8f75129102d630e81ab112201ac00d89a3042a0b4c0e687a710a23d0c0fd808904d2295c1d581e308520f841ee80c280f3006c4d1821505a603cc51e81cd0e3e1dbc3b98ec70e92210c03c8a651e4a27ec035861d04c6079452b8f490a5a151c78d817280f303cc51e861b1f2a0b9472d40558356224416980f3147a073438f801b134607441f383ed13aa27ec02a8949037e244c1f883f31dee0cc42fb83ed0d2608540358079050a17240ef821b21ae434400e852d09f6068c05a80a7017e05c2142cabb0d4e2aba02ac0f3147a07441f689fb03562244169801b134601544688fe50ee61d24489823714b901560d5889105a61ddc02a891283a306ac44882d301e628f40e687bd0036268c28285070a5a113c22d846908c2284c51481d111a20a144bc80d9018e19cc25a82e112920c1c3bb912922aa144c4fd89d50756181c52b861f104d0b860798a3d08b6284c234839d066237c44ea839b074a144c699428583a223440798a3d0a0e116c509865908d2192c22781ab112207343da828512920e7419889d50736144c24080a9054d0a160e888d10356224416983b883a303cc51e850708b6284c32c8461089e14140d5889105a608940df81d112920a144bc42d380363e6c4d142859452006c4d18277112203cc51e86931fca1dc476391051086295c142915507762992142c0f3147a4294134c61f044f0d5c35f41d19452006c4d181bf129209dc11388d1061208440d5889101e628f419e8ec3018e25d433987730ee23b5c3f787531dd2077c15f82d305a207447aa850713aa144c509826904f7201c24b42698036268c13b80a904d20e5c150426981e628f41f689fb0bb21744514801b134609dc05482a1038215fc2cc881704de295a0e8c01b13460c244488a29018e0cf415780f3147a214c428844f08d20b8406c8ae715d20d941b38ae315ba3bc41348a5c837f089c46885f90036268c1848211035622440798a3d039a1ef40e88a29050a113c22d8a13037e09ec1748505213a14b418d8979018e25d433982e109622b9c2398129157d0c6e7ba877684f706ac468801b13460c2444882110bf20744142864b089e28a411380f3147a293c13d856107ce42741708979064e26ac15242e18036268c1848211063506fe0d588d10036268c1848891042217e40e88285089e28a411381bf149e15841708979063719cc72942e191a206ac00d89a30612224410885f903a20a140df864b064e04fc15290d9135509ee52780f3147a116c509801b13460c244ea83a50712144c1938dfc83a303cc51e801b134611847218e711eaa141c4fd852d0a8e27541f883f314ca3bdc1a2831d0b4e158c52b41bf844e006c4d188d1061206ac44880f3147a0a1422d8a13037e27542898327027e050486c896f18a906fe0d5801b13460c2414280f3147a0ba4282852d037e017c1938140837f03cc51e846708d2113c514801b13460c2410881ab112200740e881bf0bfe1ddc2c183c104f625e406c80c70ce6394c1938ae684f703cc51e915513f622440e687bd122601e4035827b14ae19bc1d584b518460524619427b8c3e3e920dfc0f3147a11a4233801d03a2116c509864b0bf2006c4d1830904221a4c4ea90f30a26174c52e89751e3e06fc1708979105207b413d90ab14ad0ba623384690ba23dfa142c0f3147a119400d89a3042222447aa85030a0e27541f683f107e627ec2af8ef71fd2399c4bc8a571d86158c30a86d8844f03cc51e865b0cb2195c4a48a13050a293a0d5c0f3147a06ac1138a630cb6196432b89491426293c28d828588b602ec1d0849a844f03cc79c8a3c835703cc51e81ab1292089c8848a62844f1ddc0798a3d0202006c4d1854f22a645547a4897913f6244c52b82790c3a19c40f2822713e628a2113c0f3147a006c4d186930756163422784510a06146c50942138ce21eea0d5c0f3147a040479c8a630356284c28d906f0a9e1dda0d5c0f3147a040479c8a630036268c18382851452084c8b681ab13f60cac4688eeb14ca085c7dd8ed4842f3f9471e8652842703cc51e801b13460c1c1428a2904ee0404285851f1daa39648948a6522a625e20d5c0f3147a040479c8a630036268c1838285145211440d8827722da27ec1b8833906b2299433585c50ca503ce52e82e9142603cc53181cd0db6006c4d181ab1122)) (q (ReplayFast.packedGroup 6 0x3940018aeb0122071c54e8249015a1c1c006873105d22ce417281f284932d6c2b4856f05260a6414b8b2516de09240ed41c780062bac04883bd17222d6c0728087001a02b41498460801b00a45ad80e500423d8a001c3bd17222d6c072802100061c1c1f984691562009c3708edb0e5e109c592829920aa02b4581808f001a071c80b8a9d212a08cc1ce841f16dd109e1de8b9107e600845ad80e508d22ac401386e11db6000c38380a90c9215bc2b6902105260a9c056808f012600745818045153a109c84a446980061c1c5ad80e508d22c941508b03012602b4149902088d3000c3838b5b20aa2c0c0c28f3087e70204043808b15622a7458980431fad000e1de873100060ba43ff8b38800700845ad80e51d5e00ac59c800316b615a41f98e7b164a0a6442243f3815219242b5829305523f441578e62877b0fcc581809316b603941de8293015a1c243b480a90c920aa415384810ad63f441578e63167227945c1846906ce2c4a234c3f31606024c5ad83bd052602a432482a901ca02b4381872507b23be45a343bd87e62c0c0498b5b01ca11a405687090ed212041de4497807e021402b446996b611862b4856f0532076459243f396b60fcc5898461052e045c5b7446187e62c4c05485dd0c8e19242e6856f0ada11a454e8497164a0aa42308b6f208608cc08c9013172a126c20988a7114a1434451449787e62c4c23480a90bbe15a42e6856f07b2125c0ed811704a1125e32480a9054e11861f9846088d30fcc08a8b1287e72d6c07280a908d20224041807d168e2a7455883d9024206341508acd172e2bac1f981550e1d120610583d1173111a65ad80e5035e2d6c07280a900421c94393870308fe2c941ec8b47040e4084149846888ff1c9c392870301ca0084101829908d302b400186e488c3045c5894457853602b2214c5dd0b9a091409c840b12dd109e1ce841f824a2e52174cb910ad215bc0468081010e022c5a38ab1153a2c4c09680c505d22dbc592822503f1100e04581a687e712942568b93078a2e3a1f8c02b03fe1b821eec17f01ad0ef61de82dc87b3192411f82a720410ef61de83d30cfa2e4a174c5dd0b9a0ba44b743bd8cf62e621dcc03d20ca41ec5c8842107862e3a118c233046103f607e8e9e87371adc086432380fa022455642c78b3a006a134cae501322b1a086c56f083e15a413481db07720c8c163856b03ee043458c839b05be0cec1ec83bc821b15bc20f856904d2076c1dc832305622c74213856b08520ee419183390bbe19241f9810d06010e6e1cd856b0ade0b1c0fb841f0ad209a40ed83b906462c6418b83bd08ae071445c439b8ad615bc16381f704d2107c20e83b906460ce42ef864905f20e6c1f88b3484d3107c1dc832306720b1c324856b0ade227c0fb83bd04d20fc459882d51e5e26ea134c56906460ee42b5856f058e07dc19d83dd04d2100a22bc9af0676246a214c323077210a422b8a8110f5115e19183b90852114619e834711e110a619183390bbe192478e442787b2238a20fc5df06460ce47a5841f038210741dc83230ad215ac48b833b137a267c4d789b70cae1f8220fc649064e0a9220ec5cd1249100e5b282b116810c8e19183b8880315bc2b68047013600721ecc91b038a22820f9c56b0ade07ca1ddc72303490e6e1cd89bd1472257a191c323122d0c965708af70b0e2bb2191c323062e0d32191c9a71e5e0c8c16385cd0ad6100c0f283d904da0eec192841f06ca1ab420e840114fd107e5ac8b8d0cfa0f4c5c544018ad60c1c200441d96aa2e0433e83d316f10c9616382df064a0ddc1b781b106c50c962b582c708060f6413683bb0ad20794536832304f20c0c4b887730ee23b1c3f28753106a0c9446b83a5064e2562192c3030ad615a453686510c8e0cb41928a7f12b217c435482d5053e15d42858e1488070c8c2b5856f058e07dc2b485b3168110064ac80bb06390fce19d83f1933e079447843e18ce2185c19d90de87bb15a42b58921124e166c48d43d994fa26040f2892885c32e3c2b98b26821f0b8458b410d821a043c74f434d8bbe19241a643bd936624ca1ddca1b03ca25a21dcc2c712f90e9e2b585690b650e965d189031fc90e862b4856f03ad0e7654e83fd17210e6e458830b061224ca1cbca9916de0fec5ba437d951a2c3c1168b0c869b42cc17f43358406081c58d431b870e1262178cb190ae62ce2172c56b0ade07c47c242e1a04e2c32163ca6105c215a42b782f105260a145b282c7065a076c5968295065e2e02163c28516ca0bc4149831b0c9215a417282c71cf62cb419a829506562e02172c31b0ad229d41788a61069e24ac4de82e5060608d455b42e586360a145b282f1052619242b4856f0ada2e0414b8295060a2b6459688d91cf6410c165805d05c90bc62b4856b04d20bc419782f106360c9c4af42f185e21734356433594ea071446c432394c20b8614282e086430a647e8431d8c923b820b6c5dd0b9a05b2170c68505c10c6e34e828505e31a1412e42e9825e102a172c09900390b862b582e10b42166c53e42e18ad215ac8758a72847f15a42b7823f03ad0b4e3448b6100350a8604e9044850b15a42b582699e5a16ca131cf53003508d6107823484bb198c53241e38cc6006a0e9c20d0d8902c6106801a804702c4006802283a300f477241cd87fa) (ReplayFast.packedGroup 6 0x14441c9426980060e1c170905f05e103ee57b8b2d09ae2b645c08b9f02aa12b414d870e80e7010c74f80fb00e507a63368279018503d6021807504d2010c74f808f03520f442b78569018a175420b842d0856118c07a8af709561b0c1cd8b8c81eb15bc0d48569018a010c1348417085a10ac07a87ff000617542ef86490ad62bec57c8adb160a417c0da84ab0b0e1e5436183011602267c39c810d068607a207ac56f035215a406283d100863a7c0478269082e10b421584630c92191c03c87ff064a12ac07a80708957064403843258006191c32485690ad6029c56f8325026a15cc8168a4281eb15bc0d48569018a0f440218e9f011e09a420b842d0856118c324864700f2068c2ea85df0d860674180810d019a03d435b8b8481eb010c74f808f03521ffc2b78569018a00bc07a86b7166d03d6001837b0ad6161c82f899f0f1e03d45918343067e23a207ac003004a15a42b581b50ae61b3c07a8a4288c7192432380790ffe00bc00180250bbe15a42b58b3f16562c2457a8b9d175606d47e4837b0ae6161c82f889714861e3c0c886cf060203d44d4426984d2051c0a481551f5210b4584426980863a7c04787ff0066000c03a8417085a10ac2318b3f16760dec25682690195118e04780330646409406482b516c612b45ae43238e1a118a07ec0bf0066000c20b842d085603f45cd80cb06f609a63898791075906a604484ab0646022c5a582690352051c0aa8fa9085a2d3a0d4c26900863a7c04781a9169e10b403a41a983521c8c3869025095a0f0c5a4426980863a7c1348ae500be407c57e8b4f029e13947d887030e4a06a2272cae500be1924323901f00f2010c74f8269000611b423c8b4d081225bc196852a89af2c2c55e818d1755131e0418fb1138a4222259c09302964122258c72b016512ae04480831525129e00d86bf0cc5120650886cb142911a60458ab488cb283c2ce8a0c88c3083449d443b8baa17747dc8071032e10ea1dcc56b12a20ee416385a112a9109e33d801a883f189c80d400380060e9e1e583a687e7060403843bd8d8e25ea1d3c3a705a50ee62b5895712a10ea60bd90d8874f1a1c1d3426b8baa0da435f425983f608bc12c826a873b0cfc08643318662075a124c0db1c21071e18486a882db19f400d40fd974e2e6c2568af281370d0c086405f813a405a006c9cd130e03c4440400380062b4402f849f001a2e4c04d811f026e04ac09a8b0316de2c4c54e80eb038e256c37887c30151026e0018ad1013602640068647172a12548b4816c8137017c00685dd0c8e173457584c9013603f45ca849504921ac471284368493003404d8b9500062b4402f80fd0c8e12541248b13093e0474099839d1605003602f84d900190e7654e80830e21003602f800d09762bac04d8b9501fa17742e683a900be003425d839d15d509262ee85cd049105b62e68e9f017a05b42638436875310dc1e7840a873b026c17241f38772006a02fc00315a2017c86c87ff03e63e141ce41f380062b4402f90d915d6026c8b481f2873b000c568805f21b22bac04d916900062b4402f90d915d6026c5ca839d0bba17341e7840b0d5610da1cec00315a2017c86c8aeb013602dc74f816d001a15641e287ff16722e545ad82b5079e17542ee843d00860e744b241f380062b4402f90d915d6026c5ca85dd0c8e173424a81f316260926093812908261ac421b41f38c8e000c568805f21b22bac04d849517262e5400685cd0ad60ef44428889110e1434254887d085e2e3a04dc00315a2047c04d40fd80062b442b7856d22d2404c04dc12b16062c4c1de824880bf00340018ad10bba191c2ef85690b9a15bc04d809902fe416406a81931d3e2c4c58182af1562014402f8135026601745ca850716de1ac421b80bb03b62c945ad80e91fb6080c14a8eac81372bac04d81f31605026e0018ad1013603f20f9c3f3001a000c56885dd0b9a03bc0f9812b024e04a40c08b9508261ac421b80b71b4507ce07783f3028e00340018ad10bba191c2ef86490b9a15bc2b68b1301ba09245ca81f302662dbc17f86b1083e109c5c8840b086e069c05b84950e460f1437b8b8f20c60ea4558442787862e3c38884a9079e2e4a20fc56b011601f45c88ab10786065c2168b8f07a22e0c8238b9905c62ce42c3899e83e72c4c54e808320a60abc5ad82b503e62ce2124c0dd04910fce0a3800315a2138c0808b0308ca025c09b812b026a2dbc5898a9d0106071c7d543bd80062b440a481511606100455843b98ad215ac81543a181323a7a172c5cd0d5500365cb800d172a0e8458184e50bba191c28085690b9a15bc172832d098e0ef2172c5dd0b9a00341dc8413172e2e541d08b0309ca191c280800315a215a42b7843701760b941dec1db164a28dc4a181c5118d0b960018ad101760e8458183b9153a2e5c112904302522c4c0a782e50ddd0ee65cb800d172a0e8458184e50bba191c280800315a217340998b6f0d621a9c51f43a180062b441d0811b15390e860018ad108022ac45cb8113162605641dc86f708c50ba606e81a6801b000c568800d02562c4a006c00d05cb03a45ad400d972e0034581814f0493000c5688137026a2dbc54e86ef038f089411983a1164902a6268820d09a90036001811f15a1000e0018b5b0152081c1018b4707b22c92001c3bd16b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11f2286c6110c1e182c47c45078a0e458444445078a7245ea27ac911088223da26bc233096b15cc465449593420bfe17f89828917122c31586291ac5122e6a986271aad11f66cd822d17d111463148dd487b7061409d431992fa114444a42c191e2218c1a588e485030cfc433427d8b360e92134ccc10ae632e2111cd991bbe0a6465a41ed8c9a0e9c24a406f863201bc357858f129a0a047ce811f1dc101be18c8e5d00dd071665a8ca505623262037cf390b1e2904856858f142e01bc18c86ad0bce3af4196858f11aa1a442b081c513b20f6c4f48a61122e1f7c10786110dbd078634890ec80df163c529406788fa146c520826903c2019c287850708fa146c2938a4908b2113c292850b13b2269c2fb83db1d2a253432d830704ee250441086a90a5a14cc4f88339105e20a444a91050f9606c452d84f50c4203bc0cf806f07de07b41118fa684d30784033847d0a4a142c4ec897d134e17dc286894d04d2245a0f0c47d0a4e299a033c5130a1e141c23e848309121164245864b089e1494293851b08da299c42b885513b229044be8f4f07b633a418b88950ab6135c7a682f91d4614cc06380ef0232048c0838339122e1f3c63e8d390e4233ac5e28d3507de3ba43dc80eb007a019c3e381b3096a06bc0f0837b0e460b0413e804a8a273d3c0da450f88fa1164516450788fa11642838a2c84d30cec13445078cce141a286c64b09163b8223ec47d0a0f120c343801a88fb149c23e432181260c82282c98b054a0a0c0f74501812240f2070c0e1095202a227dc56307562002278c4bb09df05fc86c44a5812e129406544ed86863e7a275c5af1e19139e0d88f2684530d4c11442e186a63db207bc09702be03da0fcc1f905361cc438382e0884719bc1d586150a5e0f7c22a87a3084508fe273823f1ba60fec6e7423f87fe08fa273cbd717aa0fe45e9422b845e08ac5e744e58c8e1f7400144d78c8e190c51241f18c3e07c20b9c33d02e509a613b82688903083424040c38cd6030a177c34105dd132e1a0871a88c703a40d7443f8bc2118a20fc43f083d071e2fc81c689671764137449b8a663dc2109c33b04250b8606d82e0892f024c81e417782ee3cc2234c3411fd5118e2e98f3a88af19c4762443b8d1a211a21cc02520d50b8604880ac80030fec85d86f100b2000400582e080db05ac06d8091095a01b4818442b82963052214c6c9003510062e585d108790eb60ab816919c90e8625d80d6873b02c444241a781d6069a1cdc077087201221c9c22f092d032e0a480ca86b701f4259406d8dfa1e44036800b07590b36072829905b10b261668f3305910c96327865b10550c8e07481a48603008400f8bb485ff11044c442f187a21a12175c2ad054e06e40eb42e1804a0fec01c42d38b96176c12942a180d60d0462e42698cb60c1c1ad42498d96006a11fc3fd1b9906d618b88ec835300a412440fd8a62250207dc5611dcd03e60b2815d19d503d661d816118010336325849a81930bac27840c5856631e204dce7d00e7121c326405f87a20b4a017c68702d9003e001808300fa017c81b8a8507a21ffc5538a9107862a7c1bd8587001e2a240178a8b012e052403983b10e2a4092039c3c3153e12a41e78aa2805f000c1e18a9f06f610040c68a87154a0554256908f1015003e041805f00fa2a14150805f010601f454287ff152240dc1e88aa707862a7c2c386470bbe19242b58a8b001e00bc54c82ff133e0b8c54d9071216a0f3c262402f80be020c0d4807d150a1ffc548903707a22a9c1e18a9f0b0e000c11f8a8f0ae60d9454585d50bbe19242b4856b15360c040a6899f112e064c361809b1231003e041805f151606a403e8a850ffe2a4481b83d1154e0f0c54f8587000617542ef86490ad215ac039823f151e15cc00784ab1d3e2a6c180814d133e225c0c980cd0d860e744bf400f80be020c03e8a850ffe2a4454781b5000640dc1e88aa70ae62a1c04983c3153e161c1bd802f004a15a42b5803b018a2a6c0a6800f0da2225c3cb87190326417c1d880f90a5e2a92062c00307a22a9c5478573150e19242b48191216a2a9454a82a9029e0a644364073834604ea02fc1a90116000c1c385690ade031402f846908522ca402187ff16ea2cf407a80c9160e01cc1d084ab15aa2e1c14d814d1cf103262b78569018a2ca400183870bba173480c8ad503f20894744806280e7022c02f8aef160e0524191808b00be000c2b781a90ad2031459480730ae62e8423480431d3e023c3ff8b3d0066032415d83c708762e1a07ac08b00be000c2b781a90ad2031459484690ffe2cf40218e9f011e0e1c21480330e5a1cc438380f515de3f2c15a8b5e81eb2dd41d0845715a901ce02f808b035211a43ff8b3d00060e1c2148b750ade15a40628b29006600d4324856b16be0a9414a894f20961cbc3b182d903ca237a02fc56f0ad607c403e805f079e2ae41e18ab3000606a41e88abd0ade15a40628aa90ae615ac555858700e61a0c534407387a219e455e405f878617340d480f50242048c3588003070e4064323849b0bba0634280805f01de010c74f808f0ffe0f442b78569018a01f4019856b099601cc20b80fb01fa09a45608ad715862b1456985730b0e12b451740fd95e62e9c0aa80fc84d300cc001856908f202bc38087070f1a1e1c1348a0b1432) (q (ReplayFast.packedGroup 6 0x1a3c09d80470c5e0dc434381ef079a062c32f860f04e2089412183c10b2a09741e083390d0e03bc1e483590222363c01d86090c46079c02b84c50dda3b6c18886f70e4a081c2fa8576840f125427a8cc90ee61d243f7825f0b361aa20c5c1ef0526095c0c541e78d760d8a0c5c1e703fe160c0c54047808e0e5477b41e78aa603946bd418b804240ca000c3cf000212c40048301049608f45ea80bb064e146c4248fe103160f4c23680bb19420a4c6e080e501661c243b485a303ce081c32e865084970f4c05d84b10a360c9c0008301047a21247f0818b0b4600240f381fb0c6a180c04380010962002423681a91a220014682418b82760db4023818b022108f618084b1091e120c292896f00860c9c05d831d1c5e0ab477b824b047a3ee432284308603000425880090602310c05d8ca1064e2654149846d1fc2370407280b30e061c941cd8bd50cb214342d183d30ca11436650836d1ae604ec2e0859302a2342a1cdc12f024619846b9430187a60c042d184b1023206c400480010a4e122c34286370c4e08e4191c15d1a210c067ae8001879e000211cc24911250146306801a800302ec19384b1091e120c293831d1c5e1914000805103620da41e9868504ba1b0435f85cb0735014619382ad063a0dc482e867104e2017409d400187a6000405d8327078a0da42588119025e38bc156848f0906149c13882390d0a097435f85d9070a014477b4001864e38bc14182730c8a12c428d8527109202ec1568fe1063a26542478525001211b4347813b07a60dc42c9862f03de0ab414986850602198c32f8271044a090c12e868501de0dc419c90fb06b204446c7803b0c46015c0008edb195a17d439283228003143400f84b909ea125466487730e921fbc74b86a90be615d40fe80008d53006c43787411119198e3178256860318bc180860f0b0e02cc38186628d1f090413846719dee19141388075048608e4218c3eb08620e12331c1ff0b061b822c3c0e501c6036c66f45838b0e160a328cca11bae37043288d0a8aeb330c6398bfb041615d21adc60306b618da330cfdb1aa50fc601081a907e233c232fcbbb0c4e2efa2bac0290ae9197601980871bae37046858da50cf60ad416d44b1864e12c2117ce2f0c9608ba32cc07b010e310a329c6271a21194610581a88c873ed405980e71a1918f60ae8d0a810302045db46379886189c624463597b2189c5ea4081975e2f545e08081035111162238445137d18c6318808301162f52318cbc9010e35ca2fec5fd185601ec5e4462f8c5e18d431843ad875a30d231ac08701022eb2318cbcb00f630d2317c083011601f45d843ad875a361a312c15102aa311a307cc890c4e323225cc0e901ba31b2212c4b9084a310a306c59f22ed182e6b986271aed180e6518627194118066158cdd02d635d22fec08300fa2eba2fdcd77194631241ad8d568bef353c6aa8d4b1906354c6678bc7005607f40488e2a8beb322463b815117f917ce6368c8702a22fe2004c00907a617cc3258e388be700241e68f7c89eb13d4479407f80fe30d22f6cc250bcf054466b43a79996388483a8d36817302e41d38fd88b93009c60744b5845a12d22e2c07f010a2eb22e0c0e31cee02ca033c83900cd16fe0ac81511a79166e0ac815118f9055e0a881571a61164e0c380d08aeb054448e44b1817638bc325827a8623027406a40058526039423680b30e121da416e867f0b421c1c3c3870300420c9c0d48eaf07e200141c783770b46079c67f848f19f108be1e4822e801318a4193800884af038c258422f879e1262004c00904ca0dda004c00903cf02ec1938995216e0ab2004c59b04ca07ec05d829308da0c9c4ca8e2f04e60c446598db11bc60024856868504ba43ec00d86cb14b224547c5897a80133ed438087350576095c7d181e702be00246ad811517ca08bc042857486230c9c2cd826503f60a4c23680df0b7e3ed42c98709056a1da43bd8db505ba42b418845bf864e02ec4ca859b193a0ad485686850853006c365897a84bb10a412e459b8176166c2d18c7e8b4f18ac66545a381760c9c4ca81b10b3b3f84068459b84ca07ec05d829308da0c9c4ca81b11fc203448568d1f1a4e039405987090ed21dec16e83118d960c4413389148b2703947e780b2830717342ee840e82fb05f425d8f1303060e822c4c2a30c990826120806283ff00ac0138c2883f7081c0ff820903f636c20ffc2071b4207fc6e3420783fa082c1038da68b0f07fc1058d668b0735bc0fe8d7e8aff35f40fe8d6c8af30a5c14d8d9484ab080c12a43a58162284207cc5a1074903d62bc80f901e915e660c8ccd02d635222bbc57717fe331c83e45778aee0c8c5fc4577a0fa41942108cc48aeb3aa402b4571825604a4357406d884201b22abc1e50a7a0eac2ab44af88aa12bc71341e981e207a22abc06b0c3a3aec0d5875d0b8e3922036c07b00d9154e07380eb01da321a2a8c5dd0baa10f2011c0e50532008a2a6c021206915260758ee2898f0fdc2634505a16e141229dc97705aa006a07cc14b01f1148e60d8d3f02a2333a0e4c1c91f250a4600982908a3f22cc06388c28a3321ac438885f074a222a289c0bf1a8e05240a88c268a1f146474185d1210111f613b847c8a0f141c44a8a2d0a66290211bceff046d0a46008829088fb09d44b0422b8456) (ReplayFast.packedGroup 6 0x3e4093827a81f315d4005844104961462005c01b088a0bfc8b7858300a2190c00580f9060e22f2039c4df07a60f3c20f863503623e3c1e58f3f078a00040ca8e9d0d2e3ac411e80d7064640e40388143052201ca191c559091610042be84410c56189c19186368883122c264865d085b18a40ae8d3686b7115423441e78b82122c0a481e70c56194a0f3c5c103ce18a428942f38296317a0cac6511e5e13848568f2f079e06541e984e1092218d433084870d2e0d6c86c842d084a455411e80bb02520bca216c19506b6436479783cf07a6122c09485c10c1e08e21adc5ed032b19440ca41998492275c22089fc832b0d6c79784e10a4e3cbc1ad83cf0cc2138424186970002146c0988139032a06642bb83d304720bce216864d05e63ac431e419980321384236814707a6122c03fc5c100fe166a0cac35b02623cbc1e781950aee148a0cac35b026206640ca837483330d6c098835903310d6e1ad836b04890d6e79784e10b4e1aac2e586bf0b461814287846d079e0f4c1ad8559078a4434200435b828e065c1ad442d885a17022d3c3cf0c050d6e24585c10b4e18a41ad45a78b82039c24585fb00fe169a301c6031e5e18c41b3813d06ae40e406b85238a4608e2318c6bf19ce17648404603836218c22cdc6030c52169a216c42d0c52166a321c62b047d18d632286428c630d641ba45ed86b204a41ba418b9862062c0a581491819148e291865f0c6218d42f646458c561912289c513091515de2bb866187a6107a122c24504e1197e31585228cbb310c3148c5e8c1f18d4307465987a61a12328c32b04e119163138dda8c87374c3148e1e8c7b0a440384635829605243158c108c6318ac30545238a46183e307814b02923012307cc2b02ba3372305cce5186a05746a245a386ce1afa289c1491a6d10ae2d185130856351a20fd01b083e18a45a545c19b16182a21fc3c50796033421f82f88b37166c6b081491a6116fe2df85c1182d1836085914c8bef102c09a8182881717342ee840a882717342ee8412814f192432380a68beb026406a45f38cce19a4332896c8b9321f42208882886700a421945c182aa31922d1c51319b107c60db81f08b3705340a98cda8aa30f142a8406d9baa32846218bd51ba201b468545938b9a177c12945878476091c2f2458393ea11044e745778d2e41e22bac5d11ee5154e2e58e8486bb0fbc1ae44318b42167c4ed40b9817210c2286cc7f056632ca26bc211205d13266eb84c504950d761ae801c898b354c31e8c4285af344c6ef82bb1b51002e5f68e0b1bc6380416b800a8973108483b438581c6247214dc01d07de0e1214cc4b9053632dc14c8d9a848b04f4122813e89730a6c14b8295192512c63718a7b14d5126647e8907123e108c485429b9b2e32b414d8de08223004c088444780a224b44b0897b060e381a1f8c021004a007c5dc40819f5e3ecc040401987e20062219c02d0b9110c62c38c6701be321a216c42d029a0524684442d9aa2054c66744258ab210cc84043f1811218c200cc631011a02145e54015802a00621cdc2f50c990df61be8149029e34f21beccdb02aa3592087c10f06fa232a1cac003049a2a4c5a28b5109ae2c6a1b6cc3d06da33b2125c24b1132167c44b436d82d236220abc15718bd0c061808de51a520ad46db4301860234641588cfc86030acc15d8dac851b0acc15d8dae847b21f411e888884af40e42aa8fb88497168444d424384860174138424380c608247af4111802e044211ec5111125029e0538e9e845f022c01480dd21223bea102c28d201e39ea006c0290019062e610815119a9011e014804681cf022421240398072109205cc0e3097101fe04990488073023403f400b804a1b9437883ff20da002c01c404d809a0072040c56f0c99019e1488110808f00b40158cfa801b00ac0138c02801300246598205191d0026101820b192900162588527000200240028081000212c405d869701ce04c40bd899501720342002c0010962149c00280098d0e0972002c081017612c400080670316046409780470a4a146c29380090d0e06c47c780050c0632845db8c83079a092400683fb193d001605d84b100020204033818b08da0a4c0048527008e04c408c81b10d0e146c32187090ef600146e48d53049208e418780f1147d081e22a879a800b002425885270a36149402380bb0002062c097811902621a1c0d88f8f040e265471782ad0c963df485b83cd0009081e0438447178e092400640678a4a11341e4842d00ce1262073c047064e0dcc05d808106b240e482e813a800b011c0fd800100120a4c23686430e06001407381a907e23442002c047000212c40048dc3000a37620f3cd731aa6052468540818316168c258818b026202ec117818b036202ec2588131132a046402380010a4e00242368687047209240408bf7188a301460d80932142087a040c0270012011c258818b025e046423680bb0a4e00040d886870472020432c8131132a38bc156864b216e3df42fb83cd02ba180c0fd8d0d01264182040cbaf178205745e34035806a1964040418b808e3d7202bc2491229011e00084b10a36149c02381311c5e192c7be81b106d2168c1e086870992339c12e40479092000425885250a36149c00480bb08da0c9c4ca831d1c5e3f84156864504e6192c1418f7d0792))) (q (q (ReplayFast.packedGroup 6 0xe601a88391e5e006401c827d09c100e61e7800100323ea401a8f491e5e002c01c84e107a6172423685c102fa0e9a039c4090899002e01a800b079e000401a8073025e0f2c87a86bc80e700d400c8f2f079e000481c8115025a04bc27083d30d5e41bc31a80a70479006600080191d1e3ee200cc1b1006a0d640d040018cb20004073801880db041411c401980ce000601a807300023ddc06b4001806a20e40398659000200640368109806a01dc7a484e107a609c4247832d201e0226124823909620472036c01900020bcc1384019806a0004005c3690d81000632c84e107a60004236800b079e042400c400b800211b401a83c500e604f478c83cf0112170419183a70c5201b2000c001215a00d41e280730cb20f3c03b83d308660f2c005811901eb029c11c400b80ee11b47a486350d821af419c835306ae0d9c2e585d90aa607d42be8efd03f6077400580f5047904160828629023b16fc6c840f5849a03d414c822b115e1b2c456401983ce006207acd0b1baa05ac62140a7891603d4053865c80ff00d41b08359036201fc01a8361033a067c06a801100e901fe188915e8033122c00c807e820b04143004089811217f2084c12506ed04163128a791a1d03d6313862b1bba34440b58c48814b03d40c5862706f901ce01a8e8c80cf0f2c1e7840c806b01cc01a811b014a13841e78073006a121c0828555078a3cc42a585550c46154420080670d7d041601a8073023e04148b48073006a0294082854f02263cfc24384ff19c60f4c249811f01de1a5c326811d028209cc3578581049208e4258860d0212015c88b842906ee0d1c132824b199208543b987490fde3d0c7858a008283121c32681b92025041603981410baa041435f4141806a121c03986970c9a04740a040678d2e1aec0334141806a121c24980730d2e0f4c2ac818f02f21afc2e585db0afa0504129827106e505061518080820b063c2ac40a589be0652033c64d05ea363a01ac03504ae0f4c03980350246019a051cef70555019e033803500e6018408a842280cf196427084e5028201cc01a81211e2a045405186bb00ce13fc0828377008a08ec12340679e7e05042ac8073006a196427081211d3a1a5c0228f150146019c4f086bb079e03bc1248f1106a60d5c4cd89a500ae10a41e2876f042a1844745843c80cf13940528066814700d40518072828301cc0c7817905fe00d2033cfcd039e0d7201ac659006a039c1e7806681cf14942704067828600d632c84e1215a0a7432c84e105c20f3c039869702820d5c79880e70a9615440338fc3053a196403981411e620f3c073855109c21a5c17083570a96019c2428035028a0cac1b2824900ae234c4eb8267047d039e01a8659079e0a7403981411e62419c2ac84f9028a0d941e983230cba092411c916300ad00d60a086bb06720a7432c84e1000211b417083cf00e6419c08b811906d20f4c1e28f3f07960d5c31a817703ea07ec0ab854b087a100411e85750afa0924073859b096200d40d48d1082af156427e827a82830a740a0854b19cd05060a086591d960f4c14e83cf00e6419c78c824904720db40cc81570036167c52c41418cb23b2c1e9829d09c2000417083cf00e6419c08b83cb0d7e172c31181770afa092411c84b10282383c62f81691a6d0a7632c84e1215a153c170899b0cb201cc0c785550a5a133412489a503323b2c24c8215053a27f452c84fb14550b86039810b00e619641e783e70ab20b84270811702320d4c21f436d86da189c1d644238242288a051c11505fd019e051800100cd0b2676582c887cf03fc03943238b820c8c2e443e3868e155a123c2471cd50c8e31586370c4e054468842ff82420dc2179c32b02890a764e589bf13a2108c4e3429187ce3daa039c0730329090e23f81ae82870f2c2064073879e01ca073c629048501ce03986cd01ce15640a183e30c46095c1e2843c84fb3b3411c4243848611f4454826711b9050e03985250d9a039c2ac862304fa04f42d1814284fb0f3c249840c8487090c133890f11d6237413e890c8497267c4778963132e031c3af42438a3e22cc44e875f1199022604485c481cf0d6403983cf0a4a0f2c87a86be8073039c01c407380e6065632c84e08317182c0c5814b0bcd062e6128149182105062e4862709ea0bfc8b783410495029e21684c480e7065434b84cd1d3a01cc248848f0a36137c7c7899b02821564758862301ae062c09d837706e209941388339047601741238243014e17944f083d71e7e015c1248239085218444d28f11042a1bac71687b91466126c522418b832a0004039849109be050428d8eb101ae15647c783cf091e3a741e983c51e7e092411c818b06d2269414e82910852413418042918c4e0a4214ec4010afa12c4148c97b12960cf4125cde91bf60a5c660418b80e6065474e84df0002120c0a0848f0a360f3c7c78eb101ae0f4c1e28f3f04721a5c330864d0c7a0c8a0bec29d003505060d8817c80e70654039813f0926050426f83cf1d3a0f4c79f824b21b240e41bb8243049208e4258842b03160a4430582f31ac50a461fc89d684970654039817d86b20dc2039c1b100e60da431840f98602111a039c1b11f1e137c1e58f3f078a0f4c1e78001032a3a7423680730a96116c84084250ba215f4318833906ae05f40fa843303f6) (ReplayFast.packedGroup 6 0x38c48e86e7087214cc24f8b9f085e2eaa071c5690ade070c0eb8b2c80173cbc2b585690016277416389e280f301e42e680e30d5a0cbc071cf2f0baa1af40f1407980f2017e1e7805e80f301e479786490b9a038c0958131025e0f641538acd04d61ab408681250772060a092c3d3026d038e2e681250d5a049403c8003070e192414280e3026a047c2fb8139204238bc7f0852b1b4607740cb807683bb3cbc00183870a8a10d41cf83d4827301e4092834d01c604d41428649054a164c0e9839681c70a141ec831d159a038a031c01100c5038e79783b9162e2d945968ad9001e038c12141379e5e19241ec82a7159a0a041914125865e01e479785d506ca129a03cc07902560ddc09b807980f2173409c86ac80f301e409c834d0bbe173409782511e5e19242b4856b0b660494155839503a60f9a09cc13100f1049632485690ade0a9c0ed407980f20dda087cf2f03c501e603c828502720f1419885cd077a3cbc00183870bbe15a4100824f021e07cc0718ad916a22cb45cf901d154e00b4116854c80f301e479785d50b9a15ac2b786ad050a07cc0f18ba515b22d445c086bf06ae07dc5978125162e04640978b0b154e09f45b24125800611d400787c680f30a140ee8139024a04c419782811e5e000c0f981e3174a2b645538b0b162e01e423a84c683bb17341408003070e177420f8f5703b9060e0c18f2f00062e8455383fb1f1a0bd21cbc1831e5e000c1c385690ad60e5c1f68b81001627721f6c003164215cc5c041dd83ba2842198c003070e191c32085690ade0cc404041dd800615a40ee40e381c603a456443e7800615a454c8b21096a2e0203cc6470c9214ac226854b00f10ef60078b0f010a2a3219ac4c301ad08061de833504022c721dec33516850eb600d820d08c90e9e7f384bf1cdd0e962148976873f124427041e983d20e7c616815d19bd0e7e0a58149180d014602890f887030e046bc4343873a006c10683430682263a1c9c53b128d0e260cf800086fb09b449e43738472223a1b6c0d301ae005c04f874e85af19f426a428d851a0b5c69082b51b650d862108442851b0b5c15982b119e9029614680a51a350aee6368c970576329a1aec01b129a1ecc49643518af2324414a8ca68687006c10688fe8647118400d40b58c96113c1d5866f0f721fb405a431b84221a4c88d42ff8b620e7a17ac9e70d9227aa0e4c3ab03910bce2588a6e85c318841da85af0b210b3e12d893e85531154333852f07563a1c25787d10fde19e440b40b5859e02d20f8c1f105510b3612489a084c73cbc13140c384ee030a160cecb14a90a8e3398279102507461a181d110190a7636389a0848b13b471e8244853314bc4fc4259807a0962140c6470636000a0c1c003070e060a0f6c6490c8e07b213ec497138a0e4a13dcc5b1abe057469742738bd6241212ac6af04a9098e00d82630d920e920cbc19706e1095e1a8837084ab1a1c0f140f981f228ea129c3cd0d11092e44a88930d8e223a123c94b129a1b1c4a341d3848e074c18588b4848f252c49783091151074e4698305134902c600d80b103a509161a18cc8847f22dc1858930847b1a2c0f1404d809a10da11dc45b0112140a115c3570591082600183ff07f22a82026c003070e018420940158222005404e804c83d3334460e81511a81074e0e98a1683cf02c450a41dd949a0e244e941d19c7a13b20dcc9ff0d8e27f2053cc39014e34ec0a88c628287050c1a482c08357006c10689c283430dec1d840cb812e032a0cfc4d909ba0cbc0cec4810035066e03e90b88213038c08441998a4a391a0c7cc09185d05f619f81e882af039412a414386760a0206ec0eb0949032e06e80ca8283080c166413d8a6e132a096c2491f0504861a381aa8213020c0e841058bc63b3a07cca410d8e28fa07ac72708c5039e1de897c814f05540ac8c14814b0acc1588d00814737742288e208113156c2af83ed210101fe5de909517fd01b60368e1d17ea0fec70d400b8862002a039cbdd07fa0ffc6f5406d80da2fc41fc8bf280db0ff41ff8e1880730c2c1828986806b3a84840401985d60772000c03510720002005c95313bd000679784e1007200d4000806d0016006403f8fa90922124c7a48f2f07a601ca03fc11b0335006600c8039800200d401c806da1b20d842fa4039807200042488493006a3d24797800b07a601b403b807384e2403c7ad808880db0d648af4039806a002c79781b100024364248811320de15c409480bb09260f3c2068f4907a63ac41b48f8f04e207d4807819901f1002e797800b09c100660938000801742b41e78035000201fc86c8f2f00160f4c03b806c80170f4c01a807f00ee000486c8f2f022603d2000c001006a1a5c36086bd1fbe17547ec40018002002c01c806104e1002e01a883900e6029c00c803900160422039c001014e01cc01a801900ee048c00580a307a60292051c0350d7a17642e58001014e01cc00c80390246172409c86ad09be14ac138850908ce017412080a3053221aa053c0351072002c32c80351e92029c1e9801900ee13847668ed10111029e0538659000200e40058019006a20e401a8f4900ee0f3c27083d3014a01140908f1504123a747e68088814f006432c800109c2029c0908e9d0471029e0058245007300d4000800b007200641e990390209)) (q (ReplayFast.packedGroup 6 0x4fe1b2806506ae04fa0c5c51b00bd04fe1388fe10a0a1a5c10d8ea103160ab405d805e80cb01941248a3a80cb005402c813f035609e400d82490cd2193c5138065122106ae1328eed049227e41778910827f016400a86a70d421a9409f8eed003609244fc866912221f5431c879a827f005402c86a70d4204441248a26822319cc10340658a660d6a02cc35700b208ac4bb405980ca1a7402c40659e5e0d5c1b2897b1d3a017a02cc357074900561ab835312c23cbc00a8353059900561b2835906a6099419c801510723d244cf80591cba26e44778879136a263403585b680b30d4c00a8f490d7a172c41c833906b20d9413280590d66017e0f4801a80b3267c4778879131a0bcc7cc401586d20d4c1ab835906ca01640df86970d7607dc75c80650a42017c3028015027606ac06880d71dda0fd202fc1bf1cae017c06840659eb63c5a031c45d027d017e031813a80b3006c1b4835306b20d9402f899f06ae2694438861f00ca3bb48a5821102223af424a844d00b108461db90c480cb3d24032851d22aa1254226805909f21aba0f4c20d000501967a4861f00ca15641da827120160ccc08881e905aa24ba0fbc3531349019603b8071086a004c805405f86a623ac1ab858503ea0d941ac835306d2099419c805f137221dc72e89ad0b0a16cc163821080bf185c0f2836506b20d4c1b4833900ca21e472e887321961fcc36e81f700be0ccc434887505aa09d4864406583ca0d5c2c281f506d2099419c822900ca417440c82370cf633cc0a48d4c846f19ec6b3422983ca0994114867d0cf62064108823707a635aa11bc15107a633fa114cd67187e0544679421183ca20646b781511a0507de1b8837706723c1209bc13701b107b600181dd841a08b2001c055142e000c4c7858f03ba07b444241dd83ba22fc001898f00aa0d7c50b41ed83ba22fc001898f03da427c4b383150442393402a8a1711fe051c1a38fff1d9607bc3118a0f13da3c643d741ed8006263c02a8353142d077650a81ed03ba24ea0f6c003131e01541148a1683bb000c4c78055142e0d4c18b822111fe0c2c0ee80ff110a3b2c8668a0f03ee0ae44b341dd8006263c02a8f8f142d02d60d881dc80ab1ad4131400384c623fc12b800312ce07b4442833d04f2284405a8a0500aa3bb4664823713d902d6127801b0006259c50881ed110a0cf412b8201141e187c308821104f202d4504915513da01ac09081df0b2e0f1c87d40b59e9214b412b8211049e07b4442800312ce284405a893b08aa206c124850b1ffa285212bc24f003622fc196848080ab07b444280b5127603bc07880551411093e508822b8d0e137400041ed942207b44c2820980021a1a0f6c22b0035000e00180b514e224ea001c2631eee02d449d869706ae3dd400190d903d902d613180b51421076e0ed801a816b3cbc05a41f18cde082205ac2df03e202d2115c24f090107c612b8342816b0cdc47f81f112ce095c1138f7706ae2214311861f0a5a27b450780b50ac6455c3ea8a0883e3006c47f827705aa07c4507859f1f1507c600d88ff042a09dc7a48ecb0a5a0d6444281f1143a3f9440a8a15117e213c50441f18c3e0b5433487730ee23ba40ed82bd1e8a031c0ef89ed1d4a281205aca1106ae22145028eb1044e07c476591550bb623fc49d8a0f13da08ac0778eb7131e1a4c10a834109f63ce44e18a151eaa287405a8770845727b444288ff00d624ec72a898f042a0d0413b8825017e08aa12bc01b0902006c106824f803628847478985065e1abc79c8a0f13da281428582a91411090e17384f6845b3cbc00d41c78c2a158c1ef86930bf2084426b831b1fe620a427481c683e33dd41ab82271f7a09fc86c81f0841f0d2c73f8f9484130eac2b1869308aa0f7c408858d1fe61e8416785b4840307942c58e99224907ce080906e83db0c9c4ca400f98ae2fac7028dff007a003a0eec31704ad076e33484ce83af09d42de405d80ba19f4628400380060e9a0e1c0030b1106ae0018586832f000c7f34015800600520c5c0030b71060e0018e648137000c04d41598006264a0a1c0031cd104e6001848c826f000c7ec404980060122098c003101d04960018e6a821b000c32640eb800641e2071cc4d18820ad4605407980061a5c1cd405f842a083c42e405d80ba30dc0ac8155182501766308d8c80b301dc0c5404d855e050a011c203004500e610183208017187c4a2400380f2017c172807922d20a14071800b00060e1c2b4856f081610dc27280bb0252049c821834d041222ec0ed893500720e5a007c3fb010e422c3d4844a801701e40018387009a002c1e7840a8017002c1e7804c8017038c00780590412002a02cc56f0ada01e4071800f00b2139405b801d017645a42cc813300ba0d342b7856903b601e42e686b103a60fb483440599e5e15a42b583ac801f038c0268079000615bc2b6810d08da13941428b17001e02dc05d801d007603ac55383ff00b21bc43c2800307160dec1e28b9e81d715bc2b6801d00f21734099805d0d6203ac5c0410d81c601341e9810d079e2e82086cf2f00060fe40d540eb869a074a071c28500f22ea479781f2809b01e4797856b0c8207b42b483ad050a190403c81ed000600942b485cd0ad62ea458b8ba5001e11c40758a0d109645a4504841d142a10dc02685111fba) (ReplayFast.packedGroup 6 0x41fc0228144819f15942b08475071d016e02f8687007305ac06782af0ace158c01c8b3303d61cd4015805b16222b2c0108033079e2dcc04586d4819f0abc2b3856300722ccc0f5873b0f2e1594074849f0976033c25e8b7d16e20ecc20b842100ef01dc55740e9855e159c2b18039166607ac39b802b00b62b2c010856520fe2bfc04986cf007601047eb8aae8073016c56582af16a626540748b1102b60f2c83f8aff00722c7c0db83d31f5d056e16184b715060432074c2c516ce016c565802101d2059c0ad802d03170f145b84167828e05344808afe82b700dc019891c81d3016c5658021006612ec06784bd16fa2dc40ad802d123a020c03e8a9720722aba04dc5650ac20e3a02dc2af1506159c2b285630ac205ac0748b1102562dec02d8e7d0136049c236849316662a5c5b681eb07fe1cdc3c1839080b705ac5a982af00662a0c2b385650ac615841498167166607ac39b87350f061d8416d867500b611b42498175871e2db202dc05b019e13820b3c98b02d603a458884f116fa02640958b7b1506044c57f82c5036e2d9c0cb90d702ce02ec09384b708d62a5c1d4838306fe2abc5b884b916d905ae5a9820b07a62dfa074c2af1506159c2b285630ac203a473e846d09262db404d8b3303d61cdc3c1838e81370b0c04d40e996a60abc0198a83052602ec16c805b0eca051c39381a5006f022c09f403380662c440748b52806700dc01980ed15ce036c0898aca81db05d472b4033806e00cc2b28aff16a603b407280df16ee2b2c57384f1037e17d45be814702f6127c25e8aaf16e20076210801c806f00dc5bb80ed16a500de01b8ae701be2d4a0b0c127152d050e0898afe806f00dc0bd8aaf02fe2df40a38b5301ca2b2c095812716f62a5c0e6813f879e2dca01bc03701322b2c0728b52806f0abc01b8a830ace15942b180d31faa127c25b8b71032e0ec43ca873903d62ccc1618b5301360394565412584f604940b281611815049660f816b19a50446636829518d1041e1a083df0a6e03c43ea86390c5a18cc31d8612820b14cc5ef4103947614e405340ff869e427c18b827106dd03e62b181c9100503de0d880a68193146c2a781f2817308540f840af81e2115413c833d02221a8406440ab9ab234540ae8c4c814f01e403fc32f00d101e605381ec80d33a740f64061846607e202dd0d9037e39f425b8196803b1bfc221400f87fa112438280ae801b0c7c030801d04420034292835300ce0952006c01d0026087418f8fd301fe040c30380f7024a050c1109005001a003c2ae8291097e01e2007c01d0026087418f8fd301fe040c30380f7024a01848028143020a0884753800d06d2051420384050a520f5c79887e9036e06cc02d86bd04963a9c1b480610c5e0c7c0a285290a1602fc19c80ff01de0fdc2a0800301f2114c390800f13fa27fc36389f8801f01a4035891709e61b6c420821d063e089416f85350c32396c319800f036a25ea007c453001e1a940f082190dd21ca43bc86f5035e0c34055807e801f1b1c007405b9d4e0da4030862f063e03fc0a1900507ee08940ff805b0d7a150202dc57f1afa322c5e680e51059003618f801d01ee004c10e8fd301fe040c3038125020a08847538061001a101402d400d863e007408282211d4e0184006805b86d20512006c05b063e00747e980ff1e6208743f481b7001a401407b8143020a088403083f7044a046431780b906a615742a08bcd0afe20b202dc31f200a007407b8143002608747e980ff0206181c0928105034601840a28f31080a08841fb822500b60d4c2ae405b834618bc35e81a3017215040d787251db61c0c02d807f178a2f8c2808bea820b040c05e40f78bb20c7c00e822100c203dc20884150a4a0f341e5868b00bd03de1a98eb907a20f3c11e401d863e0184081821d200e041407b813f020e00741cc8607081e0f442be413f9d4e040c030831f1c9a0da405e813a82070a3c0818f2881ef087418f80610332401a032c51b1e8d017617180f680b3185c0f29102802b016400a83591e5e0e7202cc05d002a01641b28359067201944b580a79e560dca032cf2f1e92006c447886510be0804446405d80ba00541b2835900ca029a08ec3c70b2d029e7958559103a0dca032c01506b23c3c032405d86b2005402e83651d3a0dca032d0ad06e5017677686870002223a00acf2f014e019419c801500b2017408e891504ca3bb451f821504f229dc3b987491e8627f208ec05d00ca029c51f80a700ca005402c8339145603c413c8673018e14cc22a885b0eb21edc15f849b00361154299867708d22452053d0ad00bd01760328059002a0d9402e852d0a8e152c13c805f103a24544fe8a2b042a1874035812107c605cc0ef8a5900c703bc259908280bb0d64053835700ca0d941b4801b00ba018c290851b03cd029e1ac915500ed0196124806506ca0d641ab8369014e018c1b4835706b20d9400a805900ca0474053818b0672142c05f82790a360c9436b875903b604fa0c5c30700c6146c09fc37d0035018e0df916500c5029e032836506b20da409f80a701e6017a053c077031e1a9c0c580a6827f04740328059002a0d941ac835706d2099419c854b00ee26c41c0853b126e292c46e411d86b20da4032915500ee0d5c34b813f0d76006c0ac805d98a2017433d83d30239)))) (q (q (ReplayFast.packedGroup 6 0x2dea007c08708e6003a013c0211596007c013905116f5009e00e8ae7005200cc2b3856516a60b5c3df80530095008600f8033004e1efc16b8b52803f008400f8161159500b608a8a96805700b4015402580462db400e802515cd00ae5b9808b0056000c106801b099a008c1298b6c8057008c5b6801d15ce11b42a4802589520502011c5650ac2008c01b8b77019e0e345658039006e2ddc2b0856500460e3c2388b7b019e2b2c00e8ae70ac6047c57f809702562c44012803f20761c54015403f87862dc201bc037027d009600e802515cd00de01b8acb004615942b0838f071a11e41fd8b7b152e2d4c0978b11007e0074573814902462bfa01fc08b0aca1584011838d07f62a5c1c7847916f60074573812315fe423482982d1045d00de2b2856100460e3401b813e80732dcc01bc3fb07f22a5c09a8b7a804b05240a8815515fe2abc0c68b7c8047008c588802516ee00dc0118b11005a1e0c392801d05d22b9a016c01d15ce05240a8815315fe2abc82e8b66804b008c588877d0e16007457380251596024423a90be805712a40d04025804a1e040118b1100562bfc0118b110f061c94019811b152e020c0d7402b8e1a007457380290ace1594065809701ba12a40258b7d16e200ec0208aaf086a01d2011c781004a00ac0118b7708ea009c5654023879e2dcc3c0878d004a007457385650ac60f145b89073075e2df420b841b004601da015c77d0e160074573802b1f6a2b2a015c781004a009e00e8ae70052159c2b2812702262a5c57f803f012e012a011c01d15ce00a42b3856502f2060457f8aaf012e011200ec0330aca1584011802b16da009c56580990bea127c00e8b71201a2ddc01687c5071d00b60138acb0132008c00e8b71201a2ddc01c802b16da11c40958b7a803b00e40118027159606fc0bd8aaf0bea127c0a3804f16fa03b457f8565003a01ec0b04027804600e40768aff00562db401285670aca024c016814702f62abc013804100961b3c3c086f9019e2ddc1e783c516e6418c5b8402d804600e40768aff012600ac5b680330ac6035c24f802d0f1e06845b884bd16ee11d47e080ce805b008c01c80ed15fe024c0158b6d004a159c2b28783019e2ddc25e809b16e211e40168b7b0d9e014e01f812f152d013e01c802b16da008c2b1817f066a06fc06b83a116e22b2c24f8b770342416c06740398046013c57f8053159617d401c849f00b62dc2029c053009e2bfc0c48b7d030a2abc0158b6d00fa2ddc5888033019e1e0c392819a809f00ac5b6807d16ee2c440278acb08ea033c7df8fb0809f00ac5b6807d16ee008c01985630bea127c04e8039962200e404583c316e500e601185f50982127c03e8b7700a6051c58880331506159c2b080390526070c58f8b530406013c0d6409d81522dc43df878d034101f60298b1100562db40128023006602741888aff01aa2df40c98aaf004e01f4020810c81ab2c440298147031600cc2b28563079e2dcc2018419207e1c8a04ec053028e2c440158b6d0ac6127c25d84bd16fa2dc40d0877f0df61f6402d8aff013a2abc0c88b6701aa1adc2a140d596e2106409f409d80fa0d8202dc02b16da158c0d0877f00a62c440198185030e2abc8578b6680a72c44011805316ee395c1d08aff16fa053c0534053804606fc565802b16da00cc23a80cf0f061df43e0870b09a23ec424f845d15fd0116020804a80570f240154043806602a2015cb53008a0f2c015849f16222dcc0458b77162200cc05487c301e900ae0228b1116e6022c01180330ace15942fa8acb004200ac55780270086023c04e8aff0082052c075404380562abc01380230bea2b2c010804516222dcc1e58b7701162d4c01980d9028e3b7485e805a8057014c54b80230bea2b2c0228b1116e6022c5a9804309562d9c06a80210046005c04e81ef15fe2ccc0a6802b03fa0e12029c0230bea01145b9805302122abc09c845d027504e62fa83da82132c4401185f5159604e406c81470212106c0a0c3c116e104e60298fb6821b159c2b280d501ae023c0a380eb80960eea022c04501d30f2c5bb404596a62dcc01185650ac60f341e08b7f16e203a43fa878d0762424c24f83dd16f900e60a38e7d08da1522011c023166600e45bb82af0ace158c5a981fd03d61cdc3c18045159603ac0678b6c81d72d4c0118b3303fa0abc2b3856303d600e45bb873b0fb603a402dc3cd16fd011601c8b7716a60abc2b3856300462ccc0fe81eb0e761f6c0748b7f008a0f345b64045855e159c2b18023166607ac39b87830e6a00ac01c8b77006615942b080250daa0e3c2388b7b025604d45888083152d008e01c8b77150615942b1856105862d4c02d846d004604e45b6838f0f121e043c187fb0f1a1c940748b7f021a116407583c7028e2dc41d884a316fa13bc0c98b11155e01f40d3402380b62d4c161803916ee0abc5658995008a1d8c3fb802316da03a45bf857b02822c7a074c5630ac219fc10585a4804700e4161805b132a01143c78acb004211b45a98b771506159c2b285630ac20e1c1c787890f021df4399870b00462c7c0db8205021a350c22d83ef078e00ec5b8802d07620ebc02584a3082e024c5be8aff03121562022cacb08da2d4c54185650ac21c0c397878300462c7c0db810d07de05d422c8acb16ee12245bd826115fe) (q (ReplayFast.packedGroup 6 0xf0424e402184f20cf422a85c3020a11541df401f80fe078a00bc0510035004e76883d11d55004613c82150c2e079478588fb0ebe1fcc0ae899880171a4c151400986de0dc4003c009000e0dac1b481a304ca002c7658f2f002243341138f770026172c311817f0d5a0dcc015836d22ae005c124801993fa28fc09e89a4802f005c16689f9128e28ec18382ee802f291c4da813d1405004e1b4836b000e002c79782c9002301a41d2400b9e5e002a007c0e712ed002e1b5806903c50026003836b001625dc79780090851002e00583691cdd002e1b58fe103620da406880d3132a262c7de8571036e0ca479a81e2801315c400440078016001c1b4812b0226003c22f810e801f06c4053836b00d20da40d88007055e06fc095836b001e007c2828010801f06c41b48007055e06fc1b5800f051a00a4353826503c60bc453389a5122a297c180866d042a189c107805903720b8452c400f801e001c008c2af03ea07bc00b80bd09d6078a007c00701763cbc058400b800e002c05d81ec80170da4003812b055e06c40df800b003e0dac35783691d96029c1578007037e0dac14686a7122a29644a5874d05aa08b2005c3691d960abc0fa40078362001a004ce5d06660baa003c36b06d2002c11082af03de002c1b58369001200941898f2f0022001c17e82af001e088400980190042076472e816f00560dcc0f180e30e9a01ac76586bf0c4627da00cc36906d60abc007828d0026345404880db05be0464056801f0e121a9c3bd830e8027006c33d867d005a0ad469583d31a61001e157800f0d36174c2ed82f70376012435686bf210a02ac003801a80233cbc1b4836b055e002c00782210626009400482fb05f2227c08a81bb03aa0a3400d800717b634546ca80611b55001e146867b005a0ad40038d30801f03b4011400b805e006401282af06d2002c0878ecb03ea36ac0f283691d96296452a8f2f0491002e00c802500120abc1b5836904ca002c013801304f225c43b987710e9200c400781df216e3a5c010861b1299003e157828d1b6603b406b80d1056e357424f8011011e01c4629800f1bea12ec6fc8165014d003e5b4800f0cfa134c23b846e80632dac1578ecb03ea05641464013855e004c76581f51ece267a009c2af125e008485b828d1b66035c0f281e3133e13742d7868a801700640128009055e0dac1b4800b002614142ce8f2f006633dc0f2899f1d96078a009c297125d002e00c803704f2002414b80e5004a0abc1b48013017e034400b808f03de02b438487690062006c0f1867b0ebe002c35f403181ca19d416e815703fa082c6c98dbd0b620762009c025055e00c485b81ef03ea004c03883691d960dac13881e30b5e1a2c26e83c505c216442af80a705a604540924031803200dc004829701ca00941b4826500720ad401685010e0e1c24379876905ba055c6c9803d1d2e1d1471d876f04e20894120803117a100f6304861b0c221afc4ae403984f21a4c14b80e515d233dc0fe82b7000e34c433d82dd0ec61c0c24b80ad0166332466980951d8e046431f847b1a59001e0fe829701ca0f4c695867d05ba1d8c381872f092e334c0bb8c0b000e33bc11881151785001e138822504822f0c03d8006806f009400482af06d60da4282859d1e5e00cc2138d3107a605b46954033852e039404882b5005a00cc6de820b05ba1d8c381903c80670f4c0b68db8805b19ec33e8dbd07a636e200cc02d004a0dac1b48e5d1e5e00dc013832d215a00640108032806f0094004836b06d20cb472e8f2f215a006415685790067006c13688da805f0dac0344025804a029c1a5834700de00b6797802b80ae2442014c2af009a0c62013c36b055e0da42ce802905190096012833d014d00964758347014d00260168369055e0024076836b0362034404f82fb0022009c01281c5056232141718071005623aa016c369055e0024076836b0362034404f82fb0142009c01281c519020b8c47583470692060c43d402b8562096c5fc402780120abc0d88369159e0562012c2af001206c4068801703dd00261578369004a00ac1b58027216e00bc01e8675001203146574009879e0f4c1e583c5005a00242868627006631a40888c7318ea15cc1bd85a90fee1cbc3c181cb071a08cc1fc8bb3025e31ea019c627056600cc6478ca9195615cc01c85a919621fd401b86f70e2e32140b1805d17f200ec1f9403d805e00f46368c7900360f4c33d8c7e807b0abc1b48025005600cc07b40398d6e41cc20c84ad0efe1eaa01bc179014d00be26682af06d2009401581b1014e00cc0178c6c80670acc0af8169190a05dc5fc402d995a0acc63b402b86d60da46538c7101be42dc0108c91040600ac16e801b0ece1dac3d687c9005a32fc34580e1078e32ea016c3cf07a60f2c65e8cc104d2189c2d4402b8cf619f466083d3197d00a61b58504804f329465a82b318dd009615d802519360ad4638402585660ac4635401f814a007a011c2fb051e0342010c3510445007e6dd80a51a5a0ad46f3401d8bfe0e8c768852507a23ad2007c02316da0f240118b6d01d20074573802b1622003c048809702862b2a007c02b1622007c00e8ae70052159c2b28025004e2bfc0078aaf00861efc025803d0059003e5b9802b162200940138aff00422b2c01981151e822a5c20b800f0232) (ReplayFast.packedGroup 6 0xd0410a861d143a1dcc16087ef03ba000c01c8563102e10ec2cc90291da2274a019c1dd000d00c6193851b01762132013c977004e00c400d402786aa07740138001000d00c601c91530bad005600a837680430d5c000401f86b2000200ec31700610026193800880273b4400983a30a4a0f4c24e4013803a004c71f8ed1003e075417f851700360e8c01c83d10b5a1494206811b02663f4c01980211341004e05b8e3f039e004a019c23f060e0c24455401f8a4a0de2009c3e5002500567978015003d00c67a3810b01820fa2017c30b119d00a60148008802714940094001805e0024328868700020dd2017c687033e0022008c3170011003e35a800f01fe0042014c65106e9008e0e88910804329544fc8039119e28ec4a386650c9e09dc0e34017934e004614e80368003004408b8001001100460ca800103620162000c6590001001e02a8a1e8003007c00b81b1000e008c27083cf07a6000400d805f06720d5c79f8977014e00cc33d802b0022295200bc017003e0d5c79f81f48003000402d851b00c1005e1e983cf09c206c40038035002e000431a851b00b5005e01a800707a607ec1e283cb0362138402f801b00ce04bc241851b003e029c019835701ae011c4bb80391e7e17cc3278975002e403c01040178362001c1b3801f06ae035c02f8033014e0f2c02283f1078a0f4c270803d005209e40248fe11c5e0bac14183eb044a0a6c01d80171a3e371c5f28031196500a60d8805f0066029c1e9801f06ae00f4015802907960d9c003804d01020934017404d809a2d5a033cdaf1be637bc2ca9040806b138423683cb03620f4c1e7802306ce0114003850b019a018401a806901ad00d60fd82cb007a00d46838d13194a378404681a8806b00d468c8d1707f201d201ac0a70d4e00d2030c0010476016a011c367036201140038115023241fc030865909c20f3c1e5806708da033471782cb00de01c401189c700da01d4039803c80eb346428a8d0480e7031c002887e80e300f400d82d506ba00044a3406fa0fe0464022865909c20f2c066806105960d9c71783d3078a16540d8805f003e0004015803d014e00cc1c9802880db36bc5f08dc504b241746274035818e00d2030c3d30d0a06c402f83d300c201a61ab801e80c30d8c1e2914103e9017e1a9805d9e5e007a02dc55b0a0e028a02ccce70d7e1764841403181b600c2029c0a7149a24444fc8a3b00a6268202bc51b0475014e2f8810680a3144447a8983020e2702013c101004d013e081804f1dda2982027c0a7147614dc4fc404d8606173c2f08251005d0116094800902520112025ca3b0532289a022c3cb000e06c4093812b022601147148f8f0a0e156c0254045836201141ab804d000225dc00080a7134200e451d8025144d00ce1668032809b01141ab80010362455432c84e11e7e02ec4bb8f21014e01264fc8a5512220f8c51340458362044c0958127000e012402285070796012e1e783d300ce01b405189d2809302240ca40459182065201fc03f13f1010e2a78254805701fc015400f80fe003a020c07f048d00fe03f81b8807b01fc1d2403980fe297a01bc07f134900d603f8a34806701fc4da4031810a3bd2017c07f03a500b62e3824280533e4413c8341042a3b0c10987710eb628c2013c51b02620a2c14480348043232443088b7118a1a44010402380e636146f64005800a006a00cc34501e2030a002c07f033a0014365807f12960974014801905aa00241ab8428803300b431482650d9601fc01788d30052015c4a58027134a09dc00c825d00120ddc19c835708523e2c52c85ad004500b6365807f005e234c0148057004e269410a8611129609dc12e802d00120ce435d8357002a10a41bb866907c2437452c81df023a008a017c02900fe015c3658027134a252c12e830504ce002400a8dbe805301fc02b86110d96252c01389a504ee0974181832b11a6099c0178a590c3e3b2c113833906b200541b38429101a08e433482d50ee600a46b88749057e054412f402f80fe015c365832b11a6099c2f7825d07120c0c01389a5042a252c13b80190caa2bc4214822706ae172c017867d04e20dd46e5834101ed00be3aa81c121c500b6365807f004e26944a5825d1eee3d242148a5905aa0f82013c07f062e009a00cc6cb00fe252c5288019005601fc36585a1004e0c0c18a823511a5009e12e83530011006603f86cb14a217a44a5865504ba2694349827700323ddc11383570a5a1764311861f13fa16cc52c8665004e3bac4c28a3f14560f7c22a80f8804f1b2c03f89fd00ae16842f4819d0472041c1508a3f1e32420a00cc07f004e0c0c3658a511296269413b825d085219a416a80570676115c52c8f491d960d6400a823900520afc0638a2b1dda151c1bb81a3003100a67a4852d0c3e08543ae87591e8a38ec4fe8a7722aa28fa013c07f0d9629444d28027085200ac4a582d50cd209dc34985a10caa08344b9833b0ee21d4c77487e301f60a7c15f8681012a128410f402780fe1b2c52880271296269413b85a10caa09747bb822706ae14b430486230c3e015c4fe85b314b20cac6fd834100f23bac4c28a3f017228aa013c6cb00fe252c2d081d311a608d401540258a6619cc34680af0d3e0082011c32d04ba43ec30f91410656089c00390b7078a0934093812f00be))) (q (q (ReplayFast.packedGroup 4 0xf7c01c86570ac211540ee8003004e1a3400f835900363b2c3338a550c2a3dbc3f587cd1c6e00b4408400b83ba000c0098a4d144e06c405a89a1001625dc1aa80288017298433580170a6200e432b856108aa002c41e84ed1221005e00b8031003a28ec0f68037004203cc0538a27134227e4011827912220124035861d042a04840b981df00c5005e00b803a806300c40f6401d947607b400b801b007203247c04017947600f400e8016807b029c05a80168063019451d4017934200c400b8a3b22aa077400180371476008413c82af026201240de861f04dd00c601880a6802f005c5308033006200dc51380a70a7e008433682791476015c0778245122100c60ee801f000e00f40188a3a807b28ec00f803d0066391400b8a61006e008419f8a27008200fc10b88ce807b007c51d81dd0656001c080851b1182137c0214037947600dc0ee8007007a136c341851b079a16aa01ec037007704b401c403783da146c8b24021804228ec0f689770a3600dc01ac035007100de1ab8e0c806b3c3c0964021804228ea013c0390be209cc0098a4c804714f44fc4021804e25dc34c81dd0072289c00180a708b6065c4a3917913420c1c0108a610a7e19ac01140218d32289c0ee800308b6065c4a391791342029c1ab802101e6006c4fc89110072) (ReplayFast.packedGroup 3 0x3c3c0078a270032251a004c0090d6a00ca004c0090d6a00d2004c003028e25dc004801709c61ad42ad85390072289c063817d13421a6c18b8849026e251c006802f1a49002600180170a7200e451389d308aa05f475189a11092251c32d81d68007000c05381dd007226140968f0f000d000e05380390006274c513800b14c206c400d865b00820c9c00a8008803700e400b851108aa14c474d86db108219ac07e830309ce25dc00d8f890d71006e1a48910801700e400b800313a614445138e8f13f2007c1ac801b1d960aa452a4003802e289c0ee800309c6004c526800b1d1e012c00e82871341007600b8e8f13f2)) (q (ReplayFast.packedGroup 2 0x26513800183da00e400480011e1e0b32000c03900021a940038eed0006005c4fc8107122100260f680071dda000c0a3801709c600e435180510026014a000c003028e005c2718007009e00e4004869506720004015400981e21db417685bb02e1001e53086b503ba001c01c8f8d00120abc00180171d2a) (ReplayFast.packedGroup 1 0x5d0002000c79a8004800700141048001800e00041a98010800300240018147002e138c00380011d6225dc01c80251341))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25050 : (runProg 6 (evenMask 217) (s25050,get4 s25050 0) p25050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h100 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25050 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z5745,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,Z6902,Z1945,Z1945⟩,⟨(R u117 Z2786 117),Z7746,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z5000,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5869 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2161,Z7055,Z2161,Z2161⟩,Z3076⟩,⟨⟨(R u78 Z629 78),(R (R Z5273 u87 87) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1499,Z6258,Z1499,Z1499⟩,⟨Z2342,Z7223,Z2342,Z2342⟩,Z3412⟩,⟨⟨Z740,Z5507,Z740,Z740⟩,⟨(R u65 Z1698 65),Z6562,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),Z7444,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5789 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1995,Z6924,Z1995,Z1995⟩,⟨(R u117 Z2844 117),Z7840,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5072 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z6006,Z1313,Z1313⟩,⟨Z2193,Z7112,Z2193,Z2193⟩,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z686 78),(R Z5306 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,Z6362,Z1535,Z1535⟩,⟨(R u78 Z2384 78),Z7248,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3467⟩,⟨⟨Z756,(R (R (R Z5568 u48 48) u112 112) u120 120),Z756,Z756⟩,⟨(R u100 Z1752 100),Z6666,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2677,(R Z7567 u92 92),Z2677,Z2677⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R (R Z5822 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2033,Z6962,Z2033,Z2033⟩,(R u121 Z2939 121)⟩,⟨⟨Z499,(R Z5153 u120 120),Z499,Z499⟩,⟨Z1367,Z6102,Z1367,Z1367⟩,⟨Z2230,Z7143,Z2230,Z2230⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u78 Z702 78),(R Z5386 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1567,Z6442,Z1567,Z1567⟩,⟨Z2421,(R Z7296 u92 92),Z2421,Z2421⟩,Z3530⟩,⟨⟨Z864,(R Z5659 u120 120),Z864,Z864⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6752,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u53 Z2729 53),(R Z7637 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z4917 u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1154,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1154,Z1154⟩,⟨(R u121 Z2121 121),Z7028,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z5204 u87 87) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1448,Z6182,Z1448,Z1448⟩,⟨(R (R Z2291 u76 76) u112 112),Z7192,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3351⟩,⟨⟨Z718,(R (R Z5424 u48 48) u112 112),Z718,Z718⟩,⟨Z1598,(R Z6514 u92 92),Z1598,Z1598⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7368,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩,⟨⟨Z922,Z5696,Z922,Z922⟩,⟨(R u53 Z1887 53),(R Z6835 u92 92),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2750 117),(R Z7691 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R Z5761 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,Z6907,Z1965,Z1965⟩,⟨Z2806,Z7763,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5029 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),Z5962,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,Z7076,Z2167,Z2167⟩,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1509,Z6282,Z1509,Z1509⟩,⟨Z2347,Z7229,Z2347,Z2347⟩,Z3418⟩,⟨⟨Z744,(R (R Z5535 u48 48) u112 112),Z744,Z744⟩,⟨Z1729,Z6581,Z1729,Z1729⟩,⟨Z2634,Z7459,Z2634,Z2634⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,(R (R Z5799 u48 48) u112 112),Z1084,Z1084⟩,⟨Z2003,Z6933,Z2003,Z2003⟩,(R u64 Z2877 64)⟩,⟨⟨Z440,(R (R Z5081 u48 48) u112 112),Z440,Z440⟩,⟨(R (R Z1338 u92 92) u122 122),Z6046,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2198,(R Z7120 u92 92),Z2198,Z2198⟩,Z3183⟩,⟨⟨(R u78 Z690 78),(R Z5311 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1539 96),Z6378,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u78 Z2394 78),Z7259,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3472⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5572,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1777,Z6694,Z1777,Z1777⟩,⟨(R Z2692 u36 36),(R Z7578 u92 92),(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4407 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z5837,Z1119,Z1119⟩,⟨(R (R Z2052 u36 36) u48 48),Z6980,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u121 Z2943 121)⟩,⟨⟨Z514,(R Z5168 u120 120),Z514,Z514⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6126 u92 92),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R Z2239 u123 123),Z7160,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u64 Z3269 64)⟩,⟨⟨Z706,(R (R Z5400 u48 48) u112 112),Z706,Z706⟩,⟨Z1571,Z6466,Z1571,Z1571⟩,⟨Z2440,Z7304,Z2440,Z2440⟩,Z3540⟩,⟨⟨Z888,(R Z5676 u120 120),Z888,Z888⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6781,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u53 Z2736 53),Z7646,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3732⟩⟩,⟨⟨⟨Z296,Z4938,Z296,Z296⟩,⟨Z1198,Z5854,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z7039,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z563 4),(R Z5217 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z6197,Z1469,Z1469⟩,⟨Z2302,Z7198,Z2302,Z2302⟩,Z3357⟩,⟨⟨Z722,Z5472,Z722,Z722⟩,⟨(R u96 Z1640 96),Z6535,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7414,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩,⟨⟨Z940,(R Z5704 u120 120),Z940,Z940⟩,⟨(R u117 Z1907 117),Z6842,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z7703 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z6911,Z1974,Z1974⟩,⟨(R u53 Z2810 53),Z7787,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5039 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,Z5978,Z1282,Z1282⟩,⟨Z2175,Z7086,Z2175,Z2175⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z651,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z651,Z651⟩,⟨(R (R Z1526 u14 14) u32 32),Z6309,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2356,Z7236,Z2356,Z2356⟩,Z3425⟩,⟨⟨Z748,(R Z5547 u120 120),Z748,Z748⟩,⟨Z1737,Z6606,Z1737,Z1737⟩,⟨(R Z2660 u123 123),Z7486,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1091,(R Z5807 u120 120),Z1091,Z1091⟩,⟨Z2016,Z6938,Z2016,Z2016⟩,(R u57 Z2918 57)⟩,⟨⟨Z464,Z5087,Z464,Z464⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨Z2212,(R Z7125 u92 92),Z2212,Z2212⟩,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z694 78),(R Z5336 u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1543 78),(R Z6406 u92 92),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2413,Z7263,Z2413,Z2413⟩,Z3493⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5577 u120 120),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1789 u36 36),Z6725,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2706 100),(R Z7586 u92 92),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3710⟩⟩,⟨⟨⟨Z225,(R (R Z4661 u48 48) u112 112),Z225,Z225⟩,⟨Z1126,(R (R Z5841 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z6989 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5175 u48 48) u112 112),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1396,Z6138,Z1396,Z1396⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z7177 u92 92),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,Z3323⟩,⟨⟨Z710,(R Z5404 u120 120),Z710,Z710⟩,⟨(R u96 Z1582 96),Z6486,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2444,Z7334,Z2444,Z2444⟩,Z3550⟩,⟨⟨Z899,(R (R Z5688 u48 48) u112 112),Z899,Z899⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6809,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u117 Z2740 117),Z7667,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3738⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),(R (R Z4972 u48 48) u112 112),(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5860,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2147,Z7044,Z2147,Z2147⟩,(R u57 Z3014 57)⟩,⟨⟨Z615,(R Z5234 u87 87),Z615,Z615⟩,⟨Z1473,Z6213,Z1473,Z1473⟩,⟨Z2318,Z7215,Z2318,Z2318⟩,Z3375⟩,⟨⟨Z730,(R (R Z5481 u48 48) u112 112),Z730,Z730⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z6541,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2560,(R Z7423 u92 92),Z2560,Z2560⟩,Z3593⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5718 u48 48) u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1914 117),Z6860,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z7719 u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5777,Z1044,Z1044⟩,⟨Z1982,Z6917,Z1982,Z1982⟩,⟨(R u53 Z2820 53),Z7805,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z5044,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5990,Z1302,Z1302⟩,⟨(R Z2186 u122 122),Z7097,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z682 78),(R Z5298 u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1530 96),Z6350,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2380,(R Z7242 u92 92),Z2380,Z2380⟩,Z3446⟩,⟨⟨Z752,(R (R Z5559 u48 48) u112 112),Z752,Z752⟩,⟨Z1744,Z6622,Z1744,Z1744⟩,⟨Z2666,Z7522,Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3881,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1103,(R (R Z5818 u48 48) u112 112),Z1103,Z1103⟩,⟨Z2023,Z6942,Z2023,Z2023⟩,(R u57 Z2926 57)⟩,⟨⟨Z476,Z5114,Z476,Z476⟩,⟨Z1352,Z6082,Z1352,Z1352⟩,⟨Z2220,Z7137,Z2220,Z2220⟩,Z3237⟩,⟨⟨(R u78 Z698 78),(R Z5369 u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,⟨Z2417,Z7284,Z2417,Z2417⟩,Z3505⟩,⟨⟨(R u65 Z845 65),Z5584,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z6740,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z7600,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4713 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1135,(R (R Z5845 u48 48) u112 112),Z1135,Z1135⟩,⟨(R u121 Z2112 121),Z7004,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z545 u67 67),Z5192,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1415 u32 32),Z6162,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u100 Z2270 100),Z7184,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3335⟩,⟨⟨Z714,Z5411,Z714,Z714⟩,⟨(R u96 Z1589 96),(R Z6498 u92 92),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2449 u112 112),(R Z7344 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3574⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5692 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u53 Z1874 53),Z6827,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z7680,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u87 87),Z4977,(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨(R u57 Z1248 57),(R Z5864 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z7048,Z2154,Z2154⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z621 u14 14),(R Z5263 u87 87),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1495,Z6238,Z1495,Z1495⟩,⟨Z2325,Z7219,Z2325,Z2325⟩,Z3384⟩,⟨⟨Z735,(R (R Z5491 u48 48) u112 112),Z735,Z735⟩,⟨Z1659,Z6550,Z1659,Z1659⟩,⟨Z2585,(R Z7434 u92 92),Z2585,Z2585⟩,Z3602⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z6890 u92 92),Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z7738,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z5748 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,Z6904,Z1949,Z1949⟩,⟨(R u117 Z2787 117),Z7750,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5005 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),Z5914,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,Z7056,Z2163,Z2163⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,Z6262,Z1500,Z1500⟩,⟨Z2344,Z7225,Z2344,Z2344⟩,Z3413⟩,⟨⟨Z741,(R (R Z5525 u48 48) u112 112),Z741,Z741⟩,⟨(R u65 Z1700 65),Z6570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z7449,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5796 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1998,Z6925,Z1998,Z1998⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z430 65),Z5076,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6010,Z1322,Z1322⟩,⟨Z2194,Z7116,Z2194,Z2194⟩,(R u64 Z3172 64)⟩,⟨⟨(R u78 Z687 78),(R (R Z5307 u87 87) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),Z6366,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2391,Z7253,Z2391,Z2391⟩,Z3469⟩,⟨⟨Z758,(R (R Z5569 u48 48) u112 112),Z758,Z758⟩,⟨Z1755,Z6677,Z1755,Z1755⟩,⟨Z2681,Z7568,Z2681,Z2681⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,Z5823,Z1115,Z1115⟩,⟨Z2034,Z6976,Z2034,Z2034⟩,(R u121 Z2940 121)⟩,⟨⟨Z500,(R (R Z5158 u48 48) u112 112),Z500,Z500⟩,⟨Z1381,Z6114,Z1381,Z1381⟩,⟨Z2233,Z7150,Z2233,Z2233⟩,(R Z3263 u123 123)⟩,⟨⟨(R u78 Z703 78),(R (R Z5390 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1568,(R Z6450 u92 92),Z1568,Z1568⟩,⟨(R Z2426 u48 48),Z7299,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3531⟩,⟨⟨Z877,(R (R Z5665 u48 48) u112 112),Z877,Z877⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6755,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u53 Z2731 53),(R Z7638 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R Z4923 u87 87),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1155,(R (R Z5850 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u121 Z2123 121),Z7031,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z557 4),(R Z5207 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z6185,Z1450,Z1450⟩,⟨Z2295,Z7194,Z2295,Z2295⟩,Z3352⟩,⟨⟨Z719,Z5429,Z719,Z719⟩,⟨(R Z1605 u87 87),(R Z6522 u92 92),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7386,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩,⟨⟨Z930,(R Z5698 u120 120),Z930,Z930⟩,⟨(R u117 Z1900 117),(R Z6836 u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z7695 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z5762,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,Z6908,Z1971,Z1971⟩,⟨(R u53 Z2807 53),Z7764,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5036 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),Z5966,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2169,Z7079,Z2169,Z2169⟩,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u78 Z635 78),(R Z5290 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1518,Z6286,Z1518,Z1518⟩,⟨Z2348,Z7232,Z2348,Z2348⟩,Z3420⟩,⟨⟨Z745,(R Z5538 u120 120),Z745,Z745⟩,⟨(R Z1734 u36 36),Z6582,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,Z7477,Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R (R Z5800 u48 48) u112 112),Z1087,Z1087⟩,⟨Z2010,Z6934,Z2010,Z2010⟩,(R u64 Z2879 64)⟩,⟨⟨Z456,(R Z5084 u120 120),Z456,Z456⟩,⟨(R Z1339 u122 122),Z6050,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2204,(R Z7121 u92 92),Z2204,Z2204⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u78 Z691 78),(R Z5312 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6390,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2395 u112 112),Z7260,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3473⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z5573 u120 120),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1782,Z6702,Z1782,Z1782⟩,⟨Z2694,(R Z7579 u92 92),Z2694,Z2694⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4563 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R (R Z5838 u48 48) u112 112),Z1121,Z1121⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6982 u92 92),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨Z515,(R (R Z5172 u48 48) u112 112),Z515,Z515⟩,⟨(R (R Z1391 u92 92) u123 123),Z6129,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2241 u123 123),Z7161,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u64 Z3275 64)⟩,⟨⟨Z707,(R (R Z5401 u48 48) u112 112),Z707,Z707⟩,⟨Z1572,Z6470,Z1572,Z1572⟩,⟨Z2441,Z7320,Z2441,Z2441⟩,Z3542⟩,⟨⟨Z890,(R (R Z5680 u48 48) u112 112),Z890,Z890⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6787,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u117 Z2737 117),Z7655,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3733⟩⟩,⟨⟨⟨Z301,(R (R Z4945 u48 48) u112 112),Z301,Z301⟩,⟨(R Z1203 u32 32),Z5855,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2131,Z7040,Z2131,Z2131⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z6202,Z1470,Z1470⟩,⟨Z2304,Z7199,Z2304,Z2304⟩,Z3359⟩,⟨⟨Z723,(R (R Z5474 u48 48) u112 112),Z723,Z723⟩,⟨(R u96 Z1646 96),Z6536,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3587⟩,⟨⟨Z941,Z5705,Z941,Z941⟩,⟨(R u117 Z1909 117),Z6845,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z7706 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R (R Z5771 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1975,Z6912,Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z7788,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5040 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5982,Z1288,Z1288⟩,⟨Z2177,Z7089,Z2177,Z2177⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1527 96),Z6318,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2365,(R Z7238 u92 92),Z2365,Z2365⟩,Z3427⟩,⟨⟨Z749,(R (R Z5552 u48 48) u112 112),Z749,Z749⟩,⟨(R Z1738 u36 36),Z6610,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2661 u123 123),Z7492,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z5809,Z1093,Z1093⟩,⟨Z2018,Z6939,Z2018,Z2018⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z5095 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1347,Z6074,Z1347,Z1347⟩,⟨Z2214,(R Z7126 u92 92),Z2214,Z2214⟩,(R Z3209 u122 122)⟩,⟨⟨(R u78 Z695 78),Z5339,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1544,Z6409,Z1544,Z1544⟩,⟨Z2414,Z7268,Z2414,Z2414⟩,Z3495⟩,⟨⟨Z811,(R Z5581 u120 120),Z811,Z811⟩,⟨Z1791,Z6731,Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),Z7588,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3712⟩⟩,⟨⟨⟨Z228,(R (R Z4663 u48 48) u112 112),Z228,Z228⟩,⟨Z1127,(R (R Z5842 u48 48) u112 112),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6992,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5176 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1397,Z6142,Z1397,Z1397⟩,⟨(R Z2266 u36 36),Z7179,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3325⟩,⟨⟨Z711,Z5405,Z711,Z711⟩,⟨(R u96 Z1583 96),(R Z6493 u92 92),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2446,Z7337,Z2446,Z2446⟩,Z3566⟩,⟨⟨Z908,(R (R (R Z5689 u48 48) u112 112) u120 120),Z908,Z908⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6821,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u117 Z2741 117),Z7674,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z4973,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1235,Z5861,Z1235,Z1235⟩,⟨Z2149,Z7045,Z2149,Z2149⟩,(R u57 Z3015 57)⟩,⟨⟨Z618,(R (R (R Z5251 u48 48) u87 87) u112 112),Z618,Z618⟩,⟨Z1474,Z6218,Z1474,Z1474⟩,⟨Z2319,(R Z7216 u92 92),Z2319,Z2319⟩,Z3376⟩,⟨⟨Z731,(R (R Z5488 u48 48) u112 112),Z731,Z731⟩,⟨(R (R u96 Z1656 96) u128 128),Z6545,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2576,Z7428,Z2576,Z2576⟩,Z3594⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5725 u48 48) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u117 Z1917 117),Z6871,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R Z7728 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5782,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z6920,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7812,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,Z5994,Z1305,Z1305⟩,⟨(R Z2187 u122 122),Z7098,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z683 78),(R Z5302 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1531,Z6354,Z1531,Z1531⟩,⟨(R u78 Z2381 78),(R Z7244 u92 92),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3462⟩,⟨⟨Z753,Z5564,Z753,Z753⟩,⟨Z1746,Z6638,Z1746,Z1746⟩,⟨Z2667,Z7525,Z2667,Z2667⟩,Z3674⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1105,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1105,Z1105⟩,⟨Z2024,Z6943,Z2024,Z2024⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z485 78),(R (R Z5131 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1358,Z6085,Z1358,Z1358⟩,⟨Z2222,Z7138,Z2222,Z2222⟩,Z3257⟩,⟨⟨(R u78 Z699 78),(R (R Z5375 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,Z6422,Z1564,Z1564⟩,⟨Z2418,Z7287,Z2418,Z2418⟩,Z3506⟩,⟨⟨(R u65 Z849 65),Z5585,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6742,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7601,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3721⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4715 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1146,(R (R Z5846 u48 48) u112 112),Z1146,Z1146⟩,⟨(R u121 Z2115 121),Z7006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z548 4),(R Z5198 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1418,Z6170,Z1418,Z1418⟩,⟨Z2271,Z7186,Z2271,Z2271⟩,Z3337⟩,⟨⟨Z715,(R Z5412 u120 120),Z715,Z715⟩,⟨Z1591,(R Z6502 u92 92),Z1591,Z1591⟩,⟨(R Z2450 u112 112),(R Z7351 u92 92),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3575⟩,⟨⟨(R Z915 u66 66),Z5693,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u53 Z1879 53),(R Z6830 u92 92),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z7683,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z335 4),Z4978,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),Z5866,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2155,Z7049,Z2155,Z2155⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z626 78),(R (R Z5264 u87 87) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1496,Z6242,Z1496,Z1496⟩,⟨Z2332,Z7220,Z2332,Z2332⟩,Z3385⟩,⟨⟨Z736,(R (R Z5492 u48 48) u112 112),Z736,Z736⟩,⟨(R u1 Z1663 1),Z6553,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7439 u92 92),Z2602,Z2602⟩,Z3603⟩,⟨⟨(R u4 Z976 4),(R (R Z5735 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z6893,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z7739,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R (R Z5754 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,Z6905,Z1952,Z1952⟩,⟨(R u117 Z2788 117),Z7756,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5014 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5954,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R Z7057 u92 92),Z2164,Z2164⟩,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z632 78),(R (R Z5281 u87 87) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1505,Z6266,Z1505,Z1505⟩,⟨Z2345,(R Z7227 u92 92),Z2345,Z2345⟩,Z3415⟩,⟨⟨Z742,(R Z5528 u120 120),Z742,Z742⟩,⟨Z1706,Z6574,Z1706,Z1706⟩,⟨Z2613,Z7450,Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5797 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2001,Z6926,Z2001,Z2001⟩,Z2865⟩,⟨⟨(R u65 Z431 65),Z5078,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u122 122),Z6018,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2196,(R Z7118 u92 92),Z2196,Z2196⟩,(R u64 Z3173 64)⟩,⟨⟨(R u78 Z688 78),(R (R Z5308 u87 87) u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1537 96),Z6370,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u78 Z2392 78),Z7254,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3470⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5570 u48 48) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1763 u66 66),Z6682,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2690 u36 36),Z7572,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4287 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,Z5830,Z1116,Z1116⟩,⟨Z2040,Z6977,Z2040,Z2040⟩,(R u121 Z2941 121)⟩,⟨⟨Z506,(R Z5161 u120 120),Z506,Z506⟩,⟨Z1384,Z6118,Z1384,Z1384⟩,⟨(R Z2236 u123 123),Z7152,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u78 Z704 78),(R (R Z5398 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1569,Z6454,Z1569,Z1569⟩,⟨Z2438,Z7301,Z2438,Z2438⟩,Z3538⟩,⟨⟨Z882,(R Z5668 u120 120),Z882,Z882⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6761,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2732 53),(R Z7639 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩,⟨⟨⟨Z281,(R (R (R Z4930 u48 48) u87 87) u112 112),Z281,Z281⟩,⟨Z1182,(R (R Z5851 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z7034,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z560 4),(R Z5208 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1453,Z6186,Z1453,Z1453⟩,⟨Z2299,Z7196,Z2299,Z2299⟩,Z3353⟩,⟨⟨Z720,(R (R Z5447 u48 48) u112 112),Z720,Z720⟩,⟨(R u96 Z1634 96),(R Z6526 u92 92),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7395,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3583⟩,⟨⟨Z935,Z5699,Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z6837 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7699 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5768 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,⟨(R u53 Z2808 53),Z7777,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5037 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5970,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z7080,Z2171,Z2171⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z637,(R (R (R Z5292 u48 48) u87 87) u112 112),Z637,Z637⟩,⟨(R (R Z1521 u14 14) u32 32),Z6294,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2353,Z7233,Z2353,Z2353⟩,Z3422⟩,⟨⟨Z746,Z5540,Z746,Z746⟩,⟨(R Z1735 u36 36),Z6594,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2639,Z7480,Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5801 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2012,(R Z6935 u92 92),Z2012,Z2012⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z461 u14 14),Z5085,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1340 u92 92) u122 122),Z6054,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2207,(R Z7122 u92 92),Z2207,Z2207⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u78 Z692 78),(R (R Z5320 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1541 96),Z6394,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,Z7261,Z2401,Z2401⟩,Z3488⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5574,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1787 u36 36),Z6716,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2695 100),(R Z7582 u92 92),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1123,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1123,Z1123⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z6983 u92 92),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z531,(R (R Z5173 u48 48) u112 112),Z531,Z531⟩,⟨(R (R Z1392 u92 92) u123 123),Z6130,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2242,Z7173,Z2242,Z2242⟩,Z3317⟩,⟨⟨Z708,(R (R Z5402 u48 48) u112 112),Z708,Z708⟩,⟨Z1573,Z6478,Z1573,Z1573⟩,⟨Z2442,(R Z7321 u92 92),Z2442,Z2442⟩,Z3543⟩,⟨⟨Z895,Z5685,Z895,Z895⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6790,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u117 Z2738 117),Z7661,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩⟩,⟨⟨⟨Z303,Z4946,Z303,Z303⟩,⟨(R Z1207 u32 32),Z5856,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2136,(R Z7042 u92 92),Z2136,Z2136⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z5231 u87 87) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z6206,Z1471,Z1471⟩,⟨Z2310,Z7200,Z2310,Z2310⟩,Z3372⟩,⟨⟨Z728,Z5476,Z728,Z728⟩,⟨(R u96 (R Z1653 u92 92) 96),Z6537,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7420,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩,⟨⟨Z958,(R (R Z5710 u48 48) u112 112),Z958,Z958⟩,⟨(R u117 Z1911 117),Z6846,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),(R Z7708 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z5772 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,Z6913,Z1976,Z1976⟩,⟨(R u53 Z2818 53),Z7789,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5041 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1299,(R Z5986 u92 92),Z1299,Z1299⟩,⟨(R Z2183 u122 122),Z7093,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1528 96),Z6333,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7239 u92 92),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3430⟩,⟨⟨Z750,(R Z5555 u120 120),Z750,Z750⟩,⟨(R u100 Z1740 100),Z6614,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2663 u123 123),(R Z7513 u92 92),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R Z5812 u120 120),Z1098,Z1098⟩,⟨Z2021,Z6940,Z2021,Z2021⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z5108 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1349,Z6078,Z1349,Z1349⟩,⟨Z2215,Z7128,Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u78 Z696 78),(R (R Z5356 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1545 78),Z6410,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2415,Z7269,Z2415,Z2415⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R Z5582 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1797 100),Z6733,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u53 Z2722 53),Z7595,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3713⟩⟩,⟨⟨⟨Z244,(R (R Z4669 u48 48) u112 112),Z244,Z244⟩,⟨Z1128,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6997,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5177 u48 48) u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1398,Z6146,Z1398,Z1398⟩,⟨(R (R Z2267 u36 36) u48 48),Z7180,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,Z3327⟩,⟨⟨Z712,(R Z5408 u120 120),Z712,Z712⟩,⟨(R u96 Z1585 96),(R Z6494 u92 92),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2447,Z7338,Z2447,Z2447⟩,Z3568⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5690 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 Z1865 100),Z6823,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u117 Z2742 117),Z7675,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),(R Z4975 u120 120),(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨(R u57 Z1239 57),Z5862,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z7046,Z2151,Z2151⟩,Z3052⟩,⟨⟨Z619,(R (R Z5254 u87 87) u120 120),Z619,Z619⟩,⟨Z1485,Z6222,Z1485,Z1485⟩,⟨Z2320,Z7217,Z2320,Z2320⟩,Z3378⟩,⟨⟨Z732,(R (R Z5489 u48 48) u112 112),Z732,Z732⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6546,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2581,Z7431,Z2581,Z2581⟩,Z3595⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5732 u48 48) u112 112),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1919,Z6878,Z1919,Z1919⟩,⟨(R u53 Z2760 53),Z7736,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3859,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 Z1058 117),(R Z5783 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,(R Z6921 u92 92),Z1986,Z1986⟩,⟨(R u53 Z2822 53),Z7837,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,Z5998,Z1310,Z1310⟩,⟨(R Z2188 u122 122),Z7105,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3158⟩,⟨⟨(R u78 Z684 78),(R (R Z5303 u87 87) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R Z6358 u92 92),Z1533,Z1533⟩,⟨Z2382,(R Z7245 u92 92),Z2382,Z2382⟩,Z3464⟩,⟨⟨Z754,(R (R Z5566 u48 48) u112 112),Z754,Z754⟩,⟨(R u100 Z1749 100),Z6642,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,Z7535,Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1108,(R (R Z5820 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2026,Z6944,Z2026,Z2026⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5136,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1363,Z6094,Z1363,Z1363⟩,⟨Z2224,Z7139,Z2224,Z2224⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u78 Z700 78),(R Z5378 u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1565,Z6426,Z1565,Z1565⟩,⟨Z2419,Z7290,Z2419,Z2419⟩,Z3522⟩,⟨⟨(R u65 Z851 65),Z5586,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6745,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z7603,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u78 Z262 78),Z4907,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1151,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1151,Z1151⟩,⟨(R u121 Z2117 121),Z7007,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z6173,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u100 Z2276 100),Z7190,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3339⟩,⟨⟨Z716,(R Z5414 u120 120),Z716,Z716⟩,⟨Z1592,(R Z6506 u92 92),Z1592,Z1592⟩,⟨(R Z2451 u112 112),Z7353,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3577⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R Z5694 u120 120),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u53 Z1883 53),(R Z6831 u92 92),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2747 117),Z7685,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z4995 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1251 57),Z5867,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2157,Z7050,Z2157,Z2157⟩,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z627 78),(R Z5266 u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1497,Z6246,Z1497,Z1497⟩,⟨Z2334,Z7221,Z2334,Z2334⟩,Z3386⟩,⟨⟨Z737,(R (R Z5493 u48 48) u112 112),Z737,Z737⟩,⟨(R u65 Z1689 65),Z6557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),(R Z7441 u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3613⟩,⟨⟨(R u4 Z978 4),(R (R Z5736 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z6895,Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z7744,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z5757 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,(R Z6906 u92 92),Z1955,Z1955⟩,⟨(R u117 Z2789 117),Z7757,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5022 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),Z5958,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R Z7071 u92 92),Z2166,Z2166⟩,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z633 78),(R Z5283 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1507,Z6270,Z1507,Z1507⟩,⟨Z2346,Z7228,Z2346,Z2346⟩,Z3417⟩,⟨⟨Z743,Z5530,Z743,Z743⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨Z2623,Z7455,Z2623,Z2623⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1082,Z1082⟩,⟨Z2002,Z6928,Z2002,Z2002⟩,(R u64 Z2876 64)⟩,⟨⟨Z436,Z5080,Z436,Z436⟩,⟨(R (R Z1337 u92 92) u122 122),Z6022,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2197,(R Z7119 u92 92),Z2197,Z2197⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z689 78),(R (R Z5309 u87 87) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6374,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u78 Z2393 78),Z7255,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3471⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5571 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1765,Z6690,Z1765,Z1765⟩,⟨(R Z2691 u36 36),Z7576,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4405 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,(R Z5833 u120 120),Z1118,Z1118⟩,⟨Z2046,Z6979,Z2046,Z2046⟩,(R u121 Z2942 121)⟩,⟨⟨Z512,(R (R Z5165 u48 48) u112 112),Z512,Z512⟩,⟨(R (R Z1389 u92 92) u123 123),Z6122,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2238 u123 123),Z7155,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u64 Z3266 64)⟩,⟨⟨Z705,(R (R (R Z5399 u48 48) u112 112) u120 120),Z705,Z705⟩,⟨Z1570,Z6462,Z1570,Z1570⟩,⟨Z2439,Z7303,Z2439,Z2439⟩,Z3539⟩,⟨⟨Z885,(R (R Z5673 u48 48) u112 112),Z885,Z885⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6767,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2735 53),(R Z7641 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3730⟩⟩,⟨⟨⟨Z289,(R Z4936 u87 87),Z289,Z289⟩,⟨Z1186,(R (R Z5852 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z7038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,Z6193,Z1464,Z1464⟩,⟨Z2300,Z7197,Z2300,Z2300⟩,Z3355⟩,⟨⟨Z721,(R (R Z5466 u48 48) u112 112),Z721,Z721⟩,⟨(R u96 Z1635 96),Z6533,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7412 u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3585⟩,⟨⟨Z938,(R Z5703 u120 120),Z938,Z938⟩,⟨(R u117 Z1905 117),Z6839,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z7701 u92 92),Z2753,Z2753⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R (R Z5769 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z6910,Z1973,Z1973⟩,⟨(R u53 Z2809 53),Z7785,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,(R (R (R Z5038 u48 48) u112 112) u120 120),Z387,Z387⟩,⟨(R u121 Z1280 121),Z5974,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,(R Z7084 u92 92),Z2173,Z2173⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z639,(R (R (R Z5293 u48 48) u87 87) u112 112),Z639,Z639⟩,⟨(R (R Z1523 u14 14) u32 32),Z6302,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2354,Z7235,Z2354,Z2354⟩,Z3424⟩,⟨⟨Z747,(R (R Z5544 u48 48) u112 112),Z747,Z747⟩,⟨(R Z1736 u36 36),Z6602,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2646,Z7483,Z2646,Z2646⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,Z5802,Z1090,Z1090⟩,⟨Z2014,Z6936,Z2014,Z2014⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z462 u14 14),Z5086,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,Z6061,Z1341,Z1341⟩,⟨Z2210,(R Z7123 u92 92),Z2210,Z2210⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u78 Z693 78),(R (R Z5333 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6402,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2412,Z7262,Z2412,Z2412⟩,Z3489⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5576,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1788 u36 36),Z6719,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2700 100),(R Z7584 u92 92),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,(R (R Z5840 u48 48) u112 112),Z1125,Z1125⟩,⟨Z2083,(R Z6988 u92 92),Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨Z538,(R (R (R Z5174 u48 48) u112 112) u120 120),Z538,Z538⟩,⟨(R Z1393 u123 123),Z6136,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2245,Z7176,Z2245,Z2245⟩,Z3319⟩,⟨⟨Z709,Z5403,Z709,Z709⟩,⟨(R u96 Z1580 96),Z6482,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2443,(R Z7332 u92 92),Z2443,Z2443⟩,Z3546⟩,⟨⟨Z897,(R (R Z5687 u48 48) u112 112),Z897,Z897⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6800,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u117 Z2739 117),Z7663,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3737⟩⟩,⟨⟨⟨Z322,(R (R Z4959 u48 48) u112 112),Z322,Z322⟩,⟨(R Z1208 u32 32),(R Z5858 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,Z7043,Z2140,Z2140⟩,(R u57 Z3013 57)⟩,⟨⟨Z599,(R Z5233 u87 87),Z599,Z599⟩,⟨Z1472,Z6210,Z1472,Z1472⟩,⟨Z2316,Z7206,Z2316,Z2316⟩,Z3373⟩,⟨⟨Z729,Z5479,Z729,Z729⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6538,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7421,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5713 u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1913 117),Z6852,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),(R Z7714 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),(R (R Z5773 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,Z6915,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z7791,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,Z5989,Z1300,Z1300⟩,⟨(R Z2185 u122 122),(R Z7096 u92 92),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6342,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2379,(R Z7240 u92 92),Z2379,Z2379⟩,Z3441⟩,⟨⟨Z751,Z5557,Z751,Z751⟩,⟨Z1743,Z6618,Z1743,Z1743⟩,⟨(R Z2665 u123 123),(R Z7516 u92 92),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,(R (R Z5817 u48 48) u112 112),Z1101,Z1101⟩,⟨Z2022,Z6941,Z2022,Z2022⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z473 78),(R Z5111 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1350,Z6081,Z1350,Z1350⟩,⟨Z2219,Z7131,Z2219,Z2219⟩,(R u64 Z3221 64)⟩,⟨⟨(R u78 Z697 78),(R (R Z5366 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1546 78),Z6414,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2416,Z7281,Z2416,Z2416⟩,Z3500⟩,⟨⟨(R u65 Z840 65),(R Z5583 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),Z6736,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u53 Z2723 53),Z7599,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3718⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4671 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1134,(R (R Z5844 u48 48) u112 112),Z1134,Z1134⟩,⟨(R u57 Z2102 57),Z6998,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5186,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1410,Z6158,Z1410,Z1410⟩,⟨(R (R Z2268 u36 36) u48 48),Z7182,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,Z3331⟩,⟨⟨Z713,Z5409,Z713,Z713⟩,⟨(R u96 Z1586 96),(R Z6496 u92 92),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2448 u112 112),Z7341,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3570⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5691 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1871,Z6825,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z7676,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),Z4976,(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨(R u57 Z1242 57),(R Z5863 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2152,Z7047,Z2152,Z2152⟩,Z3068⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5261 u48 48) u87 87) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,Z6226,Z1490,Z1490⟩,⟨Z2321,Z7218,Z2321,Z2321⟩,Z3382⟩,⟨⟨Z733,(R (R (R Z5490 u48 48) u112 112) u120 120),Z733,Z733⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z6549,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2582,Z7432,Z2582,Z2582⟩,Z3596⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5733 u48 48) u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7737,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5785 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1990,Z6923,Z1990,Z1990⟩,⟨(R u117 Z2843 117),Z7838,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5069 u87 87) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,Z6002,Z1311,Z1311⟩,⟨Z2189,Z7110,Z2189,Z2189⟩,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z685 78),(R Z5305 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1534 78),Z6361,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2383 78),(R Z7246 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3465⟩,⟨⟨Z755,(R (R Z5567 u48 48) u112 112),Z755,Z755⟩,⟨(R u100 Z1750 100),Z6646,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2671,Z7536,Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,(R (R Z5821 u48 48) u112 112),Z1113,Z1113⟩,⟨Z2030,(R Z6960 u92 92),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨Z493,(R (R Z5150 u48 48) u112 112),Z493,Z493⟩,⟨Z1364,Z6101,Z1364,Z1364⟩,⟨Z2228,Z7140,Z2228,Z2228⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u78 Z701 78),Z5379,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1566,Z6438,Z1566,Z1566⟩,⟨Z2420,Z7295,Z2420,Z2420⟩,Z3524⟩,⟨⟨Z859,(R (R Z5656 u48 48) u112 112),Z859,Z859⟩,⟨(R Z1817 u67 67),Z6746,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u53 Z2728 53),(R Z7633 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z4914 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1153,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1153,Z1153⟩,⟨(R u121 Z2119 121),Z7025,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z554 4),(R Z5202 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z6178,Z1447,Z1447⟩,⟨(R u100 Z2282 100),(R Z7191 u92 92),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3341⟩,⟨⟨Z717,Z5417,Z717,Z717⟩,⟨Z1595,(R Z6510 u92 92),Z1595,Z1595⟩,⟨(R Z2452 u112 112),Z7367,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3579⟩,⟨⟨Z917,Z5695,Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z6833 u92 92),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z7688 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z4998 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),Z5868,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2160,Z7051,Z2160,Z2160⟩,Z3072⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1498,Z6253,Z1498,Z1498⟩,⟨Z2336,Z7222,Z2336,Z2336⟩,Z3390⟩,⟨⟨Z738,Z5494,Z738,Z738⟩,⟨(R u65 Z1694 65),Z6561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u122 122),(R Z7442 u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3620⟩,⟨⟨(R u4 Z980 4),(R (R Z5737 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z6898,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z7745,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25050 ok25050)
