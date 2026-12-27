import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135001673023848492) (lf 90117) (lf 90117)) (node (lf 97318524510375) (lf 1144040757645852726) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595473) (lf 140750642839620) (lf 132505178595473) (lf 132505178595473)) (lf 811059)) (node (node (lf 95117487743115) (lf 1080976069681348684) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 15435874394) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549287205854937160) (lf 103365905432624) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1153056760913526968)) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044462) (lf 124805576867876) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 140750643232836) (lf 131407277777063) (lf 131407277777063)) (lf 3309861)) (node (node (lf 3288670247) (lf 9298239971626505338924) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1044959920871243838) (lf 15638012101) (lf 15638012101)) (lf 16175177933) (lf 3457383))) (node (node (node (lf 1335435) (lf 1135002772669693998) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 9298194943326812946490) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 114359545266256) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 113810124955787) (lf 1080980467727859796) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 9372081021903331885156) (lf 3825655849) (lf 3825655849)) (node (lf 1024091) (lf 846777896021721124) (lf 1024091) (lf 1024091)) (lf 141304224653501)) (node (node (lf 105014031999119) (lf 1144009973467955246) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 1022413883442593828) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 1153035867104346182) (lf 15638257893) (lf 15638257893)) (lf 3473717)) (node (node (lf 12416589993) (lf 116559910174766) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 1022435876628267088) (lf 5436448837) (lf 5436448837)) (lf 7449927727) (lf 3252619))) (node (node (node (lf 581639) (lf 112159112134710) (lf 581639) (lf 581639)) (node (lf 1080961229026328744) (lf 116562057658446) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098997070630109332) (lf 140749300727856) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980549813)) (node (node (lf 10403094675) (lf 131950321729626) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 124804905680910) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943757518) (lf 1153025969352065062) (lf 139652943757518) (lf 139652943757518)) (lf 141304358887615)) (node (node (lf 1351717) (lf 15436333158) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 1022424878693253158) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 909387) (lf 3547567)) (node (node (lf 12550758539) (lf 112162266251316) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 101165003014200) (lf 44535523106831) (lf 44535523106831)) (lf 62129722695761) (lf 3539327))) (node (node (node (lf 1384593) (lf 102263507599418) (lf 1384593) (lf 1384593)) (node (lf 11363716797751741530148) (lf 126458065109076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804653084887) (lf 140752387735646) (lf 135804653084887) (lf 135804653084887)) (lf 16577781975)) (node (node (lf 954862087049461892) (lf 16912449543) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 124807724302404) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1153043562209460272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 102266124582956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1022421581366280248) (lf 4899528773) (lf 4899528773)) (lf 2056395) (lf 3342681)) (node (node (lf 130304007577741) (lf 12482723894) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 103365100011556) (lf 131406606491847) (lf 131406606491847)) (lf 132507057660081) (lf 131951999623280)))) (node (node (node (node (lf 155659) (lf 95666437537838) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 113262180548666) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 140752387670110) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056437)) (node (node (lf 774698310208405636) (lf 113258623877198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857884217955877012) (lf 1144052852273938522) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 122058408411230) (lf 14564384981) (lf 14564384981)) (lf 1153055660596461752)) (node (node (lf 102815008776331) (lf 1144052852877934716) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228325425) (lf 15235252378) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 140751448539216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375405)) (node (node (lf 3825541157) (lf 9371756733043346669614) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022431477776384068) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 3391851))) (node (node (node (lf 1597603) (lf 837768495663366196) (lf 1597603) (lf 1597603)) (node (lf 3288719401) (lf 954875277229064268) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 792723704303190052) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 7600770206283894702214) (lf 117656804606038) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716906541208) (lf 16845586572) (lf 101716906541208) (lf 101716906541208)) (node (lf 1024077) (lf 140750106165284) (lf 1024077) (lf 1024077)) (lf 1153060609606910140)) (node (node (lf 855771350710796430) (lf 125354929586230) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 1022421580024102948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189) (lf 3277113)) (node (node (lf 1400875) (lf 126455514972206) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 140754334384208) (lf 130306155323533) (lf 130306155323533)) (lf 16175194343) (lf 3375485))) (node (node (node (lf 1630343) (lf 8926216246) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1135020364117262414) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 936849887495585848) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 12013723795) (lf 15301910628) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1022424877082640398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144036915261587614) (lf 855787295105073200) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 9445881521099734106334)) (node (node (lf 88255274414894044227608580) (lf 1144039660281905252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 140752723427366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288176133264657432618) (lf 3162439)) (node (node (lf 1351139265060642858) (lf 9298122882434240004148) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 114912858300615) (lf 122055723941982) (lf 114912858300615) (lf 114912858300615)) (lf 13577312605488510992432) (lf 94568604278828))) (node (node (node (lf 1646761) (lf 12483354682) (lf 1646761) (lf 1646761)) (node (lf 101716973740197) (lf 9371981933915436531796) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 7305658333195195957270) (lf 135804250415255) (lf 135804250415255)) (lf 16577798329)) (node (node (lf 1252047976952643590) (lf 17046683655) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228309039) (lf 127558583746664) (lf 4228309039) (lf 4228309039)) (node (lf 128108474179749) (lf 1044938479991849016) (lf 128108474179749) (lf 128108474179749)) (lf 3227913)) (node (node (lf 88858040197222780681601030) (lf 9298086849239174463532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 1044959920468590648) (lf 5436416069) (lf 5436416069)) (lf 1941613) (lf 3473755)) (node (node (lf 130304812884109) (lf 113255738097718) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 855780695619387440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419117745) (lf 810742499852582956)))) (node (node (node (node (lf 1138821) (lf 954858787440328750) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 12482986042) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823225868432) (lf 140750105985038) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056439)) (node (node (lf 1171471) (lf 1035941172919189582) (lf 1171471) (lf 1171471)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368537) (lf 140753058873448) (lf 14564368537) (lf 14564368537)) (lf 1007707)) (node (node (lf 102264984453258) (lf 1144008873956327468) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926021652528) (lf 124808529657936) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 140753059151976) (lf 1908841) (lf 1908841)) (lf 3522861)) (node (node (lf 7046897705) (lf 9297996778346138517550) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 140752723673156) (lf 6107521035) (lf 6107521035)) (lf 9298240007367613317292) (lf 3408241))) (node (node (node (lf 1155205) (lf 12080685108) (lf 1155205) (lf 1155205)) (node (lf 97318524526761) (lf 125358016593996) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 1044925283436396580) (lf 119311307530389) (lf 119311307530389)) (lf 7852564533)) (node (node (lf 11879456911) (lf 1080981567239487574) (lf 11879456911) (lf 11879456911)) (node (lf 1414197357364863018) (lf 15235252364) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 69825364451407) (lf 1153018272770555942) (lf 69825364451407) (lf 69825364451407)) (lf 14093884496544902529086)) (node (node (lf 999903581552427150) (lf 1080966175754420282) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377182403) (lf 1044959919126413348) (lf 125908377182403) (lf 125908377182403)) (lf 16175145129) (lf 3473723)) (node (node (lf 11745468587) (lf 9371972905825460846638) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 140754334498910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718439) (lf 3473789))) (node (node (node (lf 1253511) (lf 126452763508790) (lf 1253511) (lf 1253511)) (node (lf 12550840499) (lf 138552290541646) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 104466222317630) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 15435874311) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021045) (lf 140754333843470) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 140750106263600) (lf 1876195) (lf 1876195)) (lf 9408965512754617893054)) (node (node (lf 125905692565667) (lf 783720899202629676) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1022421580829409328) (lf 127007486173379) (lf 127007486173379)) (lf 1941707) (lf 3211601)) (node (node (lf 103915460059301) (lf 131953475846196) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 96767359156272) (lf 131405666967751) (lf 131405666967751)) (lf 132507192074449) (lf 10604290102))) (node (node (node (lf 11476770955) (lf 1080966174076698682) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 7674674279463350894614) (lf 135804116066455) (lf 135804116066455)) (lf 16443580633)) (node (node (lf 711652314142883974) (lf 1080989263820882020) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705591) (lf 124807187447830) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 1153025970560024632) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162383)) (node (node (lf 127005338427555) (lf 11543461932) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 124807724630084) (lf 7047094345) (lf 7047094345)) (lf 7584194605) (lf 3318163)) (node (node (lf 8707709976289488486540) (lf 14362001462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 103366442188856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464107209818288) (lf 927836090164428844)))) (node (node (node (node (lf 1138823) (lf 1026916381478387758) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933395) (lf 96767359221808) (lf 5704933395) (lf 5704933395)) (lf 2056419)) (node (node (lf 87420906365067) (lf 14228168788) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389353557) (lf 7674593222366639472676) (lf 8389353557) (lf 8389353557)) (lf 2056379)) (node (node (lf 122606218076311) (lf 11678236718) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624713411) (lf 127558583795816) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1153043563148984382) (lf 62129454227529) (lf 62129454227529)) (lf 3457327)) (node (node (lf 15637749927) (lf 113261375242286) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1022439174492110918) (lf 13893198019) (lf 13893198019)) (lf 7584211023) (lf 3359091))) (node (node (node (lf 1105927) (lf 1135006071070359604) (lf 1105927) (lf 1105927)) (node (lf 132503030849681) (lf 139651667968076) (lf 132503030849681) (lf 132503030849681)) (node (lf 134704738771093) (lf 828759098391986224) (lf 134704738771093) (lf 134704738771093)) (lf 2007253)) (node (node (lf 14027202705) (lf 1089626) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 124808529543248) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579599) (lf 1153022670817132582) (lf 140202699579599) (lf 140202699579599)) (lf 141304358953199)) (node (node (lf 12013838499) (lf 14228373588) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 1022418281623388198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007725) (lf 3375425)) (node (node (lf 11745452195) (lf 12080037940) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 103363623616526) (lf 1695823) (lf 1695823)) (lf 17114718383) (lf 3408255))) (node (node (node (lf 1253509) (lf 139646903238710) (lf 1253509) (lf 1253509)) (node (lf 12550824083) (lf 9372081009808703979598) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 936856484565352516) (lf 122610110882003) (lf 122610110882003)) (lf 2023655)) (node (node (lf 117110136316053) (lf 16107044871) (lf 117110136316053) (lf 117110136316053)) (node (lf 1135011022429913260) (lf 124806918996024) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 8191210149419573297200) (lf 1876069) (lf 1876069)) (lf 17249050865)) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1044959919931719728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958091) (lf 3424599)) (node (node (lf 97318390243469) (lf 9298194940028278063156) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 122056126595166) (lf 131405666967695) (lf 131405666967695)) (lf 141303419347177) (lf 1294471))) (node (node (node (lf 13624270987) (lf 954875280114745420) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 9298185951520720978006) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1153025968278323222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248886969)) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 1022425977131155478) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 936853188714823742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277079)) (node (node (lf 1035923583082487942) (lf 139649520484396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 17181728956) (lf 14564270279) (lf 14564270279)) (lf 8389500973) (lf 3457381)) (node (node (lf 26941189316623) (lf 16107044918) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271052884099144) (lf 127555966435432) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 958563) (lf 11543814188))))) (node (node (node (node (node (lf 155653) (lf 1144008872278605868) (lf 155653) (lf 155653)) (node (lf 105015240155307) (lf 1144046255204073526) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579145) (lf 936857583540109382) (lf 132505178579145) (lf 132505178579145)) (lf 679987)) (node (node (lf 112709673787531) (lf 1135019265209892940) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 16107044954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189121973370952) (lf 140749300777008) (lf 189121973370952) (lf 189121973370952)) (lf 1153056760913395896)) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044446) (lf 124805711085606) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288167) (lf 140750777450566) (lf 135805324288167) (lf 135805324288167)) (lf 3227943)) (node (node (lf 3825541159) (lf 9372026947921477763116) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 140752723623998) (lf 14564335817) (lf 14564335817)) (lf 16175177901) (lf 3539303))) (node (node (node (lf 1597579) (lf 1144009971790233646) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 9372026955618059157562) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 122056126660702) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 113811198697611) (lf 1135023663256404052) (lf 113811198697611) (lf 113811198697611)) (node (lf 1405154423445291048) (lf 9372081023002843512934) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389304397) (lf 7305739405685070168100) (lf 8389304397) (lf 8389304397)) (lf 1153060609606975724)) (node (node (lf 122606218043535) (lf 12080889908) (lf 122606218043535) (lf 122606218043535)) (node (lf 8338874188302428700867) (lf 1022418281489170468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175145191) (lf 1153043563685855302) (lf 16175145191) (lf 16175145191)) (lf 3424567)) (node (node (lf 15637815465) (lf 117659421818926) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1022439175163199568) (lf 114912724082829) (lf 114912724082829)) (lf 8523735119) (lf 3449251))) (node (node (node (lf 1171591) (lf 113258623778870) (lf 1171591) (lf 1171591)) (node (lf 1080961229026328720) (lf 117661569302606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 103366442254392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443547861)) (node (node (lf 12013707411) (lf 138547391594586) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 1022408384407977998) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 7674674293757002055728) (lf 122609909481630) (lf 122609909481630)) (lf 141304358756543)) (node (node (lf 55528894341157) (lf 16107421808) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022431475763118118) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3195205)) (node (node (lf 6862972516324592599178) (lf 113261777895476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784527) (lf 12617678988) (lf 52232238784527) (lf 52232238784527)) (lf 62129722695729) (lf 113258757996549))) (node (node (node (lf 1646737) (lf 12482723845) (lf 1646737) (lf 1646737)) (node (lf 1387172460663054386) (lf 131955623329876) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 122610110881943) (lf 140753058824296) (lf 122610110881943) (lf 122610110881943)) (lf 17249001689)) (node (node (lf 954862087250813060) (lf 16912539772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341815) (lf 124807858520134) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 1153049059767681072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 9371783753541599313964) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 1130507972423172152) (lf 5436416071) (lf 5436416071)) (lf 2056363) (lf 3359067)) (node (node (lf 103915460010125) (lf 1135009369000722486) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 999889286625738788) (lf 131405532684431) (lf 131405532684431)) (lf 141303419314385) (lf 138549069406332)))) (node (node (node (node (lf 286731) (lf 837765197128482862) (lf 286731) (lf 286731)) (node (lf 131403519221927) (lf 9298086856935755857978) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855378520966094717072) (lf 140753058758760) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2007267)) (node (node (lf 918813498284261508) (lf 13825515598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 126459138850916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 17181409434) (lf 14564384969) (lf 14564384969)) (lf 2056315)) (node (node (lf 86871821664394) (lf 783720903766032428) (lf 86871821664394) (lf 86871821664394)) (node (lf 516153) (lf 16845865114) (lf 516153) (lf 516153)) (node (lf 9076870068535266394278) (lf 999917877149286488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391789)) (node (node (lf 7046766629) (lf 11677384750) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1022435875822960708) (lf 5302231115) (lf 5302231115)) (lf 16980484301) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 918833288956182580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703087) (lf 116561923440716) (lf 7583703087) (lf 7583703087)) (node (lf 5704933445) (lf 828752501322219556) (lf 5704933445) (lf 5704933445)) (lf 8389566549)) (node (node (lf 7600842263877932630150) (lf 14362386518) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 124805576753188) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1153025969217847332) (lf 1826911) (lf 1826911)) (lf 1139548161054703804)) (node (node (lf 999886538786652302) (lf 126454441230390) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943860034904068) (lf 1022424878559035428) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15638241481) (lf 3359035)) (node (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1044959922616074328) (lf 130305886822541) (lf 130305886822541)) (lf 17114734831) (lf 3391869))) (node (node (node (lf 1188989886728814596) (lf 1089590) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 3691421747) (lf 125358150811726) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 972878684514615352) (lf 52232775721043) (lf 52232775721043)) (lf 8523800679)) (node (node (lf 14161207443) (lf 15301640199) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 1022425976594284558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 936852088397889584) (lf 1859683) (lf 1859683)) (lf 9445881521099734106302)) (node (node (lf 95119098552483) (lf 1144040759793533030) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007486189767) (lf 140754334040102) (lf 127007486189767) (lf 127007486189767)) (lf 1958125) (lf 3211591)) (node (node (lf 97318390292645) (lf 12080332852) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945547) (lf 127553282080872) (lf 122609573945547) (lf 122609573945547)) (lf 111225344864161882050265136) (lf 95668115906606))) (node (node (node (lf 7379454317793767374980) (lf 1026922978548154426) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740181) (lf 14362034262) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631495) (lf 7674593214670058078230) (lf 122609976631495) (lf 122609976631495)) (lf 16577667257)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341879) (lf 17181728916) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 140750106329144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260681)) (node (node (lf 96218610196643) (lf 116559775957036) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 140752723574840) (lf 5973286981) (lf 5973286981)) (lf 7584194661) (lf 3490139)) (node (node (lf 6936768500368374268044) (lf 13825065014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 882802293383659568) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9445818464107210014928) (lf 94566925910060)))) (node (node (node (node (lf 1204357) (lf 963865986829303854) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 1135009369000984634) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1153030365788028942) (lf 1728595) (lf 1728595)) (lf 2023651)) (node (node (lf 1215997189164187654) (lf 1135020364721520718) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772698647) (lf 131956831289446) (lf 31339772698647) (lf 31339772698647)) (node (lf 977398781112287384) (lf 6789149506826970382372) (lf 977398781112287384) (lf 977398781112287384)) (lf 1007675)) (node (node (lf 837756402512576650) (lf 918829992099020846) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 124809066528856) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 1153029269497610302) (lf 62129454243941) (lf 62129454243941)) (lf 3359023)) (node (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 140754334285892) (lf 13893214411) (lf 13893214411)) (lf 1957999) (lf 3441009))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 97318524526737) (lf 126457528238156) (lf 97318524526737) (lf 97318524526737)) (node (lf 117112149942421) (lf 140748495421476) (lf 117112149942421) (lf 117112149942421)) (lf 7852433461)) (node (node (lf 14026940559) (lf 1135024762163740677) (lf 14026940559) (lf 14026940559)) (node (lf 1414197357163462698) (lf 16845865100) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 69825364418639) (lf 7231952430489609371686) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544902398014)) (node (node (lf 2617548835) (lf 1144016570537721914) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 140752723410980) (lf 117111747322053) (lf 117111747322053)) (lf 8855486620552901755048) (lf 3506491)) (node (node (lf 11611234467) (lf 9298239972726016966702) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 140753059471464) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16040911055) (lf 3539325))) (node (node (node (lf 1384583) (lf 131950321729590) (lf 1384583) (lf 1384583)) (node (lf 12148170915) (lf 139651802185806) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 114361826967632) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647)) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100906021037) (lf 124804637294614) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 7231979457584931782704) (lf 1892579) (lf 1892579)) (lf 17249067261)) (node (node (lf 125906229436579) (lf 95669054717996) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1130507971886301232) (lf 127008023109831) (lf 127008023109831)) (lf 1941675) (lf 3244369)) (node (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 101165405667384) (lf 114912858267791) (lf 114912858267791)) (lf 141303419363537) (lf 10604306486))) (node (node (node (lf 13624254603) (lf 1135009369605242938) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1153022669743390742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443580601)) (node (node (lf 7895918115861830975622) (lf 1135032459349426276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705583) (lf 1022421579084578838) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1153043562746331192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244303)) (node (node (lf 783718705347707014) (lf 125355869110316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 124807858847814) (lf 7047159881) (lf 7047159881)) (lf 8389501029) (lf 3342687)) (node (node (lf 8707709974640019669132) (lf 737334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 104466222252094) (lf 1712209) (lf 1712209)) (lf 9445818464106941382832) (lf 954857687928700972)))) (node (node (node (node (lf 1204359) (lf 1035923580733145134) (lf 1204359) (lf 1204359)) (node (lf 8781442908838841073806) (lf 138550948364346) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 101165405732920) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 96217938927759) (lf 14228185172) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 139654083887216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 745557) (lf 846773497975144484) (lf 745557) (lf 745557)) (lf 2072701)) (node (node (lf 105014032031887) (lf 1035923582410866734) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161584323) (lf 17181728922) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1153049060707205182) (lf 62129454227497) (lf 62129454227497)) (lf 3522863)) (node (node (lf 11879653541) (lf 8486430111093989425198) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 1044959921408114758) (lf 13893197963) (lf 13893197963)) (lf 7584210991) (lf 3391859))) (node (node (node (lf 122887) (lf 1144013270325116980) (lf 122887) (lf 122887)) (node (lf 132503030833321) (lf 8486529206778466173004) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470204565) (lf 103365905383472) (lf 134704470204565) (lf 134704470204565)) (lf 2007221)) (node (node (lf 936845489248256140) (lf 1106010) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916399648939) (lf 124809066414168) (lf 103916399648939) (lf 103916399648939)) (node (lf 122609976598687) (lf 140750106181670) (lf 122609976598687) (lf 122609976598687)) (lf 141304358953183)) (node (node (lf 12013854883) (lf 14362591318) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 124807187578918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 893003) (lf 3408193)) (node (node (lf 12550791339) (lf 1144013269854765108) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784587) (lf 936826797214531598) (lf 52232238784587) (lf 52232238784587)) (lf 16040714415) (lf 3441023))) (node (node (node (lf 1384581) (lf 139647037456438) (lf 1384581) (lf 1384581)) (node (lf 837768498751226002) (lf 117661971955796) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 1044942875622441028) (lf 119311441748167) (lf 119311441748167)) (lf 2023639)) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150198964) (lf 12617678947) (lf 138551150198964) (lf 138551150198964)) (node (lf 64328477483045) (lf 1153025970023153712) (lf 64328477483045) (lf 64328477483045)) (lf 141304291885296)) (node (node (lf 6641602578041397330052) (lf 9371756731943835041836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 140752723509296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958059) (lf 3178841)) (node (node (lf 130304007577765) (lf 9371981916323250487348) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 127553684734056) (lf 122609439695047) (lf 122609439695047)) (lf 132507057856721) (lf 125354929856612))) (node (node (node (lf 11476885643) (lf 13691297868) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 9298194958719975735382) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 8191237156723686408214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248755897)) (node (node (lf 12416393367) (lf 1080990363332509798) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866527) (lf 1022431474689376278) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 1044939579771912254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326231)) (node (node (lf 1035923583015338118) (lf 9371972904725949218860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 17181925564) (lf 15638012103) (lf 15638012103)) (lf 7315497005) (lf 3359079)) (node (node (lf 34637770711055) (lf 16912449590) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513271052884082760) (lf 17181409420) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 958515) (lf 1026915281966759980))))) (node (node (node (node (node (lf 548869) (lf 1144008872412823596) (lf 548869) (lf 548869)) (node (lf 97318524510351) (lf 1144052852273938486) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 999913475881549904) (lf 132505178579089) (lf 132505178579089)) (lf 111830139851395718072385586)) (node (node (lf 112711552835723) (lf 954876379626373198) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 16912449626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 189121973354568) (lf 936849887898239032) (lf 189121973354568) (lf 189121973354568)) (lf 1108019664322756792)) (node (node (lf 972878684850667668) (lf 1135039056419192944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1144019321196232862) (lf 124806382174256) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 999913479102775376) (lf 128108608413863) (lf 128108608413863)) (lf 3260711)) (node (node (lf 7046766631) (lf 9372080991117006307372) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 140754334236734) (lf 15638077641) (lf 15638077641)) (lf 16980484325) (lf 3211625))) (node (node (node (lf 1335443) (lf 1144009971924451374) (lf 1335443) (lf 1335443)) (node (lf 3288719405) (lf 9372080998813587701818) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 127553684799592) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450)) (node (node (lf 113811198828687) (lf 1144030862511161428) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 15234924684) (lf 12416622761) (lf 12416622761)) (node (lf 696397) (lf 855787294299766820) (lf 696397) (lf 696397)) (lf 9445872513900345131196)) (node (node (lf 122608365592727) (lf 1144013272002838580) (lf 122608365592727) (lf 122608365592727)) (node (lf 1613893) (lf 124807187562532) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1153043564356943952) (lf 15638257865) (lf 15638257865)) (lf 3473719)) (node (node (lf 15637881001) (lf 11677679662) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1044959922079203408) (lf 112713566560397) (lf 112713566560397)) (lf 8523735087) (lf 3187075))) (node (node (node (lf 1237127) (lf 116557158711350) (lf 1237127) (lf 1237127)) (node (lf 1080961229026295952) (lf 9298122896727891165262) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1098995421161226388) (lf 855785094202769464) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443547829)) (node (node (lf 14161191059) (lf 138547525812314) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1022413881966198798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943757470) (lf 8191183127821809025072) (lf 139652943757470) (lf 139652943757470)) (lf 140204310257855)) (node (node (lf 88253503491431971867082756) (lf 16912728188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1022435873809694758) (lf 56630687948871) (lf 56630687948871)) (lf 811051) (lf 3260741)) (node (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 104463537897534) (lf 52232104501263) (lf 52232104501263)) (lf 62129454063665) (lf 126452897726469))) (node (node (node (lf 1384601) (lf 12483338298) (lf 1384601) (lf 1384601)) (node (lf 1387172460461703204) (lf 138552693194836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135804250415303) (lf 846766899965755414) (lf 135804250415303) (lf 135804250415303)) (lf 17249001657)) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 124809066479704) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 936852088934760504) (lf 130307766132901) (lf 130307766132901)) (lf 3178761)) (node (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1022424879901212728) (lf 5973286983) (lf 5973286983)) (lf 1663147) (lf 3391835)) (node (node (lf 130304812884133) (lf 1144016568389681206) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491791) (lf 792724803277946918) (lf 131406606491791) (lf 131406606491791)) (lf 141303419314353) (lf 783720902088310828)))) (node (node (node (node (lf 548875) (lf 918829990421299246) (lf 548875) (lf 548875)) (node (lf 105015240155279) (lf 116560715481146) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823360118928) (lf 6124994650483552600078) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2007251)) (node (node (lf 918828891447050372) (lf 13825531982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 131956697071716) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 140751448260688) (lf 14564384921) (lf 14564384921)) (lf 1024123)) (node (node (lf 102265185853586) (lf 11544018988) (lf 102265185853586) (lf 102265185853586)) (node (lf 516145) (lf 124807321698366) (lf 516145) (lf 516145)) (node (lf 9076843046387410583718) (lf 140751985410136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440941)) (node (node (lf 3825606697) (lf 1144009971319881774) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1022439174357893188) (lf 6107537483) (lf 6107537483)) (lf 16980484269) (lf 3285391))) (node (node (node (lf 303109) (lf 954862085975212084) (lf 303109) (lf 303109)) (node (lf 7583703085) (lf 117661435084876) (lf 7583703085) (lf 7583703085)) (node (lf 5973385285) (lf 103365100077092) (lf 5973385285) (lf 5973385285)) (lf 8389566517)) (node (node (lf 7600842271574581174406) (lf 14362402902) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11585104751532957909034) (lf 124806382059568) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909938767) (lf 846773498109362214) (lf 52232909938767) (lf 52232909938767)) (lf 2089087)) (node (node (lf 999903581552459926) (lf 139648580960310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 1022425978070679588) (lf 117111747289283) (lf 117111747289283)) (lf 15638241449) (lf 3391803)) (node (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027697860) (lf 140754334449752) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175194319) (lf 3416479))) (node (node (node (lf 1106053) (lf 1105974) (lf 1106053) (lf 1106053)) (node (lf 3959857203) (lf 126457662455886) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1044936278552674360) (lf 52232775721031) (lf 52232775721031)) (lf 8523800663)) (node (node (lf 12013756563) (lf 15435874309) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1022435872199081998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 999902483181191216) (lf 827491) (lf 827491)) (lf 9445881521099733975230)) (node (node (lf 99517145063587) (lf 1135039058096914544) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 1022418282294476848) (lf 127008023060679) (lf 127008023060679)) (lf 1941731) (lf 3260743)) (node (node (lf 103915728511147) (lf 125356405981236) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 17181081740) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510795824) (lf 95668115922990))) (node (node (node (lf 9597722763) (lf 1035930177802911802) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 1135024762163773526) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 1153012774138593302) (lf 118211661586583) (lf 118211661586583)) (lf 17248985305)) (node (node (lf 118208171548823) (lf 1035953267547095140) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 17181925524) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 7674701319752812838968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293449)) (node (node (lf 127004935774371) (lf 117659287601196) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028805) (lf 140754334187576) (lf 7047028805) (lf 7047028805)) (lf 8389533805) (lf 3539291)) (node (node (lf 8707709976289488486564) (lf 1135020364117164086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 936845488912203824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445818464107210014896) (lf 837764097616855084)))) (node (node (node (node (lf 1335429) (lf 11678031918) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1153035863346249742) (lf 5839167571) (lf 5839167571)) (lf 2023635)) (node (node (lf 1216014781350232070) (lf 1135020364855738446) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 34638307581975) (lf 138553901154406) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 846768000416923684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 2072827)) (node (node (lf 87421577519247) (lf 927837191353778222) (lf 87421577519247) (lf 87421577519247)) (node (lf 4765294659) (lf 124809469182046) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1153030369009254462) (lf 57731273498665) (lf 57731273498665)) (lf 3408175)) (node (node (lf 11879653543) (lf 112161863598126) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022431477910601798) (lf 13758980291) (lf 13758980291)) (lf 7584211047) (lf 3457393))) (node (node (node (lf 1351813) (lf 1035926879268028468) (lf 1351813) (lf 1351813)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771141) (lf 828753600833847334) (lf 134704738771141) (lf 134704738771141)) (lf 2072821)) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 124807724236868) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576312102422495310) (lf 7674674288259443916838) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 14093884496544365527102)) (node (node (lf 11208532131) (lf 13691502668) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 140754334023716) (lf 125907840344261) (lf 125907840344261)) (lf 909421) (lf 3522875)) (node (node (lf 12550774955) (lf 9372026949020989390894) (lf 12550774955) (lf 12550774955)) (node (lf 1062962225558880396) (lf 140754334580840) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040911023) (lf 3359103))) (node (node (node (lf 1646727) (lf 138547391594550) (lf 1646727) (lf 1646727)) (node (lf 12148170899) (lf 9298194954321929224270) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 127555966500968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575)) (node (node (lf 117108257235091) (lf 16107044869) (lf 117108257235091) (lf 117108257235091)) (node (lf 139100905971885) (lf 15234973844) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 7305766433879904206896) (lf 1859779) (lf 1859779)) (lf 141304359002353)) (node (node (lf 99517413531813) (lf 9297942734051098345516) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1022424879364341808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958115) (lf 3260753)) (node (node (lf 103915460059277) (lf 139650057355316) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606508239) (lf 12617728140) (lf 131406606508239) (lf 131406606508239)) (lf 141303419363505) (lf 116558836834388))) (node (node (node (lf 10403045515) (lf 1144016568860000314) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 140750106050582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443449529)) (node (node (lf 963853893275631750) (lf 1144039658604183652) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216672815) (lf 1130507970141470742) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 882809993186279486) (lf 1892455) (lf 1892455)) (lf 3162391)) (node (node (lf 8486285992611741450374) (lf 131952938975276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 124808529936464) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 3391845)) (node (node (lf 8707709976289488437388) (lf 15301640246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 108864268763206) (lf 62127843434573) (lf 62127843434573)) (lf 9445818463007429755056) (lf 963864887183458348)))) (node (node (node (node (lf 1335431) (lf 1080959577006932014) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 12617728148) (lf 14430150867) (lf 14430150867)) (lf 2056371)) (node (node (lf 113810124972175) (lf 1026937272199315540) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 8389353549) (lf 7010555471708161441828) (lf 8389353549) (lf 8389353549)) (lf 1711436586065756268)) (node (node (lf 122606218076303) (lf 1080959578684653614) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624729795) (lf 17181925530) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960214593576) (lf 8560181070686570725444) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375413)) (node (node (lf 12416524453) (lf 9298086850338686091310) (lf 12416524453) (lf 12416524453)) (node (lf 927853687049044106) (lf 140752723689542) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523735143) (lf 3424627))) (node (node (node (lf 188423) (lf 1144013270459334708) (lf 188423) (lf 188423)) (node (lf 132503030833297) (lf 9298185946023162839116) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 855780696156258352) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16980549861)) (node (node (lf 1204243) (lf 125353251864666) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 127558583681128) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699579551) (lf 7231979452087373643814) (lf 140202699579551) (lf 140202699579551)) (lf 141304358953151)) (node (node (lf 12013887651) (lf 1294426) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1022421580158320678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 892971) (lf 3473729)) (node (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139599) (lf 10335977612) (lf 44535523139599) (lf 44535523139599)) (lf 1974385) (lf 3473791))) (node (node (node (lf 1646725) (lf 918836587491065914) (lf 1646725) (lf 1646725)) (node (lf 1482805) (lf 14227816532) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 140750642905156) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 16912449541) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551150198956) (lf 15235252372) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 1153029268558086192) (lf 57731139018789) (lf 57731139018789)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 11543167020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 140754334122032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859787) (lf 3227993)) (node (node (lf 103915728511117) (lf 9372026952319524274228) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 17181130892) (lf 113813078204559) (lf 113813078204559)) (lf 141303419347153) (lf 125354929872996))) (node (node (node (lf 13624369291) (lf 13691314252) (lf 13624369291) (lf 13624369291)) (node (lf 103915996881045) (lf 9372081014206750490710) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 8560289131788860375062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 15638143161)) (node (node (lf 14563877015) (lf 1135033558861054054) (lf 14563877015) (lf 14563877015)) (node (lf 140200551768223) (lf 1044959918186889238) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 140750240579646) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173)) (node (node (lf 1384489) (lf 9298194935630231552044) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022424880303865918) (lf 14027399365) (lf 14027399365)) (lf 16175177957) (lf 3408231)) (node (node (lf 91277957943850287122169894) (lf 17046683702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595533) (lf 140750240186430) (lf 132505178595533) (lf 132505178595533)) (lf 974947) (lf 1035922481221517356))))) (node (node (node (node (node (lf 90119) (lf 810743599364210734) (lf 90119) (lf 90119)) (node (lf 105015240155303) (lf 112162668904506) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823360118984) (lf 140751448146000) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023669)) (node (node (lf 112711552868493) (lf 963883579015348302) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 17046683738) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764553) (lf 107764757250116) (lf 119311441764553) (lf 119311441764553)) (lf 1153056760108089528)) (node (node (lf 102815008776339) (lf 1144052852743716988) (lf 102815008776339) (lf 102815008776339)) (node (lf 139650795946142) (lf 124806919045176) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 1044949475376562256) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 3288670245) (lf 9297969756748374245422) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022425980218163268) (lf 15638143177) (lf 15638143177)) (lf 15906676941) (lf 3309929))) (node (node (node (lf 1597587) (lf 98964972421172) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 113263388508236) (lf 62125695688749) (lf 62125695688749)) (node (lf 963886882651390098) (lf 17181130900) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 1144030862645379156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 15234973836) (lf 12416622745) (lf 12416622745)) (node (lf 1024085) (lf 936852087592583204) (lf 1024085) (lf 1024085)) (lf 1153060609606975676)) (node (node (lf 122608365592719) (lf 1294390) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926090784102505085681668) (lf 138001327095844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257833) (lf 1153049062854688862) (lf 15638257833) (lf 15638257833)) (lf 3522871)) (node (node (lf 8560118009301034123428) (lf 125356003328046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 140752723771472) (lf 114912724033677) (lf 114912724033677)) (lf 7449731119) (lf 3219847))) (node (node (node (lf 1368199) (lf 117656670355510) (lf 1368199) (lf 1368199)) (node (lf 1080961228892078224) (lf 13825163342) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1098997070629994644) (lf 882806691967041592) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16443416757)) (node (node (lf 10403111059) (lf 139646903238746) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1130507969604599822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943691934) (lf 1153022671488221232) (lf 139652943691934) (lf 139652943691934)) (lf 140203773386943)) (node (node (lf 88255274414891845003001860) (lf 17046945918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1044959919260631078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 614443) (lf 3342661)) (node (node (lf 11068532859376786292772) (lf 117659824472116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465414) (lf 114359142547536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510992464) (lf 131950455947269))) (node (node (node (lf 1646745) (lf 12482723847) (lf 1646745) (lf 1646745)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 8191093041535610290198) (lf 119311441649815) (lf 119311441649815)) (lf 16577798361)) (node (node (lf 1252030384766599174) (lf 17046741118) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523341883) (lf 124809469132894) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 999902483718062136) (lf 134705812644005) (lf 134705812644005)) (lf 3211529)) (node (node (lf 56628540203047) (lf 113261241024556) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1022425979412856888) (lf 7047028807) (lf 7047028807)) (lf 9224444023323630321834) (lf 3440987)) (node (node (lf 130303739076749) (lf 13690830902) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 103365905317936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132506789224625) (lf 783720902222528556)))) (node (node (node (node (lf 286739) (lf 927837189676056622) (lf 286739) (lf 286739)) (node (lf 131404458762415) (lf 117660227125306) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080978823360086160) (lf 7305586271203111387150) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007219)) (node (node (lf 918828891648401540) (lf 1026933973664432206) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930791) (lf 138553766936676) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 140752387784798) (lf 14564368585) (lf 14564368585)) (lf 1040507)) (node (node (lf 102265185853578) (lf 1080958479173025836) (lf 102265185853578) (lf 102265185853578)) (node (lf 466993) (lf 124807724351556) (lf 466993) (lf 466993)) (node (lf 9076870067985174806694) (lf 140752388063326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457325)) (node (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1044959921273897028) (lf 6107553867) (lf 6107553867)) (lf 15906480301) (lf 3375473))) (node (node (node (lf 565253) (lf 98964972716084) (lf 565253) (lf 565253)) (node (lf 7583703081) (lf 13690945612) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 882795696850763812) (lf 119311307530437) (lf 119311307530437)) (lf 7852564565)) (node (node (lf 9731956877) (lf 1035945570965700694) (lf 9731956877) (lf 9731956877)) (node (lf 1414197357364863026) (lf 124806918930488) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364451415) (lf 7010555472807673069606) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902529118)) (node (node (lf 999903581552459918) (lf 12483543098) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840311491) (lf 1022439172210409508) (lf 125907840311491) (lf 125907840311491)) (lf 16175145161) (lf 3440955)) (node (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 140752723886174) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175194287) (lf 3441021))) (node (node (node (lf 1187975) (lf 125353251864630) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 131955220676686) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 140749837598776) (lf 52232775720983) (lf 52232775720983)) (lf 8523800631)) (node (node (lf 14161240211) (lf 15436128358) (lf 14161240211) (lf 14161240211)) (node (lf 103916399665325) (lf 1044959917650018318) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 1044938479454978096) (lf 843875) (lf 843875)) (lf 9445881521099197104318)) (node (node (lf 99517413499043) (lf 7600842279266732589100) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 124807187660848) (lf 118211393151171) (lf 118211393151171)) (lf 2056429) (lf 3457359)) (node (node (lf 97318390292621) (lf 126455917625396) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 103364160487446) (lf 122609573945543) (lf 122609573945543)) (lf 141303419363561) (lf 98966650789940))) (node (node (node (lf 10403029131) (lf 1035930177937129530) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 125358687682646) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 1153018271696814102) (lf 135804653068487) (lf 135804653068487)) (lf 17248985273)) (node (node (lf 118208171532435) (lf 1035953267681312868) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576148527) (lf 124804905746454) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 8191210153817619808312) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326217)) (node (node (lf 127005338443943) (lf 9298122878036193493036) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 124807321976894) (lf 5973352521) (lf 5973352521)) (lf 7584194637) (lf 3162463)) (node (node (lf 8707655931444491223180) (lf 14227767350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 140749300662320) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8892402629997261095088) (lf 918828890909671468)))) (node (node (node (node (lf 1597573) (lf 11678048302) (lf 1597573) (lf 1597573)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 1153043559927758862) (lf 6107603027) (lf 6107603027)) (lf 2023603)) (node (node (lf 1216014783430647814) (lf 116557158760532) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 93696104730989123407855654) (lf 139653412798566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603021) (lf 7010510435711887654948) (lf 6107603021) (lf 6107603021)) (lf 2089211)) (node (node (lf 105014032031895) (lf 95668115554350) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 138003608715358) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 1153040264614051902) (lf 62129454243881) (lf 62129454243881)) (lf 3440943)) (node (node (lf 12416524455) (lf 927837186790375470) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022435875957178438) (lf 13758980235) (lf 13758980235)) (lf 8523751535) (lf 3482023))) (node (node (node (lf 1613957) (lf 1080962875541815348) (lf 1613957) (lf 1613957)) (node (lf 132503030849705) (lf 138552156323916) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307415701) (lf 140748629639206) (lf 119311307415701) (lf 119311307415701)) (lf 2007269)) (node (node (lf 14026940557) (lf 1135024762902249558) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 124807858454598) (lf 105016045559987) (lf 105016045559987)) (node (lf 1576329145188270158) (lf 8560118003799113007142) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 115457101795695841518534718)) (node (node (lf 11476967587) (lf 13825720398) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1022413883576811558) (lf 125908377247941) (lf 125908377247941)) (lf 893027) (lf 3350935)) (node (node (lf 11611234443) (lf 9372080992216517935150) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027648652) (lf 792711609138413582) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114718415) (lf 3383707))) (node (node (node (lf 1187973) (lf 138547525812278) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 9298239990318203011150) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 17181409428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089207)) (node (node (lf 117110136283283) (lf 16107217008) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916332548268) (lf 124806382125104) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 7674701315354766327856) (lf 1859747) (lf 1859747)) (lf 17249067249)) (node (node (lf 125905692598437) (lf 9371729710346070769708) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1022425978875985968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056431) (lf 3342673)) (node (node (lf 103915728511141) (lf 9371972909123995729972) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 114359545200720) (lf 122609573945487) (lf 122609573945487)) (lf 132507191877809) (lf 1294469))) (node (node (node (lf 11476787339) (lf 1144016568994218042) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 7674701301061115166742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248887001)) (node (node (lf 963857191877664902) (lf 1144039658134208519) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911243935) (lf 1022424877619511318) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 891817192441036862) (lf 57731273252903) (lf 57731273252903)) (lf 3227927)) (node (node (lf 1035920284480454790) (lf 138550008840236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 127558584074344) (lf 14027399367) (lf 14027399367)) (lf 8389501005) (lf 3424613)) (node (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525640) (lf 122058408296542) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 974965) (lf 94566926204972)))) (node (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 9371972912422530613306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 104463940616254) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 96217938911371) (lf 1035944471454072916) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 9371981942711529554020) (lf 3825655861) (lf 3825655861)) (node (lf 745549) (lf 1153018272636338212) (lf 745549) (lf 745549)) (lf 141304224719037)) (node (node (lf 122608365592731) (lf 1135002774213197870) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 1153043563551637572) (lf 132506789404901) (lf 132506789404901)) (lf 3424565)) (node (node (lf 15637749925) (lf 9371873826633658515502) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (lf 7449927759) (lf 3539315))) (node (node (node (lf 319495) (lf 102263507337270) (lf 319495) (lf 319495)) (node (lf 797232803100295312) (lf 9371981929517390020684) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972894631594852500) (lf 936845489449074736) (lf 972894631594852500) (lf 972894631594852500)) (lf 16980549845)) (node (node (lf 10134659219) (lf 126452763508826) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 17181925516) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699514015) (lf 7674701309857208188966) (lf 140202699514015) (lf 140202699514015)) (lf 141304358887647)) (node (node (lf 8338730055520019054755) (lf 15302115428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 1130507971215212582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 909411) (lf 3522881)) (node (node (lf 12550758563) (lf 9371783757939645825076) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 96766956503088) (lf 52232238784583) (lf 52232238784583)) (lf 62129856913489) (lf 3506559))) (node (node (node (lf 1253521) (lf 954865384510095418) (lf 1253521) (lf 1253521)) (node (lf 31339638579237) (lf 125358553464916) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881991) (lf 140751448211536) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138551150149804) (lf 124807321649214) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280644) (lf 1153040263674527792) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1144008871808253996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 124807187726392) (lf 1646665) (lf 1646665)) (lf 1859755) (lf 3277145)) (node (node (lf 130304812916909) (lf 9372080995515052818484) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439694991) (lf 792723703766319140) (lf 122609439694991) (lf 122609439694991)) (lf 141303419347121) (lf 126454441484390))) (node (node (node (lf 7453250302387237781643) (lf 1026932874152804428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 15301640282) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 828753601236500518) (lf 1777753) (lf 1777753)) (lf 1153056760913527000)) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 105015844126878) (lf 140754333909014) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 936856487249707076) (lf 131407277777095) (lf 131407277777095)) (lf 3260709)) (node (node (lf 2751782949) (lf 9371981911925203976236) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022435875420307518) (lf 14564270277) (lf 14564270277)) (lf 16980517101) (lf 3424615)) (node (node (lf 91277957943850287122169870) (lf 1144039658134208566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 999906878811783236) (lf 114912858316945) (lf 114912858316945)) (lf 974899) (lf 1080958477495304236))))))
set_option maxRecDepth 524288 in
private def p31868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c5934a458d2e2e4c54e48958d6e390444a48c58956231425784b1116e291403580b107d9231625588c514da01ac25980b107da29225c9ca8510de179c29185311c76133472f868b0ac2155c34c8a1b152a16743258b93091a124453a8a65095e106c31782e70d6e1eec3d1879d0c0a093c4fd4b9391c601ac0588b93095612c41f68a509727238c0358239135a08f44bb864b0b3a369c0b389fa966b0b9c5c2486f9c76397c30c86110aae18242f685eb0d0239740d080b910de2cd40358d830092142c73188fe90df21bc59ac035006e2ed459a84dd172521be05c86090c221a040d082231cba01ac6c185570c32184428580490c5215cc3048681053a1a5c34586991cc621bc48182e7062237cc34e4e63976a2d2c27b8b9e9cc3059c59f4e5f8c22155c304852f0bd60e0c33f4e3b9c762dea72ec6110c1219fc08186809c7f38fc5d84e3b9c762a3c72dc4a114fd39662448e5789822ec2729c1670d2e1a641808e529cab1bf43734e5382f22cfa728cd950881393e24286eb80961bac3af4e4980960fec72486e89c9b0dbc24283fb1c971d74724c7a10ea5391e2b185571b0601ac722c043044123e647a88f900d538ee30c85570d3218242948e3b0bda13b40eb82d89c8702cc0354d2f9a5e0c42720c7bd1c4e3852087c10300d50436087801f0219353e2d2864d1a9d38fe1fe84c09c7b12c45224e3b8c32184431d85290d0209cc2764e39835a0ac271bc2350b5e0872223c2b11c66125221fc43f0c1a111a71ac25904ae37726f0c6970b723782719c7350e821db2718c6970cba16c43654e2f8d260bc46f847598f461d62716c0b900d538ae3a087349c531c94713c7970f0136b634982f11b59389611281fe9c470d4c2844e218f6a1cac156c68f0d6217fc1564e1f9aaa1ea270ec69305c636b270dc0b9082201a41234e198d321a9430782c49b63133c6d84e178c9616743574e15868a13e2709c60f04ae10f4196802a9c23144c2e44e0f87fa0faa706c6eb0095382e20d84568dc71b8c3844e098b0217aa3c5c5970d5d15263c585489c0f16ac3644e058cbe1b22701c68d0c9a1aca36ec6dd0f5538063148dff8dc61ea434e4dfd8376159a6fdc69903760be42dc86d10c2e0b326fcc0a507d937de19b83ac9beb1a640dd82f90b720b1430b86d08ec71edc3b146b58d1e1ad26f9c7ab0f5a1cea6f8c64f0d6511ee20f84210055090e34c82fb0da109061218061048105ae0b5822088eb11ec30a84749bdf1694347864f05ea1ac26f6c5ad0acd37ae1cd8399005537a638d8de78d1e192c2ce86b089fb133c27e4de589a616cc1a986610a1d378e1c98dc29bc30be43654ddf8332064c276478989a6135c0ba476b8a9207f43c487ad0e291b7e36f876a8ecb1eb43b24ddd872e0e540154ddb804e042a6ecc07d0642033c0154dd785a616340f64dd5845a17226e9c77f0f75374626a84d70055373e32684b30d5d37361f983ec9b97041c084802a9b931eac3d687909b8f34b43c74dc58ae236cc2e487130f6e1e3a6e1c58f1b1137062cb8dbf8d1e1ac26dec4d10c7a16142764dbb827605ea6dcc0a503760bdc10e4db789a216246c4471b9b521ed2370c6e10e35369e34781ab1b4d1c5e38b877f8f461dfa6dac1af03f936ce0d5822703f934d669a85489b630d1427e4daf816a09126d3c2ed044a1adc6d381fc9a9f1a440d782f31a9e1ada6d6c24f05691abe34786ae9b5706bc11581fc9b531edc3d447198f2e1c626d3c7190f2e1ef26d2c1730b6a05da375c78d0dd5140618b83568417011c280820b02e90a2e01a8193026a057a140c2810c1e0a2a6d1c047032a081c0b94089806207740444da1818a030c3124d9f84a20b126cec0330c7218ec0714d9b8c2e188c2394d9988b211843124d97819e10bc2134d95806603fc03545058a0a0dec237450789a6141c2b34d93826a05726c8c63b0509363e024831d07260d526c6c4d109aa0cea6c5c195032607b26c4c699036a159a6c3c5b31b0b0e4c2b3446f808e11ba6c1c047032e01aa6c0c0c101b535fe17f85b9060535f606080ff01b511be0bb802906b111ae237846b0c4935ee1bb83cf081d35e6024837b00d535de0ee82469aeb1a641814d7389a61a5c32e86249ae309cc1544d6f818209dc06d4d6d9ad2022c6b5c58f03d935a601880888dfb1e9c37e400d808e00326b3c193008e04d40bb46e5840e001a006c177002a01aa003c047032a05e2000c00d000e000402583470dca1d263d287489acb02d40454d638d2a161431e86a49ac30e140354d5f8f521b8c3958799055a151430245378a6e14f430282ad1abb1e743d1872e9ab702fc0704d5980be124a6abc5bb07e135563db872a881b1a3c127864f056a35043584407880e018c2064d53869e00aa6a8c68f05e616940d786b51a9f35041584d39899a18c42ba8d389a9b09441444d4b825a08340954d4989a213aa39fc6e10e7d0cbe197802a9a8f05646a2c4d1066e13ca6a1c62d0af21a7269ec68f1a7a1b8c3d48d370e5a1b743dc86b30d6a17dc29a869c9a6f0abc2fd8d369a831ee469fc7ad0e5934f6347872b0f6a0abc2ff86b29a7709341564d398286138a69bc2b10a7a1a7269ac7ad0f1134ce18b83750c6e18e419e4d31844a169417683110d6234be39c8d2d8f6e1ed2695c63f0d5534a602f8065048d) (ReplayFast.packedGroup 6 0x97402d82a90c5a34ec40c8809103615cc6bac2eb176134ee316803305da310c14f8c4e9887213c42885731761225e48082e904960a7c26685a10ca6059c44b82970a221c9c27d87410f0530d661a805904ba016c154803305b6212c14f8c429a3706bc70e4c7f835e34ea61ac04d00b600540b9889500b20974154803709d6015c009801108de30d411f8d1b0cae16ac51085ed05f614440858c7f103220243bc87e49a37346c47a4c35809a016c00a8173006200d40da81f3186a195c51082fb05721f2c63fc7d10fbe0a7c0b38c7e986b013402d801502e621644118901053e059c61a48958a46196444a4c35806630d26b2c1cd0acd357629185a90bd9346e02b805b047e00d44118803044a050c64f4cfb8d3a36a47104cb7996e33ea689cd1b09ba344a3a7c7970e9d33d617682e7101532de26e8cf4996712bc3574c2d9bfe1caa5dac7b30e7e0c425d8c68d1bd21a725d6c45b0c491de60a18778964f050c5934ba984b618925cfce2915fd1de62ba84cd0c62092c14f84e104c21c863bc87970e412e1616f82c4969706b470e4b35806200d411a81b103dd2c9e31884cd0aea08940d584e1038e1ddc3d1870c8ea708943a94aff84960a7c14b4aed8ab617c2568c7190e612afe6ae86048e271edc3894a8982862c92536c17f168d2916102820d059928862d586ca93c700cc01a82df1859225e01a8037192632dc26e8cb2912b16a4285486f897a381a409cd550e711d4e0d581fc89d7134431b852909d511be2378031006e15841da887b0ea6237a3aec48908e51d4e01980370c361824251844510f21ba624e8896860b1a5c34c820d06091a2e3d086e9009511be51086091cbe21bc2988557102617c471d846f13c6148c288868b0c3a16f43a9867d148a01ac0808a6d0aae17c444a82350eb929f60258e55028929b63148573099a0a1c0a084e10d3a29663bb87a30f5d1d765b686970d320c041858b848ea72ea430486110d062eb41b783f90ea61e843ae8485090610a42248a5906b2009c57680ff01b929665cf845115fe03ec0358a45816a2afa510c6090c22397c43785310aae204c2f889e30a4616f41dc8a590d0629b41ad8a4501622882536cba9175a0dbc1dc861b0c221124241875d0f421d4c1fd8a6d148a11e405880fb00d529b61cf83570046359455f4a5997522964246806b01622b4452283c308be2ec252ccba907721a5c1ad8b9f077e395a524c45f08ce04c2515c75b0deb1e9437a4a0b9c4e1da24f1c5570ac2010c02483eb13c619f45058a4514551e6e3d6879b0c0929165d48b9f07822b42515c61b008a01243088479110e2eb42288b9e9417011457f49e3808a213457f89e305262db24f1c0471695204e4378e5f1416184430489e30d06179c2988813144336545764813975a2d7430d86110ac6155c0228043008e012457f8ad11696086c5cf847903f211444094a0b816e2afa502c49d1471278e33e85e713c521f624e887c93c72db41878b5c9393127424c8a2a8f031a5c3c089099212294c2568a76921312bc2588a428f031a5c396ca87148e12cc535446f90de148c2988e5f0d2e18442ab86090e5a17c43c0868311c611bc484806b091a124471f88569213184430486830d2e10042028e5910af2a1451b849714c911be30886090d06242434b869910ae01ac059846f0601215e24689c888df12ac30886090d06242430d85630ac2155c10d89e302ee00a4237885706ae11f408b8b1c88df10041f8806b091a11ba4f1c9090d2e35d24ecc0fd01e1272634b8991953a25f654284af14e925a61ac83f0921324245c247818f02242634b8699104323fc51282e314091c8e3d187228f0321bc39685230a62397c484878110420a9c44ac69905b22dea3c0c5570e5a17c420080b3009e21bc33e85230a62397c5c286970c3618442b185570d321e04181821b02ee00a41ab896908e622524b4c6970c361844092847909812426437867d0aae1cb42f885230a62397c2b18969104202dc0f88d7103dd208634b85630aae01ac6c180431212086c410496f8c621e763d1879d0c0925a62b1869900a20a9c07d878112d205dc09a82db03d91bc63d286f092d31a5c30d86110ac6155c34c821b04320c0c09380a508ee22565d888578d2e215c5448a59095a29f242bc8951c7a29b23c0c6970d321e02396c86f0a4614c42888e3b1cbe1a5c30886990c12179c5228683164e215c02f82a701f623fc39682350f030c045c2472d8d3223fc26c823f02c61cb43c048ff85ce0bac4f1472d970a083439647818d320b644be8a4913b11cb6266868b0c3618442b085570d32231447f872d0f012316325859d08f2231423b48ff8c9616741f683eb118b12ac1a186b71ba613e23c0c69905b22724524896e8e5b192c2ce88950d6e1ef43dc87970f5a1e043968e15141625a44f688b7835a36b244ac4b314a1215e29885230c2218243418b270bce1444266868b0c3615842ab88570472391c0358d7905c2083402288ff08f20fac2ce864b118a225445b48578a62148c30886090d062c9c34c80071042215c510899113c60bb472948578d2e1a641808b3490431a5c34c830111fe208442b82ed1cc12e4e7138730964f2c9c34b8699144a26dc1728aa31212394c5024b278d2e242434c84d9047208d40358985054e0b640b189df1493)) (q (ReplayFast.packedGroup 6 0x1bde3d086f68e4f1d0439347118e821c422a4c7970a911dde3cb87948e3f1e8c38f47738f461dda39bc7370ee51d1e39b87468ec31cdc3b047578e6e1d5a3b8c7710f0d1c1e3b887068e031dc438047438f4e1d0a3b7c7a50edd18163cf86048ddf1e64302404b8dde012a376c6ed00951b9e373804a856b1a4c15a42af8d260aba159c69305651ade34786b6892b1a4424a44e1899a1382271c4cd09c5276602289d884031a5c1004a218d2e288265ec3fd197922562c0889488df1a542374e37836238da703c6971c0d381634b8e049b77011c6dd420b832a082a6d2c0471b49022605a80889a571a546954ddf89a2377a280c0490a01375e0da8dd69b7316ec6dc4dcf8b46373a6cfc6991b3d364e0c98d929afb00cc6be4505833214126c0c0331b0105ce023817282eb011c0ba4177808e05da0bdc04702f50d66024835886bb01241ae435780920d5a1aac04906a90d6e024835a8d9b1a5c36646cb8d2e1b2a367c6970d9d1b2634b86c88da31a5c3684179808e05e20aec03502b90b3634c82cc8d4f1a54353408d80620232045c031011504fe26b813e8647135419140e18066038206ec03301b9036e01980da8157010c055450f89a6143a6adc0331ab503ce02280f281eb011407a40f7808a03da056c0430159029e02180a68153010c054408f8062023a06fc03301bd03c602280f081c700cc07144ed89a213b2278c4d109e11436269850c8a17134c285450989a614220adc03502b5058e01a816282bf00d40af4161806a058219dc03706750ce601b8338867f00dc19f433d806e0cf21a0c03706810b1634c82c4858f1a6416342c98d320b22165c6990595350e3468d4289df134427744f389a213ca355c6950d551aa634a86a88d4b1a5435246a38d2a1a8a509c68d14252ff601a8bfc89d715f42754b358b062cd26c6c0371b1934ce01b8d329ca7029c03b89b380f2159a4c0c29318dd25564c0822b045a25524c0c9b3044a2602723c35909aa0c7c3124e418c4a034471d4e3f8abe07040df86251c7b108c212802a9c77157c2ae807f1ba1328e675830f19a1324e14f87790286328c27b8c929c47167427d4e218c16184c33f4e018086011c10d4a138d221a4c5094dff8c6e13442768681033a33ea6f4c5750286071a6f0c65b0b5a134c2918e229a7734ec02484749b530c3c6794c4f989e0c3c6414d758cb618e4244868292d3008c1cd89689a77196c23a8477063e0d5a344c41d08851a1e34386070d1134c62128d13891a11e267dc67f0d02040c1544cbd8b5a32861c983ec985b123423a4bfd80a600740af4b858032006c08548958b5a0ff42f848758b5a10042f8486f8d1a30b23d5c4cf0b42194c3d547cf8ae618a43dac1af0f130bcc3c447ab82ce13ea3c4c5a50e571a3467d46e38dc61caa39ac60d08ba1a0a358c6290ae61a76346869c8793134c44a42018cae2882026c04d166a16bc46f868d006e13ac23787890f561ed443587fb035a0b9c427864f1b5a1cd43a087c11bce1ac447685a309a6148c32c850b1aba223c2f5850904020f2428347b591be1eac0268b350f1200dc27585730c521f3c3da883585d60b9c41f47b58d1a15cc314869d0f521edc3958035006e2ec465587b50a46344a3e7cb350d1a1a743d487b70e5600dc27582e117621ed426986590f9d1ed643787fd169621b23d5c8df009a2cd43c4846f0f56195c51082fd0fad1eae346803709d621d447a880310b215cc3148c2d16951e2602688df18ca32543c487ab0f69209e25388448f6b1ed43edc2eb10951ed60188bfc8f5700d4128863b00660a1c14e803709d60b8417b87db0d1a15cc314869d17621eac3d6873b0622088c6ae87de8f13237c026878918ca325401b84eb106615cc31487b50cb220d46ba88268f6b237c237804d0f12319464a81bb0d1a00dc27588330c5215cc34e87a90f6e1ed459a8ca1170a016402d860f104e0aa417586811bce148c41a4ca185c2379c41a84d30f9d325625088c698cb195c6f04c37994231941498c948e1f1e5c3874789809a097459a82df0f111f3e2d785230a16081c6ae47898066315a026c7cf009a016c3c484d3169220544258167119d30d61a28b988f9f237c01b84eb08de30d43e78c370d5a013400a805b19ea05cc1808895198232f42d2868d10de193c0b386b111da1ed42b98e00986f1f3c01b84eb009a005402d8173112a30dc17582ed101130de026805b002a05cc61b8cbd9032206c64bc5730c522ec261bc68d006600d461b883510a218ec1288c430c9e0a1c167829d1a621ff2621c033006a18ec6a64c37806621bc0b38c3690df213c3148c428f9f1f3c026805b002a05cc44a803709d6325c32b8e07144212ac17082ff10de12fc40a868d10ca222c45588b9035e106c1c78446992f013402d801502e600d401b8859104623d4480830110ea0ba426685a10ca6059c65e8c97035e137470e8b9309f51f3e026805b002a05cc44a8d3b0cae288417d87cb009a0bec2d5805b002a05cc44a803709d6015c01980350fa21f3c31d825105120b3c11f85ed0a221f7c3ed86290ae6133434685a10ca6059c27d8dff0ef51f3e17d87ce9a77013402d801502e6015c0198031006a2164411883b120218ec128816705120b3c11f8803044a2f9261ac8df006e13ac026801500b605cc44a8c3500b2) (ReplayFast.packedGroup 6 0x3ea611683109f4f0b9c0d682b49f4b144411185c89f470cdc2754fa18a22395a74fc6231f0e3a7c1654d478b1e351a7cfc61705053e7613e843e9f3712844d24f9984a2353414180ff01b93e5e0ac858903d91dd63ba87909f2b161c1d683b51a9202dc296852b00d53e4e0fa81f1029e06dc0154ee18c2a1a12767c5891d9d1c9e34c8ee085371e0c393829a9cff149c73f850e9f2314c4026806a9e93101c20880b307e13cb63388f4881d7009400f80eb1e593e3e07a8f8d819603243124f8b80da02bc6b4808b0152029c7c4c3930b763db2769c54b0ab20ec21dbced30a650ebe1db8551075d3e1e12b81bf0595085610a8f6c9b0b0cf419c85871b093e162a9856507653e0e012802102213e061c284110bb7176c2e885669eff09dc06f43ef8c8a13ca1f4c3e907dd3df62d886d093cb0bb417282e913c93dee1c2838300d2019c154863b0cfd3de605c84109eef02dc2074f759eb61042783c0651e0d003e073800f02d13dce0d08244994316dc6504f718c0e185422046cf8b720bf43674f6f8a9615641d94f6d8b1e3ba2693c5c51a4d3dae0348061081d3da678d80dd0c7636827b3c0b9081e3d9603482449ec715b47b0c62d0d393d7e2a8856503d93d762c686410d553d6e1d183a90acd3d6624986390cb2189221ac42f086a18927abc0cd00de0af40884f5589d20cf27a9c0cd0c493d4609c815e89cf09c406d427f833e00946d0827f09ce057a7a7c19302e53d3621b80dc9e9718dc2764f498cce18927a3c0c101b93d16037808a9e8701ec0854f418b12159c0e984ec815301b405780a8855b34b46aa82ac9e7f1a4c2fe85490e621ef415645fd8bfa180479ecdbf1e77350415a4f3980e202dc0454d539c7a3cb423980ef1aa53c4e6f58f129e6f06740ae4f3584960a7c1304f33860202941814f31895e29fa39dc73b0621296652c84de8bff17fc15a4c2f805e00b46174f2f80be35a25a2c5a5035e1caa3b8c36f17491c065cb8b4509ee2eaa182c0b1041a0c1469846ed8e021bb239bc6ed0ee2147237dc7370df53cb671e84769e57185c31184769e5303440154f27835e07fa6b7c3751add3c960ec815c9e4718fc31e833d07593c8610680b1047d3c7e34c82510c760b2c2af86249e3b06d478b8efe9e3704040714f19836a0b2278bc60f05953c5612c82ca9e2716cc2b34f1180de042a787c07502153c3632082d104a21a942a982ca8e771c2c39d4f0b83163832784c24d055d3c1e02f82449e0b06ec1664f038b4a26aa780c4270046042a71fce3f05893bfe2c682d30d493bf606380f29df70a7c12582989df316343524ef78c8e189277ac05f01b93bce2d9866106a61422270c1430c621382778c54705693bbe32086a49ddb18d43414eeb83620872774c1b10acd3b9e0a182609dcb16e417c86d09dc705641444ee184a238fc6cf4edf857a189276ecdeb0acd39963228e649db738fc1654ed98c8a3522745c6371d153b5e32b86cc9dab01b40154ed38cb2143a768c0f901e13b3e0ac84ec9d9b059c0fe4ecb899e194c3ce4ec983820b22763c5110a15351e3218d469d8b15940f84ec3849e0aba760c39309853afe0cb81789d7b10742204ebb865a10f275cc05f08213ade12882849d6b0ae40864eb383ca159a758c1591d5f16242794ead8b0e0cf2755c2d10d553aa62dd85669d4f06d41624ea584a21892751c1b51b3d3a860df8e9f838211ea74ec0711ad13a2e32c8e8a9cab148472a4e9b86360ce274cc65d0b621b2274bc5790d393a56010825a9d271444748c3430a113a2e29085090a1a152c2da8ddf1d1605ca747c71b0d393a3609c815a9d1704d42764e89862e0d52743c69d1c3e0aba742c5b10cba0de41c385089d07107421e4e81833205ca73fc13b02e539f66d0826b01b539ee193874700950cd62c383351a9139e63cd87b89cef06ec1104e618b0a398273ac075014d39ce31c848f0d0539c60d285329cdf068415447078dda1c1c0b44e6d843a087c0dc81769cd703fc06d4e6983760b1272ac5871ca9399e6d080da9b5336a46704e6582b20a0a731c6431a91398631e8d489bef161c6fb4e5f80ea02a272ec5b91cb3195c3644e058b72381272bc5870c86395619b8d489ca7162c3524e398b6e3812711c58b0d45385631a85850d45384e0cd81629be318d43404dc5834614ca6d9c6350d45369e0d782b49b2f195c6bbc5b70d910fa62ac83e89adf0c5c1ac4d359a6a1df2462c68f118935b612c8e129a6f047c08549e384ba278a223c693088d34c60218e5292d300644b44d13844e371229cc0311ad914de29c853698ff1a3469b4a458ca238523dbc5a51b4d1036178840c8f5b133c71147a781d634c239ac6150e691e9634c8a448f471a4c63f47a18cb6344a3cfc6931c711e662cd8db282d706e40b547978d1e37c23cac4591b2d1e3607f8d6e8f0f06746b8477b816a35da158c6930561137e26684de89f3133c27c4147805a051a0a2c02d02890c9e0178326865300bc19440e9807a03a2073c03d01cd024e01d8092812b00ec04a40978076025a0b4c03f02d10cae017832a829300b40a4434780820d1a1a4c04106911ace34786b289f7133c27d470b8f5a1c2a3bac7ad0ee91bbe3db86ee8eab1edc3bd47458f1a1d12382c78d0e091bfe3c686fe8e9b1e343aa47418f1a1d32381c7a10e05))) (q (q (ReplayFast.packedGroup 6 0xe0419e509d862e0dd419c509b874e102284cc37f0925425e32f84b9209942562a883f0a1273e34079509186f20d52847c0c701e9423603680af0115422e05482f7168d42260cf8d78a10f02fc07a508580de14e2841c63b04a23662840c013003601aa83fc13904b541f6008801900d541ce83980dca0f7368406e427984f209a43124efd82323bf283cc05f00c2099c154507786320cea83ac0db20e736746d050718cb619641ac506f80820c5473d506d84d2057a835ca3114fe1274547506981be09ac13d8624a0cf0c5c6b7835520cb16cc2855063819e0442830c2751af9417e03880730acd3bf62318efca0bb0f0c04a4f5587023d527f1c1931fc5416e1e08094a0b3046c73a505783be09027a6c0c11e99415631f86a69dfb03f477e5053815e35a2828c3cd07b2159a827c38308211d2e1b08315068e0c9c3a1874aa09b16dc368504b85ca1e8a7aec2fd02e50ab617381ad055938e625c8e389453193c175829f1a5e36fa4e4c2d51eb9215e42b84a7139212a451443e387ba0f8c2b34211840a08442b3504981fa118c0794f0b805a00f41b98f0a9ab3018c6ac414782fe04cc0a34741883a122431c8442800b1d047068005068d411e20784090b020ed203bc077040a02aa6b0c0b91ac12fce017836b1c192fc65f8830b17e5132e2c6860b09961aaa822c30b16dd40160f681f3016a022a57ec45115f92e2681d90049663010c0278221048929b65c48b8f06d22e92376c6ed14da2cc2053c0af00da029a821c035006207ca820c55f0c42134426b860b03e207b48039040969f2d7c1878b4ea0830a140af503f81f202fc06e46ed8316061458f41498dda052281ec02f005a2caa5c4c37106da2e2253ec13314f940ee00c804f0115409613b9016968f01b40554b37966e2d640c08b46966f063c0c28b3695c70de48124ad395c611445694a2b81d228ac24050398182038281bc6130c161a0281ac75f09093fbe07c8feea02f134426b9016a06702ac180812895f3010401e8af8a063007c06d502f8c26187c26984d508f211dc1e78356a05b02741f6502b89a6135c0bb502989a2135c0cf815ea04f067c0f74d8d89a2135419e8fe11b19409626984d508be0d62811cd3f05692e7e32982e90f56059c5cf5021847606942f65015823e0432803c033200d1d1e07f80e28657012c3a3832a9fff0df405b83a708212c663dc82af9a7e0aba545c4d109a601540298532919b402458c8ae900a23602265c2d305aa3ffc80a86d9099623348108a8b0c26187c26884d30c16232c34290031b8a0e0421e80e31549408626588cd03ba2a2a807d0030d0939e6173900e9517234433b90031cf22344801861f0c1611046c08a8b160d39e60718e7889bf10ac26f48d196d20c3c5ac48cd8c26182c28888d10d0a0b9c46688cb03c607748108b7f15160c3c0808ad6a043134426a837f067a124421b8e7995b22a2e1878a8a96ff2c8c26e8b6495172b5c6c08b0491972a9c7ec8aa4899719e433d88cb157a234417384ca91a313442698a17142a144c50c48cb8062078c0ee8b7f11a24084265c8cd11960a7426984cb14322744549824d0c62379c3dd89cf8e3e098a466c4d109a628544e68a8b1bce14663dc8d3f1e11132e2cb84cb09a6144c28c851b142e23344e7824d0c6238343af8e79162635f45724e798d1e120c242864d082a39e46df5021a0121f6458c811f18692dfe26884d305ce285c50a8a190a260c345ac48d196522d445c08b7f005a061c1b988cb1c1a1d7c242842920422b7c03380e29197134426988cb11a2144c46c502189a21354214842d067a2df280ec10300d6068480e501f82ce2cf280ec19d03dd406e2998cfaa03312cc49b4c358c2615542ae861f09a60114021804911a611f41f888ad186a223280bc19d02bd405630590138b1a1a8a808cb6b061e2d6a807c2eb13c1402e11a85ec9fff184c2aa8fff20161b4c36586c9023e2c6a806c1a50551402e16a861f09a2134c305858d11ce23ac54b8a910d461b6454d8513201219e433b9003201636040718b07087a0c3c1c08dc51609402e56c830f154a077456b500996322ba455e9007818240160378dd0a0071344269900180ce01942994fff928e0b4c369810d163530d62598c349ffb0e142f38ffb8172103a7fcc63d0d553b3e3228ece9fef12bc5074ff58dd612027f9c54b0aa608727f8c5891a913fbe05f80da9fdb191c7f4826b1ae93fae18b833c8e8b1d143af4fe988da11c43124fe7832e05da7f2c0bf01f203d27f1c13502b53f8631f8e229fbf02d46b44fdd84ae06fc1624e818a1e3a042844fdb89e6067c6a44fd9820236027ebc0b501720ec22f0c6650cde18922ebc5e10bae159a7eac64f1b7d3f462bf86d91b65058e0ce81629f6f0f246ae8fd1032a3eda7e9c6351dfd3f462d485230bd53f3e165811f060d3bde20e8ef69f9b0bec100c6d704013f2e24a86df0f7e373a2face8f0d5d17ce2fa854b0be529162678a449f9316dc25f82429f8f1ddc6ea4fc59d2e37246ea4fc3845a2d6a7e0c0fb01ed3efe3d887770b8d32ce3268cb29f7b16343554d8789a6361a6a2c6431a893eee1758dbe9f73144c2ca8dd49f6f02e411f4fb59b7e150c15a4fb3845a071a6eac5711ba93ec60cf81629f5f0e0419d4fad8b2e0b9c79f4fab8a421a12409c8130621) (ReplayFast.packedGroup 6 0x467e0378110a33b0cf41d7519b803e03728cccf530221465e38781c8a32b06b43cf822d1d8f1cc438791548f330b9466447178b361c643bb87991d8e375227dc1fd0e2e13ea8c9c7190eee07f42e48ec782ca3b1a409c1af0456204c15a513384a644ca8c8c5b10cba142a8c7c37f067144ce0d99132a31b0fb48c5c5510aca07ca8c4c035006207aa8c3c3ed071215228c2c3ef230a13b2771c0231dc546161c08338947b15bc2b58a3ca3070e4c1d94ee3804e044a625cf53022525363228ee28af715ec0e4491f929a08ac48f4c47988e10b4625518181fe3d1a8bfc1b504a20b3c1654ea3859e3a8a8bec38f09290cbe322832e9e0b0e941d5856685f30be4782517b87e61ddc2e651798cb611da8bbd05f011545d6802806f03e545ce0d18244a2af0a748ab5171816a023a8b7c54b0ab20eb28b6c37f0679432686482caa2d7166c2e451698a42459e32c850a9bb7008c6ed516585ee44ea8b1c04b0eae0fda8abc6590d0926d627684f106ea0c5c2c38338930726d48ab89828eeb02dc85f44e18ad6144c7dc877509c145861f983ae8eab1d543c7515f8346091a4dac22d044a26d27d8c5b502e204fc7d8850aa2bb3d4c085515b808a010c09851598172091a190c321084d455e115895693b3366c4ec847ca2ab15c40e45153875e0ecc01b8ddca2a31a4420b879aa29f08848a6c0b1048d0cbe2c38d491e96054c197514b89e63f6c0ad4df98b7637e28a4c2eb1fa9451e0dd82f7059945161c98581197a414c1d9514380de023279bc251228603046a68f370509450e1288f9902ba01940ce80dd050945062c185f08e4b0a5c0fe87190e493e7e3038f9ea27f16d410c8fa50a1544f628885c8a27706ec6cf5139813a0fa2079c0bf01e544de3278d2d1aaa36fc2a18e1ca107166c84151358b1e0ed2889c02b0092444a899c14f027d44c62c1912f836a07b2896c597045a28a2895c225225306ac6f45127835e1ac470f8e1ca24b1a743d48d5505ce193c70e854322313f4e3d485431fa5448e0d885830acd38461158e10a2430084012810aa23f00840d990049c3316340da8e18a23b06ac1138d43223737a4388c7110f6544667478dbe8f473d8470f87a2a223144c3d54f75816e3dd27c8c52f1f213e5631b8f949eb3134c7ac4f1389a63c4a6a9c4bb1aa53b6e34c8eda9c7f1a6471f48c5899e23126b6c6231ad9440e2b09110a1ab15b4881474586d61d12837c36120dd41a607f90689663014c59850418a9a4102002c041000939fe30b8e7e9e47162c7914f4189a23d02723c0491c8d43462b690d4a10715b48684ff78d32420a768cff7142103ae02c80ea8bfb02fc768453f8a7e17f2689c59b1a25444e2d891129fab165c7ea506786ea419a5c4c031171140862c19020a20302d4880507b81fa41ea878c19f21e143861bd90e0a1970b4486550b9872e42e2845c0af211541b60ce906c9e9b04047a64f7f81fe3dfa522c59f14893c761698f1c9e4b066c7924e558c6e39523d6c64b0f591e9e32d87a68f2b0c6c3ca478d80661e323bdc1a10ef5414e036905280ef02c403b4feb86ea3faa5a3c0af168d3df632e8f7c9d63191475851178b1634aa744c3751d1111be2a7846e8a030dd42804d93806a364a88ac5bb014a0882889c65d1d0144467a9807d0225443e1159108a21b08ac5da8f62a1bf095486f51039d1e3f5236ac6d514c615b4532856b14be385488186d314cd440e36a8a630ada29942b8896b139227142b58a5f1ff20b4c506824d0a6a14f41739105056a192c3268e2b14c2296c3e085211de6440a884c2e51026412a703c6571c0d3f4e6aa82b48dab442c31a8fd314ce1b542b486a29ddf0b5477751078a523b3a7e9cfd3141a441c17391089fa73f4c885d0b314b93f4e88586d91fa5442e4b5857914ca1b644b5857514be15e470a8a64a213441432789eea20f093c4f751058a6a14f479e510394821ad42588a5c821f068408751018336076412350ff8336056a83dc46901e909ee07f80e304f641ea857c339215e0cf287ec0b7011d43ee32184f0a1f30ddc1e7835a886710cc21d86249db3056c76c815ca1ef02c40558077136543d625d84749cbf047472f50f38aa20fb2878c4e902bd43be2c185eea1db02d485f50eb8ab615941f850ab820242ac06e50e98a96156c0f650e7816602aa6b0c1a31ac1439603e807b0acd438e03e839ca1c313fc1e88356a14702dc85150df84a600aa7a7c1351e9d43760598408a1b716b41c985810acd1d163a283269c0f1b5c7034ea58d323a9286cc5b905fa1b2a86bc25304aa37aa698c211016234c286ac22d1d2e434e6e485cca1a308ac2e4421f8c1a18543414217843e156c10b50cf8b3607fa866c6350d4d3fe62c28ff8a197367c32090c98aa61aaa863c7b91a7e3b0a85ad0b50759431671885329d5b3ab41d950c39ba234cc18b862504ae00aa860c4d509a20cf285fc06f1ad142f652e90bb894e2a1285cc085036e01fa85bc1af081942d62c78d69075d326e0a18c9aa167128424d8a64a1630d5483283589ea7033c7a94d458b0e3512857c58709d942b67ad808a990330ec0608c80a157006c0098101070601aa854c37900d5429e706875f0905429632c8508a1470e9c04541f58cda198c7c641eb83d6154c0fa46698cd21892850c63908811d163a28480a13f)) (q (ReplayFast.packedGroup 6 0x460295fc06f005548fe2d282ed0d6d3f4e882923f1fa61a7295ec12d00ea04c295dc63b006a00cc14352b987fe40b2144c63b050609ec144490b845a242a4dac65d0b621b344da850a9ad706d41678d6a9c3f1e7c70f86b0a56f180c24a52b586f60d5a959c1cf1fbd33762b283ac993f337426e8c9ea563163c1d64fc79f8e1ef2957c2ed0d6936b61758796996f1c6c35a45ff8d6a1acc2a185fe87bb15941ee8220994b06bc8d64729996e329237fc6ff0e512afe347824f157e36b2956c5970d694aae2898a44a5531ac43d48d55234935de25f8d76a3f7193c8fd51ed8b0247b24cfc5990b36267a953c7b10eee420a132c24b0e3e0992952c6d31c714a8e2db83e6a5430f9c94fc37906b14a7632d8684a5371224261529980ea044a94bc4bf252b195c3698d76a52712fc6cb478b8c9a1e2a948c6d91fc14a3e25f8e06a51b1b643514fbb8c9e3eea945c41d091211da886c29f221929f625e8e068e070f9c1f580a509891bde32b86d082ff05fc53e400f8dee1c0c00740f783ba43b2078c0f701e2196c7c6528985a649ba943c30d19e14a16046808f228645c400f805f01b63062941c0b5048d4a060ca8220a4ff0e4c93ec3fd075934d669a87aaa4f702348a181c1059549e600f805f01b549de2ea905e9c130ff42d68e089d5306ec7545275863a0e727cecd45066e3e725c9c5af036208d45c952738eee1cc25c9cb93043546be8d78b4aa487106c29b50218476408290ac621242947b634c91ec81d7014407551e58c9a490a8efc65f23c941b62c091de947b15b451e4e1985a6386209cc13920d9430e02490c2a4e316042f6526f8b1a34aa936d1f3016204c2917c24f245e346a204c383081147362a586a48d9b19748e646418c82388a364c6c91afe1b324dacf4f13692476177891ca4d716148e4451f8a3e13ba934c0a51aad499e69f8da6896b12d407452658e461512931c23521dd498618b833a9de334fc3b28ef0a4bf190c7f85257846a17ba805c5830b5e402a7d2c5970b8d3b762d68edc9f2f3b3c7d28f968c8f191c21e84410666495a778cef109291e1609a90f08dfb1bf43c2421782ca085a92ec5590769496e32086a69dd31a547745259860204ba92bc0d900d5495619284449ddf163477752498b764922929c5bb1dd549460d885af046a0862927ce2b0f821ccc36f841b095e1adc2a0c5410929493623b86610a01492e2d7821aa493029410d52478b76086a922cde71525490e2d184b30d6d47ee12782f123f531762158c5ca48315442ac85ec83b7072c0ed8566a16f169485b523fa20a4462689c1671a253ba62dd8ee8a47b156410d50d58b2e435291dc54b24753c3e08e8f0ea4773dbc1da837d081d48e6128828901823e6291bc34f064548d62cb85a3149d48ce0228043025148c60d6840ca04306748749020a45f059c3978723052d1bbe20b841514d5098e37782629d270e2c2e38e93078d48b6030809b1cd944fe0dc913e972742340f7471d9a362e4c3d542638e3a098a915c19902f11c9e32082d10e4d48a62dd91d0a44f43940884f3d85e616940d78f3ca44b02942dd8df90aca0872911ca45152946b61c791aca4431b2c36685b70985487e0528130a43b156c0f8521b8b0607ba3c4c1ad0af21e2249dc4af127548662b58548a42f01bc08952158c1613446c982828df70b9c69e44b58df612d2909c65f0c4948461568708a41f00dc0198c46a41b09b43124ecd835608947665201845a48020e1cd2d0e1103e60e1856681e703e4079520b86a619842d98e80a4130bb480c4edb8cc23b6a3b5c4cf0b42059c3b55207814a085a902c6410d45480e8ec8975240308944d551ff82ce13f26a0cd41234547f62d683fd0bdd18163478604a3f7441489251f9898231828fbc0a5197940662d28dbe9abf0ff46af91829f6b406449d473ba256089439d45458e5e1512302c53f0c0a1e7471585458f763ed229fc5450a7d47d6176898ea3e704c40968075015547c617689aca3df251c49e84b1126d47b62d78dfca3d715e488c51238b5e448a85dc429216642ea8f4c2e723cf0b944d751a788ee11d430d861f084a108c02491a6937309344dc4c4ba1ca312a7b2c0631ec9479625e86cca37746ec16651e3857e159a8a2c3fd2289478620a8536a34f469c2b351838b020ff48c151df87fa47761c983b0a3b717a41d851d9845a08ac4a951d782521b0c09551d585fa474e25f904ca3a343948cc51cfa3160ed28e6c5b10a113ba62c684cb1dd145ae115916a86830dfc1a051c58cbe16e48e251cb8456472a8e2c4bd2389472e2cd85cca39300dc01a84f2a38f16e48e2c2fd0da1470e027802aa38315e474b82250356465c3d851bf899e167c1c785489abf414c1f5457b835608942bd45378d1a0b8c12786550a6e357c34e51bd9aaa18028ddc1b505bd18062a28601056946de28891b6a27f05c489f51b9859a0b2412882dea36f0a743424ee18c1a3b828dac3710d1546ce4bd851312fd46c630786170d0946be70f8e96a35b169c2a44fa9808e012428747058aca07ba37cd1ad103105a60b487050df1243e4878225123937ce74b8df31f5146b62c484eea357161c27751a99b420382271c4e31e692ea601380291751469e0de81b90055469617281af05613c86790812aa3470b8c76144e38e42138a8d0c5470561) (q (ReplayFast.packedGroup 6 0xccc221c4d3152d0cce36d88eb0886051c28e817f0c3e157c268854d09aa182c38083330dd626142f4837d21820cec22083a7080a07bc6ca82a51afa0b7c58446eb86ca01042de851d02fe110c376814709a21354375833f073e239472446eb86ca0104214848511ca1baa4c2cba509ee2d0a199c97b0db6051c0bf855509a2153426a833300d2068419d85ef074e2ada199c4290db623ac0a3861f09a21354305833306760e7c4c284051ca126162de8e4d17290cce0a38333140923a65ce8bb28887110c80b827316f1110e0ce867b09ae13440ae90250996187c305844112f5051e0a3844304e6405a221c4d108862a4237ec36d06e62e2a221c1470dfa110c3c3c0ff21291bf6574851d163e23a437e84f709a605fc2a687870aaa06842f6898514d21b642538aa2930b05fc2a687870aaa06847e785ec91d315542a6817f0f0e06842f785ed00d2051c26984d50cf6110c1ac82751fde40ba28ec4d309ae3f9a221c51d11d2187c305851d0cf6110c4bdca67094e2a7237ecb8709ba2cb228ec14702fe15343c385550bda4be42f580b90342184c7bd84d11c42040c5c188f8828f05fc309860b203e19fc57487870b7a157c31084d10a9a1b6456e80ff204a1474154817d0342065c6be81ed059626145b88b25028e18b426e89ff12f646bc50f451d95ba40943c38ae90b7a05fc26984d704ba0a940bb86ed028f2dc45928b3b06da13740a386fd0a39407e3c3817f0aaa153433d901f070617aa80fc10315d21e1c0bf85550a9a134c26b84d50c1619ec2f585ed0d4a068405c8177210241f4026802b2152240c5cecb4909ee2e72574c17f176619ec5744e718ef2451a574c17f16ee187c305843d02fe2ba2474c6d90f0d209642d890302ce20923c3c4d709a21e1c0ce815d0996405c13986db16f1229e0d091588f0f23a47e788e91536229c26886db099646cc1168e71164a1e1c5b84e719b962b5c3bd8aa4914f39c480f817f114a229c804501f91d23f3e30f860b1f8719ec21e4e7182fe2ddc2148ae995d2372e13a874697072ecc5c884dd166523a60bf84d117662e44599878789ba2a423bcc10702123742370c55f0c423f3c180452f823e0b2a0bfc67909a6135c0d281770a2215542af84d10a9a1b8447388eb152227f4297817f0f06348c153902913aa1de44bc84cb046a07b40f7821b211a0b6c44a908a8f0715542af854d0472086c05985f082ff4c040d28a9b0cf205fc4bc82471f8505fe0d290030552097426984d11ce20d7c47488e50cf2135c0bb81c5169205fc5bc8787166514be4fe86e10cf2134c26b81a502ee15542af8219044202c43c180670a5e0aa41238ea3170628723c1c5550dc2157c26984d7034a05dc10c8221016227f42688a9111d6239c2888e7100d6494415389790ef22752370c6e1203d1d4e2af862109ae1354411898d104a0b8c4c98dcb05991b8626984d7034a05dc28882e10602134c54b89af13fa4c642d087ab02ce1e0c370875316760b3c4bc501f89a6135c0d28177152e26bc4fe82e9203d2e0e1718b82a633275454b89af173e27f298bc0b5262b41f46b452f789a2135c97b5313940a2a728e1c4d709aa015c8e1531182ba09cc0f8530f960a0c3c583530d80b6015c11f498589a2277c4c28b2496732ce427b8b66a61707bc16e5309964213745aa5307874e0cea982c4d309aa119c1ac4b1f963e13745a04bb5886e4bf2550cbb50d611c4674b8711225526165508143130928165028a86a113067c8449303870e0eda824c12320914c0626884d325ff018c0308532a56b134c26a92b4a367134426991b2a5fb0dfc86052fb8b8a2d6a97cc4d109ae075c97bc19b02b94bd634183871b894bce30984d109a6182c0cc92f18d064bbe1c38532a5db2d841878b50a5d70e0c20752e98aa6156c2f64e438706390a619c143186546ee8dd82c6a1e7152c87952e78b1214847a552e5844a08b440e52e3891219fa84ac2750551348e297853100d534862a59094982b30541e28d20982f349469183c1182d4b862db839307e1383e2d6804900860e4c70752df8b6219747d44e238c6a388a96ec5ad0aa20f2c2f552db86f20e0c1f352d99bf2194493452d78a464292844c03521114b5653984af150538960d58e24a5a7193c1758afea32f15e41769019044a06ac8cb87bca23f16240a8911ea5a30114024847c93b3185c4ec49b58c6e14844da52cf8116023c2c1905ea59b0c3467e50a9809242a23bec1670b3e1df4965cd3f1a3513f61918d7b07590a6e14d84fca593168417752c785e64b162d2872aa49f193492742638d22105c31982629e2f163416981b51e2e1aaa939c64d20313bc60b28e270b3d150e257841b249e3bc415a87b90a861ada917c41b22f919461bb83588b3f19442cf4415882a193430252198ca648ba8dec39b01420fc28d0c2e7095e193420d8495249e4682652c4cd243121be349869d0f621ea48de8ca4856721bc159504ba09649cc8b54f3b8c524492395c72b258a17ec79d52c59b7e17dc39552c385e23f52568c56d0d391db636f87bf0eda38ac2ffc2e70bfd0bbe1778d1b02ce2b440fe52c1833e05728c0c257037e0b3278ad05f01111dae0d582250ed536c619884448a8334b43b1841b095e1504659459f8b3e36c2732c0e120723c524a6c2cf22fe09444a68e651a8e) (ReplayFast.packedGroup 6 0x136e2aa855f147e08720b0c4cb02c2052406982e91201058614681470c42058450289bf066624920b0c4d7099613440b0828d09b6157c31080d305c20b340a4814710b6252c402891110061de242dc4d111ea0ccc4a444db8292051c2688a1f1296258a221c14901a60b840a3855f0c42134426b82c5143e258c1748993088605844a589be888715542af86210c16485414192f704310a3606982e3029324b426d80d305c215542af844309c60a344c6822110b6051c36d823512be4bdc48184d113fe051c310860b05060522481d2f70c42182c48186210f4b276c3d282dc925b136c06982e10aaa157c22184e3051a2634110885b09a227fc0a386210c16234411a895f25ee2ccc5bc814313760b7414389db0599136e22181470996136c1428b6b0f070c2c06944db89b6110c26580d305c215542af84e3051a263411090531579136e2698a0109a227fc0a386130c1614442898a030db21a02221c14701a6110c1858b4c88870c34069428d90b2216c06982e10abe18844f282cd0ef224b2142c5e50885034e06989fc82932a244dd40d38292034c14284db051a26bc47588d10a9a08d427187830c26182c0a386810d064be43108f910202240e14382de91a3051c41ec61309a2134c30592f50d01138e26984d7032a05da199c9dd008e0cca0a4c28d09b6034c0a489af028e188426984d70db608dc0bb88d109c60a7c41e89de89c70a340a489af028e138c5b048d1828e188495d8947066715542af82f71c8a27720a4c28501a64be426d828d028e184c31084d10c161b6c2f2868502920a1c5da833311a123de31491ae91a30a1406992f9051a13444d8830117022ca426e8b7c866708d416e414984460b6411a89b1136e262414f8aa081a7136c0a385550c3e157c31084d709aa255c7008903140a05244bf88f706060ccc10d809b0236027c090901111a200ac06886db1a46034c4ea4333828e0ccc4684a3fa0a62aba4efca05128e27763108e708293052447bc95713ba138e17b894682930a1426d8957120618840a38a0505b6275c4ef81490a22051c309860b147e40f20a4c621028e281416d89df13ae1444271861309a2182c0a48b4d03221a145da930916aa0db436d88f70b7a1cda51fcbb50d09281695d883a82930c3c0c7814702922b624efc1470c42182c4eb82868293184c28881470c161a145da814716ca0db426882db05ba275c0e28b2316fe23dc0a449dd828e4bb24ebc55f0aaa380430f862109a6135c26a8d6704fa086c10c8303013e048408d8f28920709742af855512ae38040a384d309ae275c7f78903043605dc0328d81053e2c1a481c9db161a084c48149db8066135c26a8075018200aa4ebc25d09b60a1456f8ad5130b0ae416d497f8aaa157c10c83331701255e14689ae9203255c26889b1028e135c0b0894b1311136e480828509b60b442658a1d12f213442698b4b0e622a5c3bb8a911f722a6a4adc54d0c161a8a480c54d0c164a32271c147206d136e26d84cb12f1136e26884cb028e135c0b084db1296134454844db89b6051c26584e30db22daa271c4d1028e275c4ad84d313b62774289822d16d22d34221d30122bd0cce26984d7033205da142c28d08862dbc199828512fe182c2a686a50996051c31084d109c6240414144e3937e256c4eb8b4b0db21cc44ee87771f710a160a38b5f050a136e14f89d48667051c5af84db053e051c142898905ee2492142c6210abe0b2c5af84e309a6182c95d8283050a1de46b3833289b7136c5788303022e2c2226dc97f028e2d7c2af862109a2153426984d70c160a4c59d81771ace06646c58283164a2ddc4ad89d713be26fc26d91ae92ff051c14f8b5e89c7011402384e292072c0c5778293160d240697b8b4e904b2d8459e829315e5110e26989011206051c31084d109ae182c5af8b6f053e276c14182851ace2cec1498af10bfa02fc08b8121169e3c9471d43338bfa138a146c4d309ae07dc0bd844306022cf40b3814716c20a7c4ed8333035e134454f829315e60a34310860b1b4e1cc438788251546132c4bf82250aea071c2bd8b51028228fc12082870db23f8481f482589a6135c0fb817b08860c0459e84d102ce2a7c8938332888720940b3844292970a7c0a18b22904b20940fb84d309ae05ec581482589a6135c0fb817b104a2cf415c8b3a904b07dc269882502ce24043bc894a91cb122478d4701a00e013c85f44e395e20a4c59d4333942e059c4c9417f80ce01a415441478666132c0a3817f0c261344269860b09c6018c034837f0cfe1b641238a97152225e454d8513045a2d62271c333028e00dc0bf8d8d09c61c0436c84d1119a1dc6548851315351c060a390c10e020cca271c14709a2132c19284d314022a7c4bf85750ee2276c318814309c51dc60a390c10e03134426a833b222e363430f860b04ea19ec220433386662a722f5c98517290cce0bf85550a9a0ccc38087710cf617aa3b8c14706660dfc97e851d02fe184c310861909a6182c36d84891c8e23a454b470189a213540a3833306fe0cec5da88eb006e05fc38086db15d51c062aa854d080a043c33d85ec866705fc71088eb02fe051c2aa84d10a9a134c26a86db06660dd42808feb06760ff42f781a10aba187c2a6860b0766110405a8d948dd71bac1b9837117411bae3b88baa8667))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac31e88729167213c31e885491530b4c3e24887859e310a401c88b096622aa3e3c5870c6e472231ec63d24d51f160d8858d20851f0e02380430aca156411047a586ea49823b0c10704b2451a3abc37707a6103a383c6950d320b6a37ec43108721892375d0b32179191e0ee82de8bd70b1408845e78062135c26a87a48a2b184c30f847906ee40ba221c64f049e150a1afc3850bcd05a618a834681cf05a4073421982fa063c0c8818b06be2d3201cc21900722ed42218ad7061e2b6433d8aea890b178c2074443843200e45da8aa5088603dc56e4443843200e45da8ad486bf157c268854d09ae2c84988901681ab02c4221404b8162397a01cc61f0c160864025837d2182110401c8aa71562418455789210bce0c3c556404b80722aec10c84d109aa153401c855d07660cec1ba838106be019c19f84291222012c55b8aa7156201046c0827d12c5012e10c84d109aa153401c855d07660cec1ba838106be01a4033833f08522444309860b00961a1426984d7204a05dc376404b8892012c26884d71c9e255c0af827d1561012e8438af88073086430f860b00721104860806300aa13447f588a911ea00dc8048ad515ca187c30584410dd6184c26884d30dfa42fc23c8af90996012c52d84a714f229ec4598515214d012e5698ae480730354454821911ea15542ae86470dfe3d1c37e900708520124401903b07d60e7c01c8acf12962494443403980921bac01c87570ec212145d08acd172e0f041fb40398aba155402483eb008e00e4375854d09a61c1c2f78b3700961f0c3e387c512be17aa383c4d109ae3c9407b86ed009600b4592464781aa086447a88a90c8e409446680e31fde10a43758706919b191c13a8b0889b7011426d46479152248206ac219115200dc30f84d109aa182c033806500a2017c860833b0c8e110406a8e6b12411c1e10c8037119a2c4c580870715dd22a626884d504320e0419d839f213e10a445488f509a625fc4c480490a0235bc80383b908922c444c6c36f07ee392c240498992fe134426a821907020cec1cf909f085223d44c68b95131206940d18b67061e2d5a4c6c97f09a2135410c838106760e7c84f8429115223d4309861f131a262458886fd200e11e457d84511159263602981a50346401c987498989a2134c29985bd1c9925fe26884d504320e0419d88a911ea25fc8038b1292ff2e8402180491516383c5668b97078222324b1c957157a2aec555818b1fe9257e2e28ac507822d5a4abc02d1555252e5d58afd1735252630f860b088124ce0878680925b134c021804715962b3c56184f711a524965d283c117352486309860b0d09179e26884d30bce3712488c61f09a21354305833f06760dfc220490397664bec5d34901948e128452848f589a213541be930691a312844cb485b90b62e8c1e08b988dfb011406386fc9153187c26884d50c16110484f4877944e127c523485b87860f145ca480586de120a401c6130c3e011402484788f4b010c76a47838bd23de2383cf0b206908665c882190e0e1b4c36b87a50cee1e0c5c747a58c3e182c21e90b289b702fc6e8428d89420a32151d19b1ad1086610c8b90851b127c51b421984321c1c146855d0c3e153430586d90942127c859843d091228dc93e84c084332e4436d84cb0f4a2d5412081f705462d9410c84da8547068415182468f4b2b8430f860b061e2dc45b28fc31b951e0e38384d109a6128454a8a8f0a262a623a9c0bf2091048e09184788e0f2b8438384cb161e1c0455a470791762b842ae854d150a12a451783b5200e2c3a146cb0f0aba187c5c68ae10c26155406086ff156a401c037804500922e14968811115ee0fc4121828d121222a237fc04313b5194626984d50ca11bf626b84d500624afa26dc4e31681110e1069058854702d455a428d8892134c26a844f08a62e2c94f8b86828b0a8c37f814484330a3410c818309a2135c2218f251569110e01f8b2b207a04cc383428d95c20a4c1478af716fa17f408b8b0e8433060c26884d306be2e441468af7052608641468af706be2e3c5368367017217a45c3840f07720f4c5648097001e1bca146c4d109a60d7c1468219171d0a361af86fd06ce4c145c3428583ba090210cc1a30bca14ca0b0c22109c608720a4d04516bd051e309860b25e61a02069c94701a60524142821902c2051c17189bf053e0b6c5af4285850a034c1708753043205840a481470abe1884268854d09a60b14199885b00ba00dc01a803110760b7c14f8b3503de2dfc6e28b68850b052417480d28433052406982e90432034c1708753124108660b080d305c215542af84d3050a359c10c92f7046a1b6c4684285828e188495d81610292034c17085550abe135c26a860b050e0a3475182e3050a21dc221821d013e00ac06b897a8887134450f8161144a18a42b984d3142e088c11a8a230a2616542e48dc915a10a360a386210c160a1c141816101a60b842aa855f051a011c271821d13b60b3416e428d828e188430582870506058406982e10aaa157c10c822100861e92142c2e3126505860b0814901a60a1414783091692138c5ad428582c2051c5b541618996052406982e1028e188426884d3051a110c0b092bb05a2285c50f82e91266264c3c1828525f2275a142c55f09a6136c2718285222a2da459c850116fd) (ReplayFast.packedGroup 6 0x44dc2cb85a30b3a1e3c45b89d7111e23c447686d90a4619646f084930cfd105612f89930832094441a84df0832092412f82510ee618f40068993082a212c32792311b7e21ac3dc84cd22a2218220ac24904be09443b9800d1326165c2d1859d0fee1054302884710a6210c6f088508fef094443887f710d918164c9864f0b2e092412f82510ee6003430284170ff6264c2ce88be8ff723043fbc6170c761b642bf8523118e37c23b9c773001a264c42a887311fe48c420a85970b46167445a89051126378447e441989be1dcc20c88de8a7f0bac1168d2f229112d601a80370b0e13ca20cc993001a097c95d829d1096106447a87f7094a217220cc2eb0c9e06b429f92311696093c55f85a30e5e38ac20a8419082e1c8c3e08299096a1e5a3fbc99305d6219429f89930c9e00340188037035a48c455f85970b46105c460906d11111dce3b9857904be18ec00684291326004c00b88490c9e0bac8d790d523d62ec443088c10b4622fc34c82511112134c32c86251bc2109a3b9c4990019137e00684df1002151624c87f689bf097c47a87ed0fd61fdc127800d0c7a1fec317899305d6193c20b8604885734bc35a425f936215144d8825f132610ac3f487ff1ec61ea469691490fd510ae492825f0ae600343178993006200d401b81b109be10ac2c783af0d3a07bc1f987b104461ddc3b985970b991dce00684991181137e12f84a3001910ae4c9842b11023d8c3d48d2d09bd151659a87f889bf452442044d98b2e1722215c00d093220ba12fc83113622774492825f120a2154006862f099a264c32782eb04963704130c7b922a2230a12fc00d006600dc12f82610b1a36cc33b8679188e0a7c425426184be26c44ee87ff13620034492862f099a264c3478059006600dc02d82a90fd6193c175824b053e370490787bb0cee31743ce425f8c6a1a5412f86590b6a134c4d8800d08520164009801500b6017428482a90d0a124c22d862504b622a43fc425f9362277449284d900b6017429988cf106226fc4c9864b1362277400689250c5e097c48288730ad6144c173824d0c0a15143b984de84bf264c2ce864b13620034492862f099a0164018803500b60aa412f85130ffe214c0d8858d04c207ba12fc00d13261a3c0198035006e30c462d8c4d08560a7c12f879d107e0b9c2a249bf9362277449280590066016c15582a913c622a44df89df0fd5278e019890510aa277e289829f1899277659a8fd1100126c649288311362050c0e28033006a30cc36c89e2936320c4492814313620164019803500b60aa4429829f185526c60e28057006600d402d85bd045a091c6144925801a264c01a8037124a20cc31e84eb0c6e13c44488839106e14443f4862b0b2e3f12492c993006200d449289df0ff626c40d8859713ba23cc2c681ef044628a442749dd932627747b149df801a00d401b863d0c6e13cc2c388910fde128c400492593262494464863d116e44b442a49d7932600d401b863d0c6e13c445b85111145249601a80371a861ec43bb892513be18dc279858713ad277e492899311e244b442749d78d3607140068993006a00dc2c8863709e2128c28888a31101249601b84eb13be213a451c5971ba9224601a80371249003600688a313ae224431e88c893af00d442788b31a8a210424e88489123228c0068891116e275c46449df93260bac2bc8d430c5a1ebc5d8872311da4b4c0b283c893af00dc01a8d4509d622044dbc49d118122de01b88f309d62412448c639006a00dc44888b711e63abc40048b7916e2322448c993006a00dc448851121f6232245bc639006e00d46a284f30b121fbc24e87f6914700344c98035006e211444e84eb0c6e228427884f30a2216243f988918b2e37546e39148910b1964291867e801b003444c88850d62237a442c8b9136e127c43d47df822204a2130c2231451003613088990f5234b44258993001a12ac6d6400d8f5234b401b80330e82212c00689930c9e016400980f511221f5c01b80330e82016400980f50fbe2212448c9930c9e00dc3d48d2d006a1e5c35782910b2e235c63d8c670a46137463e4885806e00cc3a08993243e200a3efc03700661d044c982e10ffa1aca130c88504c100364c9805900ae016c02e800d0ffa264c32786af1c2e1f7c2d188908ffb1ff445547df9326193c71786b31c2e1f7c170886d03764452442c84b110a00dc0198741115522164c9864f0f5234b43fe82eb0d651ff625788b88fab1ffc1e487fc84c31ea46968993108a193c13087f3166a22841758dc084c31ea413086310c52275c45142619326193c3d48d5504c2275c45188b710be0bac8f58aa10faa168c1118db91109275e6aa8b4b105a217c4eb8c4284c31ebc38f8143049609824eec7a91a5a452442749b193621fea4edca2910a9275e41682d110bd26fe43888a90ffd26ee01a80370c8615f427949b780ae00c401b805d1fc2162c1d786d9122324441da49939326239a4b7c4cd12dd26c659a88f09327195c3eb82fd21b2475410086d311be264c45c49978ad215cc2b691c911e1264e02b805d081e00c401b849d075e21ea4c4c033006e18ec4af92ba92ff00cc01b89638c0e1854222495f8c4611124abc62b23c1252e36986ea918f099c35248a5914a126c46349258c6e3aba488c393081d23d61688c42919b)) (q (ReplayFast.packedGroup 6 0x1ffa317c013006200d40f5800d0fca0bbc206c22b19a10bbe36984b4802712d400986d305dd004e00982d110c90bbe00982d1096a003400a801700ba0bbc2d8865d1d3238c43da8e8085df0bbc31e805b00ba18ba177c013001a0b54986863b096a1fbc20686570d020a741778853103a23ec28fc2e324310bbe0068815096a1fbc467801305aa147c25a800d261a10342cd87f705de212a3fbc00d25ca08ac3f247ef801a005402d87db82e646423e2c6a30b1a0b5a3dac2ff1aee12f41aa4711835e4b22009c0130fae12d432b86d30c6a18f402d805d05f60804718901a8c4f18c47734013896a195c36986350c7a003402d805d19f6004c17f82012189004e25a86d30cae18d402d805905521a0c67d80150026096c31e805d2526189c317cfd10a65189e25a86570da618d434a800d002a005c02e84d30b623a647408d9906a9147e00681af035a1f9225ac1fd11cd10362bf85ab0bd907f628f81fd035e1694206884a83fb147c3da822b05da003402b805b03fa091438885a5096a1ab401a80370c5e23d431388cd0fda0c0441f8c9d19a637bc26e8fc68c5f147c3da822b001a015c02d81fd048a1c442d280350f8a46246eb862f0fdd1f163e2851f0f6a08ac2d287e914521faa3e2c7b50a3e08ac006805700b607f4122803117ce147c3da822b05da003402b805b03fa091425a87ef0f8a1f6c46647ef8a3e1ed411582ed001a015c02d81fd048a20a43edc03300622f1415c8c188f8b1ed428f822b001a015c02d81fd048a00c401a814317bd1ed60fe88d68e2312d40fe89050a3e08ac38881fd001a015c019805b048a31023c4c035006e4724278856922791c460fe86ad0db51a961268f3c83fb12d428f82ed0d4a06ac2d282250e2248243de871903fa1e240e2800d261a00cc36c8c408f1305941e488fd02ce2152388c4b50c9e2154325864f0d4a0714006857f0db23edc42845358afe18d429a46a58a3e169425a8fd11002160c35281af081a2152352c51f0b4a12d4018803510e606d444381ef1072088c4ed462f945220fa313c00d00ae016c16a8245231114d636c86a48a1300d401b91aa89df163c0188035006e473a25ac509001a12d42538810896b12d4277856d0c4e14d441f46278c4e13ba25ac5090c5e12d427785bd0dd21c443da87eb0c4f08ac3c444b58c4e18ac31484b511391ed62778711044e06ac317856d0b2e00c401b878905da3a5c86891eb17621ec41f9864910a23b4c8c947898c5e13bc2b68597006200dc6f787bd0eee45842e6471189de16f431786e90a12165c006881110121f94315864f05d647aa374c00d00ae00c401a805b0b1e06d412281ee8c5f18bc28484a30dd118be28484a710f1181625188108a6b0bcc3c445098a12127445c450990f600cc01b85090e821ff2284c03700620ebc1f984ef0ada00cc3a085351f4a1444284453589de1e3c696878b1155142601b805709de16f4018805d075e103c1c983b50a9600d46a2897f0a6a232428988cf0a1235ec5f1453589de16f434d86ad00ae232428984dd119e14246bd80370db6347a277c4a9094e003430285350e221064277880d10561fbc1768879137621fc2b9800d101a169401880350f4621740da81ef044628a442044ef8fb613ba28fc00d102913be20c800d006a00dc31785730f6a204444e84ef0a3e144444f8de70f7a389c3d588448f6b26ec464462f906218b43da8e8f0c5d1ed6018803720da00cc326864b0f6a1d0444c47b5802e01741aa88af0ee716a496b47118a6a129c0198035006e228444088371a8a23c42b987730e2219343a088b08ee7003440e82f510a51c46316800d103a169488c45358c0a003401a80370e2210641f78535101a21fc3f782ed0c5215cc3b982cf168a217229ac035006e10641f7869b00621fe429a91892316476c0264535859e1ed429e85350ae621ac206884e8f6b003443287f7035e20523c4c1af25891c46302800d00ae016c44087ff048a129c45080351a8a23c4314863b132e003440e8d6b0f6a21c2302c4a7001a00d438887c5114220744408d4511e218a43c4887104a24aec11282ed0c091f163e289bb001a1fec12892bb053a200c406887f044a0bb455048038b021a6c0198037009a19ec21f47fb90ca15e40d687f7a58e00340188037101a33d4836872b0b46203a3e2c63b10f212d444e8629001a204411282ed0f122a8442f829d04a24aea388c4a7001a1f143888811105a16941128a2910891c4641889bb001a18b438888191d2e050c3d7871f1e6a2022388c62d13761fdc388887e8fef16940198031006e41b46a187a91a5a1d0440192ae8f8b129c0068035114220744408837035635146a18225223623c2317c00d006200dc80c8dbf101a168c836880e8a3f00d401b851e883316042c187ee882b00dc27583c911d9098647887c71101097e2c0804c801b00344c9803704be105459a8eb1110e10643e28855120a23cc439864f22921334317824f04c11f1612f8415110e2cd431d800d132618ac4cb87c510e2449442947c59326003421484df0f5234b48a488268ee700cc01a91890502088c302c29d1541137e3158ad08833105412f82d50f89105626f825f001a264c20a862f0c5622cc20c88cd11ea094445b92bb053a14fa20cc25f132622cc175863b001a10a402c805d2462) (ReplayFast.packedGroup 6 0x2cc22bec63b1f3115de1858cea8a8b18d43554509917613ac24d889a89d7107427544f7883a122485044f18a9615441f544ef85a23fe2275c049008a122425ac65b08f110667c583ea87cb08d482943df87ca0f7c2b3441585ba0b7c15e82878c760a1a205c3b507660df4059840e87df040437e8f6886530c541b08328878f107432d875c871702942dd82f71ced0dc600685bb0cc20d4c2879269237a05c46f58e3d01de11f2177c3830f050ad61b483711a39098608084311ed1097e2cc87770e9e0fd474941fd871616641e341fb80ea25a20dec421021505d632d863925c5028e006861d1c6a37f202ec023004e044202dc63b059e0a0a02cc30f250d015e2c781b7010a07ba01bc947124e0bc44974035837a028c03f403387ea282200bc2d11a990056006806b021e068c3404013801a02e46b08932802315f42948f4a801b004400b863b001a00d401b80131016202400a881907de13c4758857d00ae1f9440e8b4b0a421cc440d87770b2a1e2200ac011001a004c4058809049e005420c8573006318a4743401580220034009880b05c62022009c015002200c43f684b5002600ca00ac033096a004c01985bd006212d4008800d002a016c1008e0702e61fac17f84bd097e1f543fa877d0fe100ce20c8017006e00cc02c822b00ae214c758912711e101661728419035e005c31d899700b21ac434e85fb0c56369c3988d550eee1ce4188829d1312228444e859b0f1100ce00888648063004401882e505d220fa018c031001a07149868225083212d4008801500b600cc4358629154205cc41f817510e2166c7e28511232201720bac05b001a00540b984b50022080436b8e0705fe04944c08cb0806700c40d582250832003400a805b0066016435888f102e6213c388841480b3005c3d487b31aaa1cfc15a831104920a7495d4033835610642bc8017006637cc34e829d0f524aec6aa8249056900ce0188419002e17ec31586291026227414e8988806300cc1728030806700d401b80170c760fbc2be81ab044a10642bc801110e2166c3c487910e160722018c035006e005c1f7857d083200c401991af10a500ce01a8037002e18ec278851107de15f42fd8da70e62148471388530f5623ea018c035006e005c31d84f10a22089420c859b0f123f143c885fb24cd004620c81fd192a005c31d8033006a3534167801100620bec1008057801a4b943fb87fe8063005c31d8033006a35341678011001a1f2c11287c880231f5c00b863b006600d46a682cf05f6004402b800d0cae3f24055805b002a05cc986803117ca2fa45db81fb1029013632b8fc88027160c00986d70099005e009800d002a016c02c84b5002e05d4288825f120a220c28488f30a261f6c47e425f802e21ec12f87f9001a20540ba85110a1220c4130911d1191098612f81750a221424006805700b601641228831002600d447892e505be326a0bac059002e20c40ba82ef1102097c3ff8b2704c10bbe0ba80171062004c177888304be200459387c711e5097e006805700b6016412280130dd2097a177d2a71ec505d60068059002e0bbc4188013103e2074407880d0c5a16647e287e50dd20b6c277405d90da144c435401785de222c2a2800d00b220742cc88310026207c31683f5002e43443f24017801a01642a2881d07ea1664009881f0aee0e2c02b805d05de0e7c20584b51062005401a805b002e12ac31786050f621d3c3bb83c70b8e0d0c28884eb0d9a05d440d84f7193118be019803718b1005e25a8017001a01642a2881d07ea1664009881f0aee20c400a805b0c0a1ec43bb85c70a221f6a302c5771ec113ae0068035006e144426e86f8802f003402c8545103a0fd402b805d05de0e7c2058031002e0d5c30284eb078a3012275c00d00b2151440e83f500ae0174177839f0816004405584ea8c0b00c460145458a8a016400989b71209151602b805d00b20bbc1cf840b07ea016400680570066016c122822b187d13ae0188bba8947089c89442ef896a003425182ef04562052251c0590cae128c17091d30fc1128e02c865700262414006881d05de20c497287ff112223c42b987a310e23f243f042ef85de106600988de85df20c432b82ef0ada3d8c3d9873f08320c4414f87d10b6e003425f824310121e8c41f44198cae0b848e987d685df235c02cc01300b220e4006880703fa20ec01b84eb0dae20cc02686290b0647043f4425f85b6462202cc01303fa003401b84eb00b2241c40f88f30dae18c40268583100244ac0a1870d0e3e3cd442a405983fa0164452803709d6097c44e84991179097e12f800d0c0a004c36b804d0b060bbc2a287f285df18b4895814309461c3438f8f351089097e00986d7009a1604316803709d6003420c880d10fe44ac0a1870d0e3e3cd400981fd10b2210436b825e80b300dc01987410c7213ac0fe800d00b2015c00a801700b601740b982a907920d64177862f10b2225c47c462f80b6004c36b8657009a33ec2c1851100b6003400a8173006e13ac2de862f164e10545cf884e8c5f016c006801502e61fac5cf87d485df016c006801502e60f2401b84eb002607f401a88231032202440d86d7192601342c187e48027003402b805b002618f41224013801a18bc31e92e505de004c668463d802614d2317c013006200d40f5862f0a6a))) (q (q (ReplayFast.packedGroup 6 0xdf457084bf1eba419c7a449db93b611e2578c0fb02ea03d2577c0750236044a575cb5d16b6189246bc04311ad2ba6023806a91ef24344a2892f127e23dc4934ae18db6195c8e94adf8cf6289256cc19b03420a02569c63b054a1a12567c7fb1aad05360a68286959b330c1858cd6959711ec22280d113012b2621a83b493bb27743794ac5a09e20d4970840e9587010c057806a957f30e41858c3c92a308b4115895095770e0418b87a50a420d5a488c91108212ad62a7856107652966358862914b1253e116822b129d2ac61118ca2955f16d47d448ab8b7a22ac4ca4aa38d2e03d435e8f8c953f047494c4a8b8076303a544c13f08f50c7e7448355063e111253dd1c7015529e611689728fcf08b411587e694d3135c2a686211db20a1a51fc69703eb07d407a4a3380a60572512c7ed0db6195c342849109ee1a5c8494a23816e1042510c0fd01e9287e18b802a940b160493f4a038b1218dc6a448b191622752500c02f1cf527fe34b85570a9e1a5436d86770bdd279613783ee93c718ec138862493bf45c46b4858720bd27760c891b493b7046423949d99d9200aa0fcc9f905ea26aa005c1f90015275e1688d7e937f27ac4dd829f138526ee5268a091332147c4f549b7980e0e8460049b1982e0f0c1df8c12933f04fc404499b84e633ea4cbcf070925264e7a7906493131b4c77746e3835a2d2c37186e893030cb4015497fa39a1b2a4a6c37d082124ee19987d492671fe46e1492589a216242b340a38c42028a395c1ad0e55242631d920c920f03047884839808620e2482c19b03ae091a09ec13d0c4923fe18b8375009245a48388d6f083a1224049813d101923f60e988fb826e056a47cc60f0c4610f21e0c55d0aaa0faa000c3c10002416a242c0b706fa426a1c2c385090923d609a820b008e0e042748d9303b61fe483b48f38c763aaa478c76d23411c0e2dd8702918716ec46148c9804223220bbc13b02ed223e723888f06b122d645a897091db268c25789a491cf04a409680a50981237e24f8a8091af02c403548b99ea622e2457c8af128d233e244841d0cb63fbc83a928b08f212ec95a48cd872616cc1f548c9803e096a463c51314652316023819900d5230e0528e6c9183196434148bf9c262f8245ecf530c4a22e674a8110916f166c2cc8595133522d6257896c916715442a5804300920fc2458c9cb095e271a457c93b127922ae4d583f513311c861fa89668c4f189c3908d389153196c94548a5943200ce0198a069143320c64685c51921227e0528ff2913b27ac1788a52913327dc1788a96912f4b6c39648939122479c50e4891a3ea0bcc178898a852f193c14b472d92121cb2447c0270052096a39bd07d21020442034c06900ca124a1b3c3670e6d222e31d825105a24322444cd412291221e312843d064a00e2441c6350da6394a440d0c7258521fe02f82a8858f096408382c690f716848ff419782e6065c0cc868090f3377c0b948738cae288471892f10d0121c60338eb890df067c0d2828690db3ac4548451985ce14646df486b87020c6c19e4865834206740f548618506094c0b9485f816e074c26dd05f21590a361468a2f073e12a426d40e785963e1c31082591065024e26886370c49003e2c48f4a8017060400786f30126002400580e690bb040421b909890a304b4799812a8533193c32d84891aea10740ba829d0a220a6407288c486ef0ddc1e990dc857718ec340423f85a61a642d6839307fa382444a81a3047e018c0588fd710a232f41f58d8d21b60aec2354859835a165c116921122a92156172886e90a706bc2cd822b0ada464c39887b11b4e17ec5684401880240b2281c5031acd21461c98fd70162213e6b783ea90970e541914849811a023c00f8ef4908f198c3f048458cae1a0a421c19d0551204e172881290830bac8f2483f948a374c6e7459f85ea167a41dc589036a0b3c8bf8159129a45d226dc28d1509003600684da907300347214333801a0cca3bcc00d0ef120de0068d22906b00348544833801a3b72418c00d1db51c9e0068726905f00348d3432f801a0cba416c00d222520ae00690d69053003486f410f801a043a413c00d2185208e0068d60903f0034804481d801a407240dc00d1f2520660068ea0902b003474f4811801a3e52407c00d1e2520360068d529017003471f4809801a38f2403c00d1c81200e0068e3a900300346ec47ff801a38d23fec00d1ad91fee0068dea8ff300346ee447b801a11ea3fbc00d1ba11fd60068d828fe700346bc402b801a00aa035c00d00d51fc600685831f251fbe5f683a117d5167e0b3859e8fdb187c92a80388fd71a5c909479b801a187412c8257036a3b722cfc59f1ba64792318c4cd0c62092c3cd47e9996e2b423f2c00d070638b23f0c1011ed1150e32685428fb7188c4ec47d78b062e4a39fc5ad0e7d1c362b5870c86e312ec1b842618c3609820fec3f503f91f5634c8ea88fa315cc79d47cb87264ae21eec5bb07b905a61b0816880b7094402d4035873600d200bc63b002d1f2621192368f8f165c4cf47b58c763ada3c4c63b1d490a0e31d82828f0718ec79b475da1ca34da3a0c55924751cfe1c98d5e8e3f06e47d8470d8b2a3842385d0c11b091bf631d92388df31a448d646e98ae23eca322c645230918f62ae91028c5f00bc8374605808e) (ReplayFast.packedGroup 6 0x130c35c8621200e0a0c5c746b98cc61a5c83a8da120be28fc75187de863b19dc33186d300021b0c35f802d059216fc18e468b9256144c494431d8002130c33b867b0cc61b4c36186bf005a0b248c584370b7a123c7fd84910c721a5c83a83ef1b4228fc75182530d16464418e855300ee2dac094468b832a2b841198860863b1afc36185bd0c0a130c1d7835b1672138c34591d7013e0c72345c3af153e088418ec31d149600cc45582e50e51138e0ca8176859310dc2de848f1ff61244214869703ae07340ee89e50c0a1884571803f01ae072c27186ed15f20ebc55c41cb9dfa1d4c401403f9b02001a016c0010d7e1b0c2de848f1ff61b4c24886630cf618e434b8b27005a00fc0cd81db2202072c30282c9086a41dc18c8f510a370e5c41442c992be11141d78d91083e0e74010815e807f1afc36185bd0d2e2f0c59380b5039e078482f8ae10c0a159c80283a512be2a24222402d964e123c7fd863903ae077c0e681dd0ace1814016803b886a41dc18c87ff072e2d62016c95f088a0ebc143841f21c6001e8dd82da80031244331848f0cee18e4003802d086210dc01f9087086e16f47fd86970336139c88088d72056135401c8a6d075e00ec1aa802f16ea292c5fc851b0d16000201fd087007e1b042de8ffb0da6198c33d8677059202d40e781e10d7218842ae828320622e1a35cc6630d821a5c83a83ef1b42417c2b3878904a6022c08887f913661f62164c2c90b7f15342af81f28593462c2de8ffb075e0b8484382230d2e41d41f78da10f12094c1248da323220d6c19182c90aa61ae43728a4b00662fe428985bf11a620a403f8091041a22ac38ac1af1e4e408c38a46e58b7a3fec18e46b984a6368c8c88a1304920ebc51e82e10446043417e88b7063a22ac525803317f206bc26685131b4e1cc438c85491e4e0ef4526431d875e2cf483542c98ace489c0d8807702560bfa01fc5bd1ff61b4c331867b0d2e1bdc2a585590aaa16e41d6907524da3a8c54588ab149600cc9548944805b19ec31c8491164e0b2455186c1091e0c7c00386630cee10a434b8bc3016a07640e781e120be2b842b3808b007e0e944af8445027e11ec0298b79109a321c61b808b073e31540c5802c859316f437b85b91ece15642ad854b0cee18e4247831f0d9a2c9c00386d30cf60c749368bc3016a076414086e5075a1ae41648c5318aa0a042e08923128a18b44df8919127a215449746e5a2ea0b245458b6f0f450c765938491147d001e24886630cee10a434b85bd03ae077c0e681dd063a0d6c0038437210e27942ae855515f20ed437b86e5080e1bb455c892d10b6223255cc5bd080e207c5988ab893cb279483a4007964e001c36081df0c72198c34b81dd164b2ef40facf530572489a003c67703be073418e81dd0da619ec31c85bd0dee16e47b38f6f03ea28942de8f67000e2f2c5928b939496144c4a04b25964a249a0fac6f70b722c9c248869703ea49b25c8c64309a210dc27384f2971f036c7f7801f0156475a5c6d19106aa00a40b94a4b94960fd4518432b865633a25c5c54d0abe07c2273c1011b42139c1f746f385f6042a229c06f01820442000c6f317ea2ee45e78bf708a6000235cc69700de073c7a28f050d7216e43608f5323e6042a5c3d0b501152e065938697211a29ec5a386b912c60e947b64b7f98aa32042e28c5296fb15447624b7980d642045c2824302212dde2a5921c968b11ec5a24b7185f604c218ece8506392dbe01982e3124d2dae34b91d086f31a5c07e8f8e86b70de41ad4b6983a23aca5b3c435075d2d9607e8aa296c304047334915922a0c3c64249b38d821a5c8eb82fd015606dc4d94b5f96b6017419d4b3180720e845984af780de418a283c1d51e0a2bda18ec69723221b3418e850696bb0c3c1868cec96b7163c1d94b5990520b6a03cc3af073a01e405d907c96af17145ed4b558b8a30625a6c697130a1b0415c8287121243948314b49861e0c2c66c4b458c8636c40154b43934a12744ca425b891e18e47f8800f02a2055c21a908104b51c162a88704911f1a5c4478b0d25c2413a5a0c39d083e111259ecca71a0e137467f4b3b885e2c4c19d4b39805611ec191479984561e62545ca8b19c92bee07e908e957f2bec55f4b378ada3efc7b14b358336453c12046bd83ae09020dcc32500721a5c48281d7033602c47f1815b04823a340dc85b9086a1af41104a8b861633e2020c04115152cce7b59158966300b45554b2d87062442595c3e906f22c32594c07507d90d8e22f850e856b0d8c15a4b278c161fb2592cb2519da31dc1498cbe964b2c94638828f18d52c96148829519692c8649a8b2112792c8e05384bf168d257e307895e964312744a247a3926a248c4978919128a15bc3d14b1f8aa63372068c0d10fed2c4e26a8ba896230e0c7bb4a7b815e01b453d80a8961f3f8c92f828a922b08ac48a83f5122500ee01e803a86db0db4672490b8456242a586c5b707da2c1e1f4839906b100fe01e803e960742c41f4839c96033df42dc8e6c95fb08441204afb861e0c346224af7864a00e40f181e903aa13b483b856695e71a5c35e82b70c490db61878cca86570c3c667431d863a0d52016c02d09ba0db4195403f808200fc634403b807e00ec60648c7918e28c2570c047032a01aa4a6c6db0cae101c2db894d00c2)) (q (ReplayFast.packedGroup 6 0x235c1cd8b03040e21e20dec5890b6e1bdc5be81f11b6e06c417f81b70b6e36dc33b800f02ae497c76786f70da6124433186971eba253412d88ff2271052633d80010c722c9c00385b70dee0b843698663091e19dc34b85bd029207840de82ef03ae077c0e683050ace2c3483b906512be081c1438945124624648868926837b18e4003848f164e19dc36980010b6e1bdc0f085bd0292198c33d8697037a01243d2895f088a391c210906503ca0a1c16d89851dca3064115891883cb07940e88135101d06f631c8007091e19dc00085b70dee16f4331867b037a079c38282599e924a8a0f3cb270b6e1a5c0f281d103ea414418e41e19d9e497c16d842f15e506f633b86cd0b7a000400381490c7216dc3698663091e1a5c1f483f112d2413c382804f028206f483b844508f6053c1328bca837b2c9c767925f02a22d1416d82590869052631c8491164e16dc37b8aa30da6198c33d848f0cee1a5c8ea8fc905b63b3c0de802d0292010c17781d7254620ac14341bd8f4a257c7238993050d05262db8697005a010c04e806b209e055438292a2805b0fc4095855103e9003627381f2800f000425f86bb0d8616dc34b85bd0c7219dc247867b09221b4c0068007037202141c9858f010e00b4218843709fa170c1eb83cf0d9a07840de81cf02923dd20deceeb03ce07b42af81b520ea0fbc0de882883cf2d3c27341e18922123c34b81dd03c6279477584d70c4205ec01f81a7059e01ac0dec8690fa61f743f191270f9900b62c78393010a16f45938a251f12378c2b3810d03aa073c0d9802d2146257c56588690f321f320dcc6d30519033657183c081030e4c89a4007800e00ee33d86c317e1001e00084bf000e10dc01d86d309221aec34b81df13ca15741da8b20800f00ec00686d30cf6123c31c8001097e1b0c2db869717862c9c0eb81df039a159c1cd839320ee257c2228287037a001a01dc6390d761a5c01d81e7178500ee36984910d761b0c34b868b13ca1534310855f065600fa006c67b0cee18e400086bb0d8616dc34b84d10b12395c92f84ed172210d40a8800d03c6076442f903b1e821fec066802d86da2a2a006c6770c721aec268869724be10d400086d30cf61b0c2c484ed02a23b3c2688bf1097e16dc34b81d105b6159c12c87d90ff5000601d86c3001a19dc0008a03086e00b201dc00d0cee000450185bd1cae101c007815702a2198c2688697086a10bc21b8ecf0922123c01d81e3207601ac0408b7f168900ee5e186771cae134436984910c720b6c51f8af3057a04b4590400d8b7a19dc0008a03086e3b3c00781b922022f0a000c03b0d86000424886630cf6123c31c86970b7a003455f84370501003601d80010922198c24786390d2e0d540f0843703ce1a342a6855f0aba0eb40f6903b211a401c94d91d71fde00340aa808120f91a3634b86390cc6079c21b849120ea0fbc6d084e704a228fc7af84c30b8642348cf91d68d1719ec3618abe8b87021404390b486db2d5462a435580761b0c00086d30922198c34b81e1086e27942a686210abe157401f83ad01ae09f40f785e717124a6c07a91d683c300ec36181e083a70a1c003403b80021244331848f0c721a5c2de803b086e0a040e9432b84fa07ba140c4071eee163c0f383b50aba27920e9c0010cf6074c5a786630d2e18e4000803b03a6079c53d8491210e10dc33d848f0cee41d41f78da109ce09441298f5f256240ec140835500ba475c164836c85031b3459c806f23ae0cac5c9836c83cf07ac5c584e683a7124401d84370da6198c34b89e500f315342ae83ad051900ee0008663091e1a5c2de8b27007601e47b5840f080e3ddc027858f03d62df40f883b5026e10d4196815f04aa206a03cc67b000218e42478491164e0784551803b17861b04331869700f2079c6c8828112be074c78241e7810e163c0428b810d822c9c34b81e703a62ff42b38f0500d60e54222814b084200aa0f3c58f0d822c9c34b8f5f075a370c7b6843505fe1a5c45c91d680f319dc33d80010c72123c2488b2703c22a8c01d8bc317021b04331869703ce0a0403c41e7964e079c0e9856720be41dc5a0407980f2111419d85c31bb618166298c190b8a0caa2e1c69705f62cea03cc07918a60b2649a83f5126d01e617d8af723ad00ee31c8491164e078455186c10cee123c18f86cd00021b4c331867b0d2e00ec0f481e31702141c4af8445050e2d3420982db23ae3b9460c8c250b8617143458923128a092c316868d1ec61ec43d787771d96472c48d403b83c21b0459380010da61244331867b091e19dc31c86970b7a18140e881e50ace00ec4848155029e107c210842f00f2103c203804f0ff100ee0a08b270d820c7c366869705b626145fe8ee5048600ec45b82c907e6248c4a28b3704cb248c4a2862d1ec61ebc132868a85930ebc1648915187d181631c81e10d82123c18f80010cf619dc2de87050c0a0b3c143825504a6257c35c840f1e92013c02b89808d731c145af831c8c0b1c1459386c10da619ec33b85bd05b626146e18407063b0b24624830f187d0b2660c85c517950786000802d8cf62afa000c6d30cc619ec33b86390d2e000436186bf005a0b240f0814909cd078633b86630da6000436186bf005a0b24248848f0c7216f418e80b5039e0784302806b04622d1c35f86c30cf6) (q (ReplayFast.packedGroup 6 0x74e74e8f7482df00ec2db81930dee124433b8001079a2cac0b781d286db064c6fd81d380020eaa0c9c94b01f2074c01d819307ae1aec36180010cf616f431c85b70d2e2c9c7a98f43157e0904940915883271b4c34b80010d76074c31c8415032603e4876810d051a0db415e8bc2882b3c3c3f68f52832700ec248848f0c72074c07c86bb0cf619dc5c291211bb616dc0008697019a3d4c08587fb00de0fac05d88352162064c20a8bc283a7252c302838300760f5c07c86bb0d8616dc00086970b7a19dc248867b0da6074c379824106b22f0a3e6c3931bed181634b80010d761b0c33d86d30cee074c01d80f90c0a124424785b7164e1f345e18f8b06b33f7c1ac93168f9b03e400086f28c0b1a5c35d86c30cf61b4c33b81d30b7a090430247538b6e1bda07cc0f9007612fc2db80010ea6198c94a86f7238e0cac2de824103722f9a07cc0f9007600043a9c4bf20a60f3405b8752879b414c2db83ed19420e6c04640f981f2252a121c3930b160eca07cc0f90922123c331803b097e16dc34b85bd0f9a217421890870256010c1e983cd01423d2419183c107de20a483a40f9807616dc25f86630486471c94a8491091e18e433b80010d2e16f43e6885d210e0cc41d7812b0292164402180a107de41d4415825301f11f36000803b097e198c94a85b704861e8e16e8bc28ea742fc6b4868b803e1a2a394c3af25fa0dfc7a986e502211bce486822d18311bb697e81ca8dcb0ebc01183971d591afe5ae8acc8d730e5c03f403b8076252a346c25124f51a2e510812a82df1b348c8816f042602ec41a44fd840e09020bbcd6702ee0a1a198c43709a2139c87d41b992aa12844a8403b80021a5c2de86390cee123c33184910da606e472b8331086e00ec7bb905303960fbc5b08da104a228fc3458061217e13f2345c25120a64c54041811109fb475c47b41cb8a9a15741d6403b866210dc0dc84910cc618e400086970b7a0ebc59992eb1ed620e402783c113ca0fbc5b08da104a61fe41da854b0396094401d86f7021a0bf424ed1d917cd00ee0dc8331086e12441e086970cc6279401d41cb886e18e434b866307822d8424889e5086219dc72b86d30396421c78f849c878315342ae83b483971b0c2618129017e072c51f433180020f0434590ed00de414c2de867b0cc61b4c0dc833109fa18e434b868d0d7204445a78f528d732bec5b8468d82162b747a9468b83720cc41e080010cc61b4c2de8bc309fb123c34b82dd06560af437b854b0ab2155421a83b51eee0eb224ec12b11ed0f0624e800120a616f41e083310cee06e472b86d30d1604ac27e82411bea23da27ec5bd093a123c7bb83c109f91a2e31c87ed0da619dc5b2812f15bd13f633b867b0c0912765e183c186621b4c331800105ba3b941e0442f9832171461243c18b7a09041d5d1d918310cc633b81b90da6198c33d848f0c72000434b86c30d7e0cc41e0842f217e013c24e8af70fda11141d58b6a893b01bc7ee87ed063e3d4c20c442f8cee00040dc867b0da61b0c35f833107822f0a20cc7f913022ce21e0ce570b7a0b7420a82bf1b262cd455f436d8fda2d9a1aacfdd058e2762198c4c30cc60004198905306aa475a1acc07125010d5624886390d2e1fb47c743318d2e000433b867b0cc61b4c36181d317850cae15c82dc82c3157c0b041d385ba074c2af91b883a70b7416f8251230246e43c4843503a6154c40c8e6314650c7634b8f530de64742068c6210c3e034218dc3930b864bf47f58418860b0154028849280170a4c005428b803e2e1a140c1011e8d010601e804084cb0dfc18d90ae84b715ac54742599d0a2e3436641f58c5a490a0f3cb2d075d07960ef8d6483c31b4c42b40018002252a0edc54b0ab6155448481ee837b18945b48057105100b64a08513127d001e1f7826f16c100060168007000216dc21486970b7a18e433b848f0cf6198c24886d30dee06f421b908703b60e7c04283930b86078426b84d30ca24b8456185e702fa035c0f280390c5e2dca0f2c1dd03c60b6c0d38ee502f507862c78393086e124431c907507de36846f18f8904a6489c17f812b00860f4c59c41db8b6e1a5c511908d02920fb44f284e70aa215941cd9004837b001c00085b70dee124433d848f0cee18e401686970b7a2c9c0de80850726163c0438f890ace07540e781b303b610bc23d85c300a6010c56241db888a0e9c65090590c0906f600380010b6e18e459386630cf6123c33b802d0d2e16f4511903b211a0fb458685510aca0e6c832808b016a06f480281350ff63d4c30241bd805a00042de848f144616dc003908d07da0e6c04580b50cc619dc58690650aa240ec37b8639164e2d9436986970a0e07d4222847b02e204ac2de8c19123e08ac489849d122d00b6000802d086e02040dc414989aa134c2ae835903b500b65938007000216dc34b86390cc6124436986f7154605241c9858f1bc63e241da8567065a10d40db8bc30b6e1a5c16d882905fe010c024802c82931244331867b091e19dc31c8b27000e00042db86970b7a05240de81e105de07943d2895f1b22391c83281950516235c8c641e5a5460fa48c5819b11ad078634b81eb16fa076c3d2895f1b22391c145906483b716dc12c41bd8b6e1bdc2488663091e19dc31c86970b12497c007911f02ae0cc40de82ef03b6) (ReplayFast.packedGroup 6 0x11e0ce86c5013202ac26183930b6e000434b85bd03a6020c1e783d707fe0d441d4850501ae2c6c5c884370922123c31c87dd0d721a04029804726051ae67ba905f1d3a06cc59c45058d2e124483a800116350d4621b8491091e18e40f383c10aa6161c83a87dd1b420fbc35c868104a62ce446280532605020e21b8491091e18e41c985b70d2e0ebc0e585c3163e1f3482990750fba36841f783eb0d02094c024850506a21f4c10d808286a3018429387a31ad1020e3f9853301060d44416425980863e2c03680d083a70004613419d8156084a0b7d16f12c61b2a0b5c58f036607ba0a4c54b24b902ae05581490002195c86c848f0c7212fc2de816b22e609620b5c5bd081e195c3408f73114102ae2de848f097e052420784910cae026434b80ab086e072c4f240ab8b7a123c25f8149081e000432b90d9013202ac17d816b22e619f40008c4e82d73f8416d86390cae16f434082a5048a2282055c65721b2124424786391fc21a5c91986cb002a01ac2ad855502de067c0c98057015605aa0b7c6570d96156c248848f246601ac31c801521b23f84340819d03a6064c02b80aa829305bc0a48099009e018424882590fca02d45e18437075d096633e8001194505be34b80990cae000431c8681103a0524403804f00c2436424884bf0b7a096475f8cfb06b605bc3f280b5048203e485c913304aa106240ec491086e1f740e580b7078105be0008bc3016e22820a4c4910c72195c00080990d2e16f40a493011f1e1a5c32b86390b7a000404c81492602001c33e8807009e018486c8491091e3f8409486c705f60b7416d858f010e351c2998c4f0fca073407c85671b1e39fa0a4c807092218e432b84bf0d2e0524092816f0d95201e03084910cae20e409380af0f0f3dbc36541498cae18e4340804f00c243647f0869702920bec83c878704b205e467d82dd226642e4043847b100d206e14a829319e10a3e63c8c6d051e31ca407c6351df11f9e115829f22111bce05a8daf00a60052206c40d1155026604c8001219a1bcc42b47e38c421fb414180da8ea71d4c04947df819a4a6a3eed07504d60fba3e9c0b500291e8e011929e8ea7280c87d8269033a3a32379c0010132030e31c86a7051900fe06d80c3007d1aee21c80068c0b2fbc60585c5180d16166208c630b8a317a20ac63b04ea1a0204cc0990cae000434b810113ca15341e6cdb305190ede0ee91708757327c67140998132356400088571b6616340478bcc87371894340826719f50db611590ce86b302c400a409980020d6404c91711799026604c86f306b3000431c90130519084e32b80012441026600092930cae0264109808f0b7a000486c8407178e16f412088ab04563062109c0990cae00042de80610426049c3658e310ab60d6497f8e1503250d6632b86390d96152c1ac86a305b90d6632b86cb0ab646e47868cfa8427018404c85bd00024a4c203865721b2123c34b821326020d6417d86c704820b7405d808d0046008482f90911eba16141db4359892218e432b869702d5084e04c80012526195c2de90d90482101c4504193a3720b7204cc657000243649498491091e18e40c98043168e049c365854b0ab602640358015103a07bc0cf8680813300049498e310cae1b2c2ad854b21b22d1c02185bd092218e403080b1013207bc10992ff09d2054423d8444842718e46b886808327000431c81930426000417d83588327124400086570c72064a1acd01305b5084e777828c83a7195c31c849103271a5c365812902df15547c7416b9f1e04a20a4c6570c721a0434b86cb025215547c68af081f32c9c5b3403b84da3a32000c94b01f205bc08084370862198c369800101823604086810b0f1201bc1e0828c80031a5c0b781d30cc610e43698383007603e421b85b7000216f40b5814903260ffc5ea83a920a63a746b48d8712d1064e5118bd482930e0c2db869705ba001c6fd855d0ca205241e080a707e105ae369867b0cc60e0c21c81010b6e1a5c2de86c307960f3c1eb828d07fe064c123824106b2014c0b5803502c2368420c41938d2e10e4218819305ba0e0c2de82131d3a2d3c7ba42138d2e10e4218819305ba10dc08085bd03ce0f042a98ff320ea0fbc6d0807f04a610643f38be683a705bc0e9803b086210e408080f90b6e03046c0810d170a44846ed810b04a21fec03a8d73253e0faa0e9c16f086e000401d81d3079a0ebc21c86970b7a198c2478149000e2f520e9c69702de19dc21c86bb06621b0c07c843100021b4c47b8193a372157c3c48b6082df03e40b7810d03a60e0c07c816f032600ec2db86970b7a0db46ac84110cc61bdc1c98ee505720b0c73a83f10ca2084a1b6c03b164e16dc0c981d3070605bc34b85bd0dee0ae416182139eea2f0a0e9c1d31ab200ec07c819302de16dc33b86630cda1bdc1b68ee3073641641099191253e18f41f3439b8c7a0fb21b6c5b71dca39d41f685510aba0e6c18e41d381f205bc0c9803b0cc618e42db8697164e3d4c8908b8502161fec594416f92961b4c0c9803b0b6e00042de816f048237ec16e81d30706456405c8677032a2b648c886630c721bdc106888e83a709043a98207041a2cac33b919082df00040b7905306da1e8a0b7c5bd00762c9c2db848f00021a5c1b682dd02de0eac1ff81d30f450eae2de8a231785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e023812b06fe042c0008e590ab6152c74c8e5d0b7a124c450900109d230640f7890a828f01a46ac824482273e3c095410b97861a5c32b80470002396431c805b0216365c74c85bd0226099c13686811a8a4bfc3a04113808e000476b86970cae396402d810b056e3f8416d410b8aaa10d40a440c3a04e01aa02dc04700020f3472c4047800216f402380c30202030402d81131e8e036c7a6843100de195c24781471eee4a4c0854147839645bc3c486cb023e485a089c05b01860404089885d09260e0c1d741138d2e000402380c30cae016c21b843908620f040a486250d960b0480a405b808e030c06081010d2e195c089806f1b3a036c5c491430fba139c02d81108227030c02381011e8e16f40a386970002011c0618657033e06e42c881630d8e030408984d30eb9067e6d990cd0a9a084a089c0c3008e058c08981b9091e16f4299819f0d8e19f40a384390182040434b859103a61f8c3ae41d3808e058c0a3832a8373011c0b1811f018610c432b86970c7a024a0b1c65700021f4a089c147091e030c2188439086e195c08080010d2e16f4340875302c606e413587dd0a3a3d6472381131ef226dc5c188e91475044e0898aac8373030c7ec804682c709dc0b141478186040402380010b7a05bc33e81b90d8e074c0ed854d0abe4c0441e8147211207ba0edc001008e030c0b785bd0372074c08f848f086210e432b81010d2e189416081db042607ac6e281a325be01ac11982fe84e300cc0d788aa842704044f241db84e2067c7a841d38d8e011c06180c10d2e13442c4875c837305bc33e848f0872195c34b8e310d96152c2ad8b9110e63714813416f8872195c34b868120c205bc81285be82df219421884390202189413582a881ab1bb48ae40c38cae011c00086970b7a030c1c180d51eee4a4c2db86cb02de040c33a8493164e074a0b7c04701aa00042de80c307063ddc94986570b6e1b2c51183a91ffe1a5c0b781b90ce213cc0e984d30fda01a429941b98b7a000402383831eee4a4c32b85b70d961a5c340860b1eea0b0c086416f8cae0e0c7bb85b70d964a4c05b8a2307521a5c880816f0d02067c0dc41d394460ea47ba82c3189506e675a806f1ad22e14820831c82df0e0c305863b0c723dd403488fc81ab00042de80c301aa356497585b72526413c023810d0cae1b2c15c86b882a32d0c4d640d58cae011c00080d52442043415c8bc281ab035433e86390186195c02380010b7a12fc08f84071ed61b2c43983370291035606a8bc282272e0c53c40d58226035441641138426035606185bd0002195c31c868101aa229c25f90d9080e3f840dc8bbe81ab035433e80c30706011c00085bd022605447bc80b903460d4412241518b7a000402380c30706035433e8113098616dc1e783cb02a207ac0cf810d18ca36dc7a7930282a3030c2de8001008e0e0c06a867d0226195c0b741138c72195c34b84bf023e101c2078ffd1ed638c436588731fc2013c9808b7721f235146a381511ea6106408482da81ab000432b86390d0212440618383008e16f406a81d301720684122907d2102319408941d38b7a0004023865701860e0c06a922103a63ad45c541d38b7a0004023865701860e0c31c868101aa1a5c0e981eb1df221940ed87950986020414641db8d0209e467d41d38b7a030c1c180470002195c06a816f9d6a488206ac6570c721a0425f811f080e3fec7b586cb0b1e2ddc2ad899b03dd030e0b780c3008e195c06a86710d2e16f41c381d30926400c7a98f1083a7195c06a8671008e1a5c5938f5301863c440b7c0c301aa19c433e8657008e000434b85bd097e047c86c8e310d960d6c2aa8f5302de0c140348d591b5e21cc85f85550ab201bc0e990e909d2054401583230c463a9c08841d38ce23d5c0f18f2d0f2a3aba0b7c04701aa030c08f800102de450c32b86cb0ab238c42de8df725fe42fa0b7c4910cae0004023811f0d96155425f8e3101aa19f486c80c30ce20e1c34b85bd0de6074c21a816f03b6103435f41db9e8a078c75792fe83a73d5c02c81d30616336a07cc55b0a9607bc0ed907e81871e1c32b80012442035433880470d2e16f41c380c30926400c7a9810d05823c0479640c387d61e1c32b80470d2e030c07c863d85820432061c3eb0f0e011c000810d0572030a1f5c78704250c6e0848257005504e690b81390c6e3d4a09cc06f170e3b8c8b640d58c7a35640348139103a3b044038657008e000434b84c3244216dc06a8637063642fa06ac5b70cae1a5c34080d50206319441a8b2307d5207602388070c7a207242fc4cb1ea518f60238139100e01bc59386570c721a5c8ae40d58d0218f4081883507d6035457789031ea5201e5e18807027220b675a8046900f084c09cc8070002011c08f865721b21e1c037865700021b2c2aa86970b7a04e46ac86eb1ad218d477f9198827305bc1bf806f0cae1b2c2aa855b0d2e395c31c8491086a3d4c34086f31eae04e408890851b3e01841544787900e011c000811f0cae1e1a40ecd591e89201e32b8001008e047c3e9c6cb079b152c1e647a3a5fa3c12362c3af0b1638541d983950679034604280d10a091ae644186ea8a0b163c0ea856686a31a5c41e82471f12130a0e9cab1198d06761858cc681331df44d640478132011c00080ab9c461baa041cdb30dd5) (ReplayFast.packedGroup 6 0xae431e8f5700de074c08880cf081518f614083d381f22f3209bc1370cb603e422c83d30b233d5c375840b8d2a37c46d9854d1e590f4e14080bb0b21078666d8c6f0522331a0cec059033a336a09bc0f90b7a02ac20340f9891203e408d811d0b7a04dc32f91d30da229ec2a585590816078209bc0f90b7a19b436d86770cc61a84245828100ea045408e85bd026e079c82980c883cf1a54169863c826f1a5403a804301664bac208853307a6079c23e90c104ca202409b90508d9f0fa41ff8bac8d8f08b4362c96b094a259207cc0f90a0b122414040f98912196c33680f887ff15742aa83ec837b19dc06440f981f206f44ff82b907fe14147ab806f2286074c31ec85f0221141633b80f901910ffe07c81bd13fe0ae43768f53233e03e40de89ff05721ca20dec1bd08c211a409841bd8cda03e433b81bd008a031c22e826d022201bc06441bd81f2122c33b8131037a03247ab914310ae1a542658d98837b116437681a7037a3d5c4ff8d98837b1b9455a919881f3122407c41a78d323b7a07cc0f9057218f425d83830b7a19b433181a700a60184208839307fe0d3c22d83d10a0a1a5c3698985065605540de8621050d141615c86db0d2a1a842998911218247421ffc38300c2104497086ce834f18f433b86630cda03e415c8505097616f40d383ff08b60f4484e86c705fa1b12363c2b90db61a5435091d1099629a416b43ff8c7a12ec07c82b9022e198c23e861b0c3e10941ff85b7237a04421ffc5bd0cc619b436d86a1057248a418041a7891a0e0c1ff8393158a20d436340f98a0a18f425d83830b7a456c0988a490cda03b4234845d0cee3bcc0d384111446018407c826d8d3209b207cc8c30262031c3368111237a155c2aa862501f24762362c8570d2a476426589c9117914164a586630cda16f431e86c5057212ec1c186db0d2a1a84282806108221b3c1e891d10a6643041e046cf8706018420883930d8f355c18045058b7a18f436286db091a045c25d8505106a02dc5df45058cc619b423e861f177e02dc28246c589760e0c8ad8131149219b4076846908ba19dc77981a714462efa136c2bd0ef218920d3c0c707fe0e4c03583f11aae155c2aa8625057a36ec0d3826d20fd1ae61158671934a126c4d0463d8b7a0e0c7bb8bbf061e2f02302c9a5093226b22dfc6390d0116463758e230b133d145e645338eea132c282c6951ea601bc85f82d3022113ce5de80d11d3a2b547ba44e984fa001c3c4854f0ac64c2a24ec5051ad110be1c990b4881b34946938ce087d7159409f87fa879f18743108006879b2a542508a80875b38541bf86c506810de6838831712c50d6e68c8cf3061233821a8c8b512f10c365a48cc5061a33ba191ca6f1e622a4218ec0a9014e423482983931dd10b666e08dc709b10aee26a84d30aba15549504233947228bc2578a2c84632ffc1d08c0482af055c5eb41f39fca04aa0dcd07b0255030e05d80c2833f08cc118806a82df16ec8758acf0276086a0b1c6950996198c003415796ae2f420a4c1cb000e153c2b083ac828f3d3c0bd8253050504e61c984f10759037e0608fd904a20442006c8cd0019032e2de8bc517962f1c4528a4b0a262262064cbbf179617145e340ad885e308202dc157001d011e2b5857112e500361c98f6f109e0eba000c001008e365c32b80470002016c0068a7b1d320d6c2de80c9033e02b2064c65714f616f42478f77027102b602380010639016e02d8047000239642aa86570d2e1f8402380011cb2152c6d9805b086e0524146400d808e000402d85bd015a39747b28657020200346ce86f2801b39741208e590aaa156c2a586570d2e032433882130019032672e82411cb215542ad854b0cae040434b80c90182084c0b780df03e63dfc15d40c99cba3d947f28657020204ac02180b1002a18e40a340ad80b600040238fe51dae0bec32b80ad14f6114c09540ad808e000472c805b1fca04042de80ad0192032c7a68148819716f420380ac819304ac7b58838815b011c0008e590a9636cc76b82fb0aaa397432b805b02021a5c30283870ce2124c6d084310c4a02b45bb849c815b09bc07c82d880b702b402d80fd0002011c34b85bd0cae365c72c80f50aaa009c06580c91f1a024c31c916d033e45ba056c05b01fa000402386970cae396407a854b0aaa36cc7c6863910ad016e02d80ad070616f400080471b2e3fea056c001008e3a646cb835b015a058c6cb81b883b70d6c0ed431d9b2e04e20dcc65714f604e60ed893680b700040238d97015a16f4588805b008e000472c854b0aaa156405686571dae058c34b83ad184e01bc18e8ddb1ab245b485f813910760ae40dc912e863b18e48ae41db9362305460b41d385ba0b6c0f1828682c7000402386cf015a365c5a3812b1cb215542a58ed705f6195c34b8db30dd601bc31c919882171f1416d40ad97860c8c2de8001008e397418e82411b2e396408586571dae15540e9863b06f2016c0ed8d5925d602b44eb832b02c50c8e0008047063a3b5c0e9805b05f6190416e431d8b7a00040238d971cb2042c32b81d300b6076c1bf855b0a963a6472e89970c7607bc139815502b214cc34042ff8ada434c56841d383a62f0a13cc90b177d076e2ac854b033e0ec20e9c001008e39642a58ed71b66261461341b989d237fa0cfcd5925d5)) (q (ReplayFast.packedGroup 6 0x734022858b1c4619dc04981dd03ae003c1064093815e388c33b858b0cb6122c34a81cd008a16f42338dbd03364404482803b0dca013c23181531012024a231c1cd0b7a0114057848d1c4619dc34a848b0b16119c6de91011ede118c32d89e50c6a0b5c0dd8fe3164a2cd2233c20d1fbe3c54011916d22dd118e35e8241001e0774106445d826203e48ad845d04da22f2106c20d07650d66021835888172c4c10188c907390f4e1c98b5a850b16e41428f6e879f1c4452a420d872a46720f2c4bb079d073602285bd07063de47fd8393015e1a542c581cd07b2079457e41cd8b7a01141c18ffb1ef20e4c0e680af0b16102c31a86950172118c106845908c20f541328007027a2ef2106c5bd008a0e0c7fd8f7907260734057858b08b61a5405c846710461f940cd8dbd0cb612241e983b503ba3c541e8820c88cf014c0248d570489118e25d813088171a5420582038406083c2b3445b9a523ba478340138cb6123400941cd8b7a01141c18f791ff61174234846308ce02bc34a86350c4a3e340e687da841b090457e8d56839b117434a84690c4a0e4c2318467041a162c9348241039a0b541699051117203e2106c20d0817090416983010d2e38e436081e4841b08346ab44018c26182c28e868084af095c12982d687ff12f474c43f58166413a09dc13b032d0f3e52483e8875b08ac38843a99fc20eb41d7439b8c421e6a1a0c5970fd10c7630783ce828f3afc0a3431b820e0c6a130c691237d06f62b98a5882c316b420040cd819a0ffa0adc55502c1055e30a826080b714b402d41458b36464a009c383002503be0c4814481ab0ba43b540ab8d32209a03fca5307ea28e2022c0af008a19ec03f84890cb602ac2c2407f8cb6011433a867b1c4636cc2a8854b12b61a5433e848b0b7a1044030839b08b2116c7a440458912196c022807f0dd602ae34a895b0fc101fe0578489008a01fc32d80ef0cee0a040ab407f8b7a01fc244848b0cb60114511885705021a5455387e080ff0114244807f016e13a4375407f808a122433b848b0e690116055804501aa01fc8a181e91b6606f206ac045184d01fe71180ae808b02ac03f865b0912011433689ff02b601bc06a91430dd60b2603781e681ab196c24480d482b719dc03f80ac815702ac244815b10ad09960d3810c82b7056c03f865b008a16f434a895b1b6618d42a5855104ca0b2420583e708b62ef47a981a725310b26132863502b636cc4ad869500fe196c22c845f09e20b247a981a7153d0b260ad8c2684cb056c03f80ab184e011408682b904c909e61f486cf07da0124415426585921afa0dec48910ad056e33b807f019102ae057807f037a388a00ec811003a452a03fc4890dd602ac022865b0912122c2de86951c2a256c7118db31be218d41a08a230822101c2a585510aa64bfc3e4804f0166102c1a9850f1b3201fc09d82b7043a065a03fc10b021a01fc41440ab8b7a19b432d848b008a02ac05b8f7702b614cc75a90970db5056e24486eb02b6155430c848d0b7a122c0558f7714460e8c05b8045063a132c98a805304ca0fc423384f284cb155430c848b0b7a118c279415b8b7a122c0558a2307523ddc1d180b702b61b6c34b85b70279056e2de848b01563ddc51183a9074602dc2448695027a16ec35c8c18827b417c24e40ab977a02ac02280af05a20432078c48d01e102ae2de8bbd0156101c022810d0b7a0ae484b86db05a612243638bbe8157122437584890c7a2ef402286a101560e4c08682d30faa09e2055c6a1091218f45de85bd0cda19dc32d848b008a103c7b5804f021a44840d382d31002056c13283b4808b0114055827509121d1a055c489008a1bb409e85850b7a02cc05546ed8cf6011209ec489027a01142c2c67b0cfa1612302c13122b6031c015416f85720c020b1c605134104f62de80450dd619d433e866b0cf60e0c34a895b0d46388c2a585510822101c03084bb07e2116c1cd41379fc24232022c4890089020e82981d520a1011637580450d2a256c3ae808281a3152c6d940838106309c022c045015f12243754045891204dc041804501a213a481f80af0255011609b804508c20344077c69f0ea6058c376884881a3020c02286770159011624485bd026e3ffc1c18a2307463ddc3e484bb0d3e1a8434a808301a20114234845d08ce03bc369816f01f201b42f3802b027a41420b7c045024205bc1f885550c49034609b80b709d216f41c18f770976020c068812a89d3040478d82d5054503462de83831eee0f640218a2307461a540689052826f122427488570de604dc4ad86950eb91bce33b86f30106055a3aec65b0fc11d4e34a87e08de704dc04185bd09d2413c203804f016612ec0958469017e119c401903f0872001c2ab856107e105be15b816f24b113a624481370de6196c31e81011e3603746ce80c509d11cd633681011e36037413e8027215e0f0442387298a9e15841da46f389121a5432d87e10c7b4bf41e04505932a127c4d240ab8156413a1e9d16d1fd6108c23e413781062ef207cc12908c604ba041c0f9026e0f4c82981e90912020a1e9c50507a5164615c81d2826f12242de80f9026e12ec375840b8cb61a546f88e151b66388c2a5854d0aa2154c1f683f11f020d4c97f41378cb603e409b87350b220a045e641378cb60a0407c81370262) (ReplayFast.packedGroup 6 0x14cc29a85450b16154c2798ff90d8a050c44587830d1a44848b2824124022f9a0a1c4971cca165c1168c1d2286050a27ec64d0c9e27c224bca83146a125c53144f18146445c1dd80a30a66445c9378d2b0c7e154c34a84f11116205416584410c2e41d402f808f17a913c6051911724de34ac2bf85331ff215a41ee854b228617742cb822d0286432c27885f105c2165c326841b196612bc16c87b90a221d9424a838d118e2f9c32c84fd0a1513c61168be709e209020a1c1430b0a17c624f8a2c8b0b12bc2c2414394fe272c0a188bf17cd177688b8d2b0afe174e54185c1893e28d22c2c41b0a8232cc38487b90eca12542a3838d146237a44e045338b0a13cc2a285350b1614cc2d4ca8714ce125c51c45859a56445c937857f077614ce1ee85330aeb284424f8a068a670b9c3cf885914e6493c541451da46227e2287c88b023e432a279c6351f7901fe03f8a9a813f0a9c04f447d854e0a942014469a3620a0a201c405080601aa1f0c1b300550e1e31c8eba8513053c14440e78d3206d42c1839b01ce047c75340a388fa1bac14690bb01461b6c1c383e1094225c45418c8b17f608b48768cd087c334341f08d0f0942315c2348a6a87c306d4686839f098a13041dc8de307aa0f846848f6f1a06263404284510ffa31d408c82ca870f1b6c14686eb14ea2a1454e84af1a1e25146458109023e1ff467e8e6923e1070625591450e59028e23e828d2176070424e83870b02128453589710c9a465c4d285af014639a4278c2f712790e1e34c81b521b61cb42608d0b1a1e16f41cf8e4d1a0a17a42e983191eb62df20e0c28d0dd629d45428a9d0c9a12bc27881a9036a06ec0df81c1070e25dc4d68337065a089491f8a8f00561ef4266857519021be47ef918314a113c654e8a8514ea12bc20d828d0d32138e86d8901071e125436f89fb0f7e210225cd17f023e3a8a23ec47d08c729d42318a1a88fb127423e845c893b1284543447d894229ac375828d0df612ac457872d08fa1b6c65e8fa3014a29fc3e789a488fb343462b84699fca113c63a44679f4629fa231ca85153a12bc4784461943611762508a1088b73b4450e44098166102218cc5d30631102e2c18dec880315442ac85f087db414c04690fd00e60fb21f5cbc9217e308a0a6c25302990f8e7ad85f087bb25c424f8964877728e424f8a868753174c8b7439d8d62396a1c3c5810aca070458f83b5080a35a21bfc5ab22810d6650c82e715350c662ee8566850b1c140f781b7167109e62d683f084e30e1c1c185f284cb15542a685ed0cfa404211ec04300920fa211cc6d318c908de11b823900d508ee11d823d00d50826365854b0d45081617d91de83cb18b44e241cd8cda09b2057c131057204aa022c0451fa202ba0a9ca1b135a42dc4fd410f8b52148c2f740f1912a19dc065c58123f902c61728da6814305842a88874813f0a9403540458912004c01dca6309362a0a009c03b00260114246809309120edc5528f47154d024e01c83250395004e02285bd07063fec00992a5008a02e41c1803b0c26187c2de8ffb002612e4968810f00720c9497c86210a9a1224246891103ba0a8c14382de802716f402283831ff600ec05c83f300720c9497c85550aba157c31084d10a9a134c11180d30b2e004c265845b114e09040238ae10b9a1224488878f09d2414c696828704420b5c17083331b82379c327892a80270d7c01c83250b7a1b6c5c1835f09a2134c30584010026012447488ee8077122401d80af254a00ec02280af0d2a196c246863513ca024c1db809f08b212ec0a9409f815e18d4246865b091600ec34a81cd008a16f404f85bb0142010c058820504120d6405289050d4234c407883e308fa188c21283ea814316ec36783e904f20fb40248353033e138c16b82b707b9027e0228093076e196c0578695091a27942de824105a6032c2468045039a02bc34a803b0cb618d44f28093076e16f412082d3013e02840f38bbc813f027c065c10d1779027e18081e48077122402280cb076e02bc04f846100761a543f084bd08b218d40a9c2651779032e2de8045015e00ec34a81cd0b160a1478a86d3075100ee244809f015e1a540e680450076077c0ee82d505a6075c0658db30cda366423087e108b209c4205830081970ea41d983af0cda19dc18c837f215d00ee0578695013e11843f081cd008a122c31a8d9901961a8433b803b1b7a119c1db80af008a073404f84610d2a1f8424580cb0cee18d46cc803b1b7a1a84233845902a60e740d38270873b1f845de403b833600ea065ce23076e2f3204fc489015e01142de809f0da6381482b8db2813f196c0578695091a279431a8045039a024c1db8bcd0d4219dc04f82d3019609c65e28bc700fe0b9c01940cb8cb60b845e58bc7177a2f242e091d1041e00cc03f87c704e23cfc1dd8876813f123405780450cb61a544f28093076e2f3433b86a10916027c16880cb033624242128e9b1db200840888bbc819702bc04f82d1008a16f412081cd0cb61a5424689e501260edc5e686770d4218d46de8153177a032c2da91d082a716f412083b70d2a083c592409f815e196c0228695091a279404983b7013e47bc5e4409f815e196c0228695091a279404983b7179a0b5c2de82410d4218d417b845d0422027c1ce8423034e2ef2049c48b015e))) (q (q (ReplayFast.packedGroup 6 0x52e06781db1fc201643968233029621746d9854b0b1a0d441f687ef1fca0fd4095414b80b2033c396866d03b63f8434a8639091e12440f68db302960de469041ed8e5a02943f18c1883b7198c067869500b2076c0aacc8902aa308a0edc66300b2033c34a86390e5a076c88b839303da217439486bb0292132c82987d283db1cb43368b2718320d441158f890c79076e02c80cf0e5a198c34a8639091e12440a58431029a41d435d8f1f1fca21420a6c55d0aaa0aec3288f4882972c9c5de908d0225033e067814d08de01640ed81ed112a16040a585ed0aaa16bc6118bd9168e04ac64486bb017e06e20a5c67d029507b66118bd9211a07ca0edc0cf029a11bc02c872d04ca16b405080f1259e2f720a6c059019e076c0a68c8883b7198c02c80cf029a308c58b8155962a1aea0a6c7c50e59033e36d805919160164067828d0db618e42478491184e2f7458d885d08620534333867d063a1aec5b6830f15d5053633686db1cae0c8c0a682df06a209f41d5414d9cae0c8c39681d503c6021c1d5822b0c7a3e24924861106b5033e36d8c8e80b3123c24881db00b21b6429a8fe1019e19f4298814b014220dc39b82b922b5052e3968da8819f15fc29a86d90be617b42d685af081202bc57d8301026102be57d80ae80b3076c0678059051a22543968d0e80b3052c06780588297033c0ed85830296328c33e92e903e201bc2c18d5d0c72123c24885f324824ba48058497080a0e9c1fe90e703da05342228fd902aa09e20a6d00b091e12443e3902104f1052e06781db0b0635740a58f4d1fb2030413e82cf1f060174088929f003201bc142414b83b6033c2c1846f091e1244593828d112a1cb45e481d503c63d5c04383e30b5e052c44a8b4700de18e42f983a712c61114340841f02de1fd409f8604829719f46d440cf83b619ec33b8663019e052c0a68f4d051a032c2c083a90e5a17bc3ba8bf6829b2f0c8299143197a1cb439a414b8c72123c248832b05ba0b7c8ad869902121de4136800708f6053457d806b015e0274829872d1791033e33184910cee19ec0ed8639091e033c0fd8699020e0424898814b09ce034c61a87788297160c0da81f1226218e43da828d01963e8c043831f17fa01ac0a5841883f701740fd8fd90182044400c806f0fe107ee5e18b2700de2bdc08884451ea6428c4ff40cf83b6160c33b867b03f60b6c06780c104fa044403d806f03dd07ee15c828d061a032c39640cf83b619dc33d8639091e017416d9107019e0cec065872d17923d5c0e940cf964e0b6c7c1858312be11140e982870c36418c0678bc903a20064419872c83b70b24198905505920cc47f086152286076c1688fd90f91076e7f08695091e124402e82d70ed60304218826f20c236cc4ad81111eb23cb42a5855100ea4a7c0fd8f490e5a076a3b5d14318c20d445f7461585920cc431c901286630b2430a833119a20d4468743318c2a0b2402cc63909220b7402c843106622f3230ac2c90faa185462b8fd9051a35ac3c68ca28c2b1f540da8109059218e42478491059e0ae415e8fd922b6016430a847b179a078c09f828d010e0d6e3fa876a80b30ae48ad810704da19ac83d835b0e5a01646dc81e10c791f5616487d518ae0304088807b00de07c42c7828c8fab0b6c3ea80c104fa044402b828c8fab0b6c164848f179a01bc7ab811103a6006c04f808705190b2624886db0cc60b2494487d5222e450c5e18fd9086234ac2a687888fab1b6c1688fd906621f265df835117910cc6829908f015d0b2636d86630cf618e41648331222e450c5f3873506a30d44116866c8663123c31c84910cee198c16486db0d2a1a8416b87d5018210c413e826f000e0cc48cf8f590aaa00e40698c3507821fdc0fd87c9103d1f5634a8b271ea6467c5df8bc9244e1f542dd872c8f931cb43e484dd165d0b2636d8695099616347a987dd0d760b245df8bc9244e1cb42dd840d0fc708ac31e47dd8b1a132c34a8111244e01bc5bb468ba0a61a2c7ef459f81e2423209dc639092211bc1e4865902763d6213cc06b106a09e42cf47cf9b823f5432689f082a7054c54e45bf8e5a2f62206ca73153619b43e741db8b7e103432c81db149d1f6e24f89f28fab19b431e822706a11f4e2aa865107e107860f08cdb05da27f23e7ca191506353c4d547c99462127c53f44b38f92283c2598a088f9322748fd84b313e11f1e30686150d011f16078828c8ee31dc454b479b912633f2394c3c110ba1ca410947958c5229fa3c3c8bb0942238a2cfc8d3115a2134475888d0b3e205a3b5ce73118a16fa3aeca990ea71284541473599ce0c3c666472190320b320f5cb8b13c607aa379c60b0c42187c44346ed80ce017c20746e5a2b2229c367c1a30d090f0601c832507811b1e2a885590bdd19ce2a286da8cd319cc33446c58aa6156c2f746c1a59a334235fc9450d7b128449e46b988f63aec01546758c5a16942fa401d8c720cdc2c3801c8cdb4b5454d463d91da26ba2eecd4312f916a63268f3c8b0b2594390897488872a1453a8a1b088627ea24ec49d153915a650a89a7216e27d2299c0b721fa3a747ad450b88360e3c7e544f39fc623ec88a44f18c1218443424497816e3d120b8c1710441050e93b8fde8147028c305854d0d56187c31086190c26221c37540a3814613c42a2858b0b52) (ReplayFast.packedGroup 6 0x10d41ea916e833716ec0cf8eea82730aac54380d30d2a18e409c819b048216ec1dd8fe10b16198c8e8419b8556034c34a8639033616ec44f91d10cc619ac0ce419b8d2a076a09cc8eb091e124409c82230336067c4d791e90b3606bc8d284470e6214ec1c687770b9a28e41f9824282731a5492981da800f003400a84c10c72123c248811d023e12ac09c8a6b115a07cc5078007033608cc1c5819f032a456424f8243145908ce08f824104ca268a003c8ad0ef21a546dc8007134507ce456859705ce354435a89a30f7216ec69f81f30f3e067c4b64139802a12ac08f811d0922123c260800d046619342cb847f0d5e1ef43dd87b90eee1d643b281390446066c138841b093e125422a853b07120d0c2e683f304861c0c5039289048109c62478491023e22ec5088271033e25c486589cb04f344b44f94271823e09044d2826589720b4c1768fd918a104e62cb84ab0c9a1abc3dc87650f761d643de87770d2a047408f847f04ca106c24f849508aa14ec1a182711b724a2486591d91fb217345938c3b177e0fcc15e928502723f84331843484e31a5431c8a071fc2162c3318271131e16ec10e855f23a109c611582ed16a2001a132c6950c72047c45d8a110ef236e400389a4846719342cb86af1aa21ee43b28d3f022616ec0f991a11176067c173879f12e107ce10e81a905ce0ac2006c75d093a165c00a84ab03da193435787b90dba1eec3ac87bd0eee047c24884c103e618e408e847f0f0e0a341c98203073a2a3c5428a1b0ad6106c08381090ef211541a184191fba08cc11180f70b9a0fcc00642338d3236e400389ac84631ac453f4203866e20420f9c49d0b2e07b432686af0f721d948d086fb150907b653584a114e9001e11582ed1992336c33180071879076e06989af23d21e641158cdb0cc61aec61e4113a346262a057c4ad149d005600a80011c0e01665398e07015e016454c40af9c0e195c8e389ab0da64a5476b8e99149e0bec54989f90efa286202cce070ea5005602c8015015e356403481131fa21a5412382450996352c81f81b91f121cb461141b9977a0edc60e4113802a3f4457d80af1ab201640348247002a18d47de8015015e356402c8069048e163412286350226198c351411385a61634265869503ce474410792bc815f00547e880150d2a01640dc80af02263f8488b858b0726198c0a68241014a37e409787d30405053634a84cb03ba1aec5de4113891e12447bc814d03b6044c12041db8d2a49bc2c683b71b662ef433186ba822718d434a80a51bf2044c32c8b06815f06e4247801500b2066c0578bc91fb203044e48241014a16ec0ed8fe1222e198c39441db8d2a3de40a690f311e6489a057c059002a066c0dc848f092218d434a866d015e3f8488b858b04ca0e4c1e086770cc602e44888ac91cae001c570832d04920af41918bcb20ca4b6422d85130ee229c42d4863c815f06e424780150c6a01647bc80af1f7a07b469540af8372123c02c8f79047a053400a86350d2a076c1208df9014a16ec2a880ae83b708cc247849103b507b612085511bf102be1cc80af07d241c48e841db85a6067c22d863d23d2469471587c1093e29ac9398a868373123c00a869500b21cb40dc8bd9191205541db86631fc106e63968ffb03362f247a683af046228b45178a390a16289a0cdc0f7016a445c7a24015802a1baa040c10105450056040801500b21244247819b03722f7405a81db106e08ec704917083b7383c81d41b9891e12442f4823d04764514146419b891e1244040801500b21cb40cd868b17b10206375801500b2124424781b9010243b405a8f451c1e08ea0dcc48f0922005402c872d033643b45fb832b22b62bec11b926c83371e1c11d4089a1da02068c1828c802b016436d8081002a35640348245184e40fc6a5401580b21b6c0408491091e18e40cd8c8b17ba022400c801f00da06e400a419b816a2f72040c6eb00b21b6c248848f0c72076c0f680810c26034c61a80148103016424781db0db607b414683930c7212440f98265179a3d347ec8081076a090412388a711662bec90f819b002a0cac7cf426587260f4c0fdcdf9048107ce36d80f7220201bc62b8fd9018210c406f8283022219ac3c441ed817202d460481ed1ede1f2a0f6c233179a3d344db41db8db61cb460480f71a1d04de101830081430b6c16e8253029e0a1a039c57719f9016602c80a100e604dc138849301fa04ac09b8271092604046118bbd0b3e1cb209bc6d90dd501ce0508059026e076c71186351ab201cc35190cd0202152c2a884e90926225c5ec41db80d235641468c8f184e1cb442e810101ba42ac00f842e826f028433d930f0db61a5405080591ab2211c0398c1918461cb41c9813680e730645de8c23011601cc09b40a180b202840a5cfd10dd5032618091f28143028406480590502356463086350502198c5e490bf019e3ef2064c0a100b235640648e23029504de39681370cd9052e140858881931cb433686350502356433b86630192162c1c98545019e2efc09bc22b06a23ba431e40cf80de079c85f40c985023d1482780c881431bac02cc4910c7201640678695026e1b642bf8fe1014236a4132866b0cfa044c2f985ed07b21022050c72d04ca16b405085ed106e199c0218112826f076c06780590296308c5ec813703e5)) (q (ReplayFast.packedGroup 6 0x4694089414993e62694540877d148d049e4f98a7f224e2692006c00700021d72003c00d000e0992078c2490161001e00680f10d2a034c0038015024e25e47e88a9b045a13040a483bb1fc2445c2c583930cc624ec35d8241183105264bc8fd1153608b434a80d307763f8488b858b0cc61aec0f08bbd183216ec78a4127801a03c434a80d3000e00542c68fd11b6649bc54d8663029a1aec2608c19045626bc7c483ba81e3003424e401d88362a1a006c01d1fa200340938699003a00541468581098216b407891830e7e3f7c571905e824f00747e8800d002a0074260800705ba049a006c6eb002a1304006801c824f307442e8a050519020616d8c1c808f16bc11a9140808319343258a70803b00740208007002a020402380691ab2130478b82471b72480c60c40819ab2049c36d8c2701022f72093c4b90db63c6c613404180821a5400a84c1003a01a46ac8007024e091c0a483930b16064c7118545177a306433d867705ae3a7401d91d90b7604f43d18a68832701a46ac885d020242ac15191dc829301a46ac82470d2a023c5de8bdd0cf64c3c42341278d2a13040348d590956132c0a48f89048a064c60c81270075064e26586951e36211c77741498996163431a86951ab21a8c01d884703722ef460c9177045616ec2824041802a130400e80691ab2001c02086db0726309c5ee885d020242ac1518085170d031650c851d12e9011e0808f1b01ba3c3416880c50cc63c7a020c6db17ba309c0458101233500760c98015098218e42488007095601040cd83931fc2445c2c58f170a1e0074331893b04820b2402387bd0d6a1abc176864d1345011e3878777008e26ac4e8897522562a32023d1d9008e173460c83f310ba05220cdc0410326005431c8491000e12ac0cd82e105ee0b2400a84ab08fe1ad43de87bb0e1e1d6494483dd03864804215830d0c9a382c24f899513ce0a4c3db430d945a15ec4d142b5934a272c4f98203845628a20cdc69503360ad423f820307b90ad68a3833311ce185c7c742038592070c2f8864d19661ef43dd87190eb2382c24f80e5132a04a417680911c49070e535864d0385066e1698f188083064c00a84c1000e12ac23f804107263f8488b86770cc6395c10182e1033616ec77482b5255a1ef43dd87b90eee1d643b28d3f05e6283c5088a1512c2193420d8fb908aa3a4450b42f38f3e25b48d08970840711fc0cd88e71dd2039410182b594e604e450c42038b2e0ad4507820312c10ad617392ad0f761ee43ac8d3f0f3e25b44b8864d1c15066e34a840d03c2132c0a686bb1832049e115898f134a23c44d140418ba60054255804107ba049c17092ad0f7234fc3cf8574824f11fc00a84ab0ba601041ee82f301ca001c473800700820f742e981930d2a0054255847f0482476417980e5025242345ee8be70cc60782020c5d3032618e42c6819b0d46005425582e1255a1ef47138127024a13041dc8639091e001c33b8663060216ec77483cb07b642947de80410362132c34a86bb029a0c345de8c21043608bc0f18507056a17140b28c2f22c61eb446f430d829a30620cdc1930b1a18e40cd86a285e7165c1018859141d080e32686af0f761ee43ac8d3f1c16115c50886031f4d0786206824123b2306458286ba8337001c9198193002a130424784910336103416489c90922123c00a84c1000e48cc0cd84cb0cc61a54255847f20ea07845e1908d025203941018a6b145a283c4d1856f071a06bc7d642038c9a1abc3dd87591c1628444d286a5139507860a68c19045614120c9c6db002a13042478491000e12ac23f878719160bcc146819314ea2a64542864d0b2e32cc3dd87591c1603940f082e105ee26b44fd822b145210ac4e9829309721edc4bb41e18db6130431c830d0252239c16f8955048202744d6809f03c1064e1c986390956064c17082f705921ad4101823083270c340c982df0abe06ec40c87890c9207ce25081f2861b1a6425c81b50b1e46ec30b86211f1e0f7c09442f3800e1b6c645801509561e1c260848f09220b7416d828d1a8e0bcc53a8a8511e2286a179c2f303360b8411892ad0f2e27e2118c7b909421b7411842f3881a0c342fb864d0682283c17989a2833702940cd430d881a0b242b684a10f2a17d2182c2f50c5a4352164c5971e0508ce11987b90dba1d4c142cf6304e312844e542338f1607e435a41db83b612a451a41db9ec6039e25489c0800f001c1328015023e001c1828d590982076c140823301ce42fc7e88bc505d627ec0e6c4a113e5039e3bc81070d3216b42c180e7073636241908f2d25ba198c0e641db800e076c132ca6709362a1a0edc0150982001c14080691ab2047c1198265217e091c5e28db903b62efa132c6eb048718d411dc2d31f7908ce00a80070502356408f8233217e39e45e2423380ba1bac34a8635099616344e48db30cc63d4c21388bc83b747640fc408985ce2c6435a4007800e3f4404441c3945e25c44d2923f038615ea044c0150982001c0ed80890f8907ce4d2919712e1076e00380150982003624784910f8a08ec47188bb1c1e21f2003c015098200340038a731536236c255813914321de42e9869503b504e64788a82800f003400a84c1000e29dc543841b023a047c2558139143a034c34a83bb03b73f8488b858b0726198c15e82bf0ace) (q (ReplayFast.packedGroup 6 0x1ee43848765092a151c8aa4195803a06e40ff85970c9a080c104858b032a1abc3dc8765044e106c24a8389071e24ec4b3912d13d5089e13c8970841307fc1ee912d0fb6279a101c1ff0b2e480c15a8a290a8225744c58709035645520ffc1b9048600720edc7bb0c662b6c3ce41b98dd607b43ae864d003a076c31d81b9000e165c0ff82f722761b6c14681950d5e1ef43bb8f9d04622a3c4fd89771f7214fc54a829d1181065617b81bb09561cb46dc8393222a37e40ca915883ff001c0dc864d08521b6c120920319be07fc46e88e113f625dc175853f0ae20b6415083731c9d07fe32681f283b706e40ed8a73138e07864b6912d13e1076e0dc801d03b61d740f0828c83cb1da43b38e2712de2a3c72b8e550a22488a0f0c59705ee13f434781e113f6274c4c88a850d5e106c3dc86310eca2a3c32183371a8a395c2728fdb09e645f452841e18b2e15b40f086af0e360a120f0c59709561cb445888b50bba0e4c6dc87b11bf2088c8bd41db89fa1a3c146875d03b627ec4e989ad150a25dc6f782f5044e106c2b887b905b218c42888e57151d076e1648233095e22c4476830513e506e600e800703723a8c25c917f059e045c36d81c303d9074647180a28387343463a844f1a1d06e63ae86db003a1a640dc833305ee13f42cb828d1f121cb426086af1a321ee417586dd050a27ea0dcc2c90372128454c89fb13a6080c4d641b985920ad45414095853e098a00ec01d012a283407dc49b1421007604a8265003a3f4407d4193a21e46dc82541398ade097a04ac01d012a4a4409c8574812b04e4003801d143a116c5078a110836193431f8a190b2e1abc3de87b91c4e1ddc2ba9117012a064c4b082d711463e742888a150a26278450b91570a7d064e88b8a1d141e1934347869509960b547c489bd1412064c50b8e55142a18c44f04193a55620fc7d08a14812b287432685970d5e1ee43b287bd0eee1c6420d886310ce263c449822b085612542a3853b071e0e440ff91cb22d6277404a4153934a268c9178998827304e47e8801c8217042c8664139803a03ec54d89fd05c604e4543849f1472445c16a919512f104e600e80fb13fa0b8c53b8655049e2a6c34989d5053e204c4d78a872346106c3978d5512de127c3918739152228e457f8311222e351472b8e5502ca088c54b82d703a21444924815281f7007473c80fb027213f453989f11a82370209cc1930cda04e20c9c4fd1b821ee43b28d3f13920bca07dce7909fa06e407d824d0326150c54141b994e6271c0c9c5970a31054e53b8a870836294c396838f148a282c24a40fb939622c447840e78c261bca020c9991a3627aa00ec01d1436010450684991421010600e8a1d1436010473c80e7141e287435887a91a5a116c70140e7942a3e8c2548a06803b00740ed8a9c803b039c53b89fd003a255c533401d81ce010407d89fd02a61ebc53b8655049e1a4c54884cd0c5200743ce41538d622a4407dcfa32625039e020800709fa039c0c980fb1cf2070c31581e113de2984883859d037103ee31d84fd0792148c32c81650d0a39e414e80fb02a5064e73c819301ce13f402081c30c52396c7d1828c838747ec4fb859d192e47ac4fa910712b9064e0738041000e39e431d84fd0792148c32c81650d0a0a740e680fb849e499414b40e78082039c07d91fb02a7129c4f740e789fa39e407391fb13723f4a073c62d03263e8c07340418082127204dc24f0ada18b4743404188c2010417084430ea6010417085970ada13f43e791190f7217ec1574041893a11843ae81c30136076c02084ab0b2e1abc3dc86dd09420a1411886eb02a6351c14641c38136118400381c3153227e48fd862d0c5227440f28a8c8387001c0e181e503b613f4255859704621aba0f2c63b0cb2148436d867e838713f425585970d5e1ee436e81c303b727ec178844283873d8c25386b103b6271472a89cc8137026c00386db038629dc50e8a9d13fa0b8c67e8d191a2e0b7416d844d0896345429b8d6f0c5221b20e1c6db1cf23464221866d0f9e1ee469f86dd18fe11820dcd23112d5054e4f9923112e103ee31581e48137001c32c86db0386054c55785b501f618ec33f85110a4a148404f809b08c606e454d8a1913f21f4454641b9837229dc50e89fd15220b8c3148d191a2e112c29b41b98ada13f42cb81b90c522854173872b05b225cc1118eea81f7001c16d80fb0e8e315a07dcd0f0c7219fc80680fb243e1cb20a9c6db0386224c67e82dd05b609cc973815283871b6c32c80070d0618ec31c82db19fa0d644108007033607844bd81c3141e47ec4f841e18c5618a452f41c38b2e13f42b685f5095e116c8fd89f28373165c27e856d22322b442fa84b30f621ddc26c85c704460fcc91241938c5a18a44e641539126054c0c98a1d15362a444fe856d0c52093c15981af135d064e27e82c90ad215cc0c9419b8cb218dc7d541938c5244620a6ca85095a294209dca11095a282200ac9fb152a1c444d6400d934a27cc3888a80800f005425580070002195c25f800d0da618d47e890d914e6293c54189ab071e106c09d82fb041104ee50c8029835e0b94223400d802a001c25f800d04020bec17e814d04020bf436b83c90ee6424409d802900d23d7209dc48f083e04ea0a6c461013307b40a48901079a128404c89fa8227) (ReplayFast.packedGroup 6 0x4a5c00e800d000e026417082fd0cba1b4c31a8e990cfe12ac2888521024e106c08981399c4615d2089c1130e661b7c24a838f1c4621da093ca11150627cc52389a514fe1a4c2cc8d1b045606bc2b587310e321ddc6528f2701ab0ef42e54099803a003402cc6d31c61003600e800d1f9a035450d8059001a00747038201097e0bf404c40d5803a00347e6800d003a01647038201097e0bf404c845c8103283c538851f1345016600e800d000e0162020c0411411016670382010dae148c08f82fb110a1a1c31d86390e8e0202006c6eb0eba003400e86571f920bec0938a75150a27ec5288691071e04e454a813b13a6094475189770ae203544d685b903763b9417c811d00b2088477887688277007432b8fc914a229d41a28655150a1a4420d814d049601643b481e50e9e07f451b4139803a195c7e48a510b3227ec47182fb09a616c409c82511d461e244bb84210e42107c2b88109005601643b48777227e04ec4d64139803a16c453a89fb0caa2a14348841b0cae3f24528814d13a6092c02c876903ca04e451b41278c72003400e86571f920bec34b8007024e0944751815302e216e40dd8ee522ca0be408e821d01ee1b9414684a1079a3e741d78a7f064a144c0de4171a406090431c8f9b03da128448083cd110e27cc1a2841f05d20d7466a4153803a0bec0938ea304a218e432b85b125be3df46b987211032042408e847b02a605c47cd4153851a128472a89f312e20e7417487170f6104ee1748716824f12844e589f30c5a3d8c14f824b139e1eba006c00d0dd5026e1d68a60801b003454c8a1b003a001c32b89fb049e468c17187310e661b7c02c85b723aa26b40d7822b1026005414e819b0053096c0a2400d88ba00a4006809b05c6073204dc01d0cae475400382fd0d2e026c0f6828d094224041e689f3068a049c209841f0a6e0d743148cf71f3a29fa093c0e70c761894220843d04de3a2467b409b8b72195c31d869709a64b7c0f6828d094239544f98a7f0c5214dc8d7841312e218941c3851b1ed900363a984a101362694115800c81370a342508e55024d00a601486ea80b3053410b40298c72007432b80070052471c8ea84ab00b229cc50c8a9913a227e40fa8a8280b304ec230805913f6468c719821680b3026c0e640298cae00a425f904d05c2016409d8153143626b43f389fa82a73d8c3d48d551e12263c88689e0827709c44e940298eba00a409d814d02a609c20a6c14d14e9054e2b681931f3504ee09d8a0e805300a40a98270805329d450d8a85135a294420d838f0051054e7b187a908ba35543b1824d0162054a04dc2e30135025630b8682803b00740e481d10b1623cc0ca81d103922a1c04a92910373126c5334095832a00740e481d1038229dc04a800704ca25e454d822d13aa162c4fe865504960a7c0dc89af03560ba439d859b0e4a2a440b38e570a422a5a0dcc97913aa0bdc8a3918111f206e41928627152102564ea82d3036a445c1658a8714ce39944fe824915b6195404a41c1832a00740e881c901a61a6400381db03e240e431a86d90a6a221415f81c121b647e20f8c1d1252207220edc195003a29dc0e481d103b625e454d822d150e042408389d50b1623ac34c80070c6a126c2a28a67057e0af435c81f10726361c54b84e115220cdc3e68775076907c64bc8a9b0ae229dc543841b13aa1cb4529838f0b3212543b4870f0eee17242888e5715221dc425186590e3e26ba0edca8713aa0b4c88b8a67207227f456d8655049602520e8c195093907260ca83ba838315fc255872d23ee08fa0cac195003a070410181950412070427e801d0d3207c411381c9066606ec3b082f723da436c1c483970f86076c53a81d11509076e0f684a1148e373c1188529065d07260ed81ff03e62a144d6841b0356089490487bd0f721c3c3b284950a760722113c4fd1d4612e441d917f05c2046c3598cbd0f721d94118821794ea2a149178a5083e308240ca81c109fa0074255872d23ee32f40f88ea3023645fa104c19503820074146820385a214d20ffca7512da465c4d141f1932222d48cb863c83a3106c24a86df0f7e373c6d689ea838306547e88195003a001c0ff82df03b60a3410181ed038219340f881d084070ccc3b082f723da3f743e187f883ff065400e8699000e06d414686eb03da07fc4c88a850836039c27141ff83da193434c84a11176272c0ff89a506661d8417b91231f1249443fc8901026a373c6a2823083ff18b42d282ed223215cc23341b9866e06e20f8c5790942272c33a89a483b725dc25089708373190c8a54195803a06e40ca81db03c3162c47941db83fe00740ca81b905a2459490182410d1a2f9a0cac195138e00740dc8a7303c2271c34782d3036a13f44f8824b03e2296c73286ef03b645220f8c2d3036a27c4125858d0b2e445c8a482eb053e28a43dd822304561c8c0f889a3052e423417b8216832b06545418209003a06540dc89d11506080c2e9858b0466089c88b4233a46a0b241c9893a844f25d454192d50c9a1abc3dd8723044e27e41758a291df6480407282f711cd089e32686af0f721d943de870f12ea106c46d86990ef20afc24a85470a760e241c78567149e16ec90181c88407080c104c49b14c5080e16991170b8106560ff85970c9a0654458895913961abc116841b0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x19404287fc80cb0b7c0da8583000e196c5de81ef004a46ec01f860f00ca03fc34285291ea1038633787f703da11ac3b940258d320adc17b80db01c2038c01380250f4e019c032817307920d5a06dc65b083a18e421e80e70865030e16d80b281731bac0e88fef09ed02ce00c800717aa30747f780b309761bac146865b083a18e4244843d0b0211e41d3810f0a0102ce7f781d0815b3e141d987ff0599022e34c91e281070c6c405406d8c0e183423b401b875e1fe42e14019800e006400d806d01062f5447280b71fde022c23a87570255022e05b8fef097635ec37680db084a12d2041c0451fde145404180b30eae43d4376840f01b6038c1be842508f2181c21e40839fde04ac25d86ed0e0e367432d8e6680db006c0038c1d008a006400d8bbd016e30740f280070116010c3ab905300da42340ea81e903c60e8c38386db0996196c04180ad21ce188c4048215027d02b609184728117006400d8bbd1ffe02dc60e81e5000e1c1c36d86350d42196c00f8c19011612ec09780ad0b7602e42ae83a322ed02e6774893b05ad02b621f83011e2e476401d408b8cb61b6c31a80b71eee0e140de401b8032079400386db0d2a18d432d801b0ce6089c2a6858b178621c4733401b800e079432d86db0c6a1a5400c804500363fbc81c8515083a069c45e401b800e079402286db0d42196c31a86950032022c16b8217099601ec03e806f21ca006c0568f83000e196c2038741076a02e40f790f103921a1200dc2d7022e2f1400d8ee91125006e203801b0e8202e45df408b800e13dc022865b0c6a1a5415f82d30eea1b940ac8bbf011614540d3842303e205fc0e48911081e1c2c056c3d121e9022e3ba8bbf003636e48ec81f91305006e0038f6b00ae07c200cc1e5000e006c00c8bd5183a1b6c34a863502be196c0fe4019803600640f280070db619cc11386950c6a196c2a6858d178634a473340898c4610940f9401b8032079400386db0d2a1a7c32d8045003e006c5de8fef03fa22a407384bb1cce03fc6948bd31e2e022200dc00703ca011432d86db0d3e1a5400d81fd083a13ac07380ad110d006e00c81e50db6001c32d80450d421a5400d81a100ae022c08f82b908ee085c30f807d026d022e00380190036068402b81e509ee1b6c34f865b008a007c5e38bc5011612ec0d086790db61a840bf81c9120a091c6de82d3041a2294173807e81174af409881e72299015e07682a88037001c0f28019008a196c36d86a10d3e1a543428057023e045c15c810508ee11d416b861f06f6006a02bc00703ca006432d80450db61a7c00f8bc506162f0200fc1dd0ef61b3c941401983ca001c00f801917863fbc5ea8fd91afa40e46c0841d115218e43d0865b097610f43428abb222e1b6a00cc007008a0064003865b0116107431c843d064a00e402b8e6b0e0e368202bc08b0c72001c20e843d064a00e400c8fef0cb611e445484bb0a0213ac00f81e50d0a066c55d8527156a36843128f5100ae1b6c12b86a122a502b613688b88117001c32d801903ca1c1c36d863503f900660038045003e2f1c5df800709ee00ec2e28bcb0cf22f040f286db0d42196c5de830904562f140ac8671023e045c08d8231042e11d408281b100320dec061401f83ca02b40cf8c1d0db6057c07080e3004e009400f806700ca017c045813d1ad1057e88b926f02e104f67fc8fbd02be05aa056c007008a079400387070db618d4350865b015a3fbc0fe841d1152039c21e8479097641d41ba83170a02017c07f819b0d0a0cec27f83a5027902b60cf800709ee08cc33c80ad007508ce0cf8c1b061e3062118c2d705ee480a0cfc1e5033e089e36d8673041f16342c59142833f001c32d806f03ca1c1c36d82170c6a041c15c80cf2386001c32d805f20ea072455f401b8602083c0cf801b244d08862328bac842f1a7c0f382d682d73d7c79140578e0a163c02b816b143e0ec2104c36f07ee392c4024203891a122c03541ff88ea13fc770408983fe27844fe89f913d627cc2cb808883ff0a7c0ff42019cde210c29c40ab820e02aa0ffc9d51386272c4de9235011107f63a380e31e36403c8d441cd899607320fac489083a196c4ed80ab821202aa0f2c6d303c907ce03785ea81d7038c0708f1b01d507c61848bc083db3afc4cf85e083cb1bac00384bd083a22a424486391fde11020edc4751a7611dc1bd8ee083a322a437541cd836a16345bb8b7d0acd0726030887e8383040c24941bd82fe1a120cace19023e3c720c9c6370a560cd20b8c08d24f2023a0accbbd05722f120a9c2e90b423b320a6c3bd239505262da821c8277168c044410b8c6a042a044c38f09620222089c63b022504e62d9834b0a4a4292093c1af05ca0db2089c09f0d0502263b692b70111034639880b081030564973401d85ca214a006ca8113e61eac4d24007803a0034003805985f61b4c32b80d10d95001e0038fd10019001e006801d252e0164006801d000e044c4f886d30c6a195c42290d9053a0202089c00d003a049c00e800d00b204e4003841b0da618d432b884521b20a7408984ad137504e650886d30cae43640a441278da604e204cc79322d50166006801d013229cc5078a6b252e007400686930b62290c1c7859913e2468c17187310e32016417e89a3035e36ac652816522d229ba04cc01d001a) (ReplayFast.packedGroup 6 0x2c6c01f86d3000e131201fc03b1636012c080805107060114249803f01ae179c02a8069097e1b5c7bb406989821b6c1fe828c80ab00ec33d855f0c4203cc26280010d861b5c1668078807f006426286c3007d012e2a6804b164e038a025c051007615740228aa5016e015402584cb12b61b4c82983eb0fa61cb202ac03b00a20e0c0228b27038201a431084d109ae012c265895b0da6057426282870031014601d8039064a1534028804501510146028803b00720c942ae854d014e0ec402a8b09050234ac1464055800e00ec02880a70a9a232c5538281091e01542aa810d1d6a23cc37b80f701a502a60e585450519029e02a803b00a2029c0808039064a072c054908d210e04aa054c0550076014405380a9162a00e419281cb05762c8436991ee8153015401d82bb0aaa39643968b1480ab001c02a40a780720c9406080a681130004369875c80f3056c04440558076014402a8039064a15742a683b100f22a9c37f80cd09921b4c5904079800e00ec309860b00f21a04028854d00720c942ae80550762232c13a86a916410156028803b020200e4192855d01ce03746ac828a80a300ec02a8050814f072c5c44051800e00ec02a8aa50076014415d86130aaa1884053867b0152038406986d30da2164456e40e19f6a2b9a054c0a70076014415d80a909a6135494f8ac110b62b9c45786d70002293a053c0510076155472c80eb01a5014601d8aa500a201560228adc80a300ec01c83250aba0144037810680a3014402a86d30989015656e803b00a219ec03c805509920334053905301c21b6a028c03b00a22a94309860b00f21a0401d810301f1041e5c38b271ab1040e01d810d0986131463280a7019903e607c80cd098503e630c8fc104b101e601d8039064a153433b8db300f103de2ae8039064a153407b83b1051903de08086130c320aec2498fb5120e0552075c2bb1f6a2eba073c0e70076035c2f387de81cf00ec01c83251e364a6c0e5908d019900ee0758921007603dc060861901ce03740a5900281ef2a9c07589210076186407386eb09963f449809003054503ae01d86190a9a039c6e580e38a8a1baa070c5550a9a495a01dcae5154a252401c86130c162b74025842d09963f4400f803b15ae08b44b540558abe188436182cd03a5013e02a804f0821033e10786aa817315542af80b9043a224497640b980720c942ae854d20a60f5c1da8408811327e426984d702f6022441240b39f06454a056c90b121d022e1478291011502264fc891d126102162e785d920bd01de660881b18f1015e06092168027004c000404b964e1baa005cb53158e2d8c59f800b15e9006e1aa810900550066025801b0032001c0428051808a315a025c019000e006c0428bcd000e0064056804b039201dc02b805080ef42fc32d8635019e3be202bc04b003201dc003401b8096001c00d80571afa072485f8bc3008a001c02580890c6a015c00d81c9217e196c08e811f1afa006433f81a51fa236cc1238ff30157480c5df408980ae006c0258d7d00320b7c62b4057800e006402580570d32309c3a380ff119e05d202bc01b00320b5c645401b803602b40258d7d00322f3200dc0070cb602b400c801b0d2a065426586351ea6467a00dc0ad009635f400380190166006c02280518dd61074850401b83923d140da810700de196c08c811f0976015c7ee80890402183c310805102061e8433f89330156006c2e886ec816702b40258d7d00320b6c62b40ad800e012c00c8c2700ef1d1c07f900d02e9012e025801900ee001a04ac65b0c6a1aa4049c0450d05022e14a8cb880ef196c31a8683008a1a9a032c60f0129015e29782c4809700640038d750dd500962a98aec8033006436c8007017200640328007004a015c03b80931786022c38384bb009639bc36c805105b60b7c0838109057a0afc71b81d701c1022e02b8093000e2f0c02280570126001c03b8bc30e0e12ec00c80650bbe17942f485d50cb61b643428ee11242276c16d90e51a66022c1d79274812700640038077097603aa03bc057177a015c01280070976006403285df0bca17a42ea8fef17aa48cc09480ad00ee00fc07f809280ef01dc3838fef0bbe17942ea869f01660b5c8c082cd21fe185c3108623063a36f48d4847901b71e9421e40b3846a132c87b40ad8e0e0f0405690f7046a0b5a049c2db008a46c48dd4057804a001c25d801900ca024c05981a100ae04a487680f71afa073c04485d521da02d47a281d90bbe17a433d865b0cde13dc00889db00923fac0e585c30ac20e54312831b23a102ce00c86d90032019400384bb0126009406d801900ca177c2f285d5000e03e409484f112423fbc78a8c1c81270f945a340258032024c08f800717aa2ef436c84bb05b601140124093823e019400c80931cde1b6407f86471839024e03280190bbe17a42ea80b30e0e3c5404983b68167049408f8065000e12ec00c81e5183a239405a85df0bca175449084f12362050c82f81cf046a0b2c819406580321b6405980650032001c25d80e301d7196c81c8fd91afa107431c89db087a1a14291850081b7036c071c4f70dd5036e81c80c11fb2114c20e863903ea10f2061c0b709b5019603280b38172001a042c65b1fde22a4075406581861a6400c800709761bac14680b309ee122427580db05be)) (q (ReplayFast.packedGroup 6 0x249c0fb822b034a0c1c514819c835724f424f8e23126900b6016890d0356090c35f41b5894225120d5c1a1125e06ac4a380371102249a0d5c6570d92069e36986be805b0684116802d125e06b44938ec71c3906960d085bd045a071412081710db6251c48c82ed225a0c1c49182d1199100b60d081a5128e15c4116802d1282249c327853f225a0bac35f829d12460b6432c82d1020a14443da81311dc100b60d286bf128e192c27a81a10ae208b4493912d05d6248c16c82d11ff200b20d2c6bd128a069411c8918834b06842de81c503ee090435e8945045a068e36981708343250c7e886be833b24347518922832f09bc02b417781e6467a0b8cc41190633448308bef033a0ae4229414f834a1fca09bd2c1050d0426022929c8137011432b880f1ac637c412081a325de081c04d40d58b42059c27d409b9d3216c41b1403985ca1c5200bc89b0136283400b8a67221624e417d8019034e001a00bc9390032026c50682510c76005c49c80d51342169444d8007039229944f782d10c9e0bd435b8a5d0f721d9401c88310cc21bf40828f4f0826379424a838f148100e649c80070392299400b80d51342026c50689ef05ea169432786b70f7a1c64168889b14c2051c01c896b22fe44cc0848176802f226c04d8a0d1272001c00c81c914ca09441688a5d0962290409b896b095603544d085a5044a053c2be82830dfa005c16380bf19020684790414f81aa268411281ab13de1b540a08f4f038e37943848a610e2600e209bc2d122fe04240a786fc824f13bc3c1888a81ab072c04d8a0d22160b448b289388137026c53389ef03ae2224531409b927204dc30b89ef03ae298c34986d5013614440cb896b035a2d2c11687310e321ddc0b88a650da6436494989a1038229042cd812714be0354652419783a227144c48a6502e306d4068c1d714c626840e092a914bd026e4f7824f03ae298c0e889c502e2297c04d896b1312299406881bc813705c452f81d1138a04dc129861713de075c531863b169638ac3d981bd14ca1b4c86c81971342464404d417193de075c53181d1138a18ec767896b0dc605042768dbd0b0e215a09bc1d1138a18ec09b81710cae19fc369910a82e3144400391c5134227bc0eb8a630daa45ac9658790826f1a5c0eb8a6303a2271431d8001026e11648e2816b134207940b886771d3105c628881d714c6166c0e889c50c76000452e813708b227bc34986d514c205c41c786771b2e29020f2d1c5134227bc3668a610e3a47140eb8a630a26070452f40958a9602520ebc1c903a22714532857f0db248120e8c25d0397006449c40d18f52355453280b10cae29744d091d50daa290406889a10f52072c53381b51271072e6aa8d2d096217fa0e4c69b0dd503460d788550bf217ec37c80d0838326844f789b5013506d68e28006834f197c393400d8976069c25581b5001906e609d8a4e801b12ac25e84bb034e00345418a7f05ce4ab43dc86dd03722a140dec62915a106e60d38a8305ce12ac95687b91a7e00643cf89c912e1003691a81b515060b9c95687bd0f761ee43918d3f0dba00643bb8e2715060b9c3cf897101022a0400682d50db62a1456889f30dd617ec14c400d81022a043258ecf0a2227cc006824f036244147cb41b5a46a00641738d3d0d6a1ee469f81b5027629420dac79f027627244b341a7897a2a1c2508a9d03722a1c00c8695033e13dc137849f222e28e20cdcd8b0335067e32d8639083a015a0a7c14f02ed066e7a78860833314d414641958c12186c220417f836e0f820bbc65b101204120b9ca57045626720b8c4cf035e34d2015c02b0bb5030e01580c2810b00ac042416b805608820afc02b13c50576015828882b700ac299415980560c620abc02b081505560158212829700ac1f141438056474209fc02b13bd04f601588f4826f00ac3f541318056055a097c02b07dd04a601587e0824b00ac967412380563c52089c02b21c9043e0158432820f00ac13d410580561e22081c02b1fed03e6015905e81ef00ac82840f580560842079c02b1ea503ae015906881cf00ac83940e38056175a070c02b1fd1034e0158fec819b00ac77b40b980563e32054c02b1f15029e015827e811300ac7ad407980563682034c02b0acd015e015862480ab196c089405380561a647518f89060d01462d7926280373f7400d404b81b2041201fc02b01fe39f4334403b833205da01cc2e91d9900be2cd82e51b5500ae01d8039064a184c2aa855d0c3e157c310861909a2153426984d709aa01441c1804b005e00fc4658b090502030437f8489076a015433d867705de0a0c0f58ed91b26014c030821b0056411c48889690dae034c3708d9f017101560178bfb007f00bc025803b1612401c01f84eb050100fe025802f1612401c00387d8805f00ec025810100a20e0c0228493007e232c06b80f50072134c26a803b008a4a7c025810100a20e0c249803f156e0d84465827d064a15742a683b5085200bc57c80550cee0bbc55e821900ae1b9c3a1832880af00e426e8aaa80ab012c01d803f119609d40288613082a0d7c808403f8076012c022803f1fb21c04167800700ad00fe025803b020201441c180450926134c26a929f0c26155430c803f02aa015472c8e07011101562aa855d0e5a22bc1f8801901ae179a01fc03b008a) (q (ReplayFast.packedGroup 6 0x112401480211a1a0d940178d0f09061d6c3a48349068e0c4c0b48d010ebe1d341a18d9b16f600141fc83f70a2e0e7c6888381033e0ce2010c48901fa008462b4033878a3042014cc571fde3f9401785fd1a1e2dec31d80291a120efc1e18d0318220384090826b00e500a67f2903f16f600a40698d02805317f40178d0f16f60f146088121022a2f5401486c080633fbc31d8e82803b33ac0c4801d195100be62b85fd0232322a014d08d20a6163c1d181cf01ee03d45a340279a1a112462b903f191610a4741806f0902428c1b78d08803b33ac5bd8183031a064465d8cd11a2204f4013801c80433d1c645401d8f0a3d5409e825501ae364200acd1116f6140c0538c56802712042248048801f00648e2865f001e29f44d58013131e016408289ad083a269424c8016802700648e280131f3626b2009d1c5131612f43698989252a0ffc4a98999135206b42b88b4b0e6209844d2400f897a381c0078021002600644fc8d1b0e62389c00a80290452235446c89f913122a6400e8a930ca6449c3d5836710f500764c48a9913f2020400e402993f21c4454983ff0da6020454c801da24e2a3200ac9f91a361cc438c82e5238a25d4901801502a6293c54985a707fe36d40b291910a421b4c5468e1f1531004e25e8e071431003e00c800f0cbe004c4f08059020a27ec20e80a913e5004e25e8019001e00a400e83b9238a197c1748021005e16c40098961131208ac2cd863b143615b40408a150c521ac455082ff0f620a740198777028a163c84181a90a22459c084819a802716c4174822b0cbe1c5c39e87b106220a740098a1b094e1ac48858a15028e00c2010c0190cbe01640108104805f0ba411585bd142e02640d281670a2228543698ecf01a900a611585bd238a0ffc10291df02e2285c4f082e1048202640d285111d9e2852007c00f234a355439c82e504560c4414e8012801f003c8d2822b05ca06bc32f87310e3200bc0b289fb075a2a542d891690051003e2de800f035e1a4c2cd856d00821cc471587770f662b442fc85fb12021524115814d007101061558019238a197c34b8d1b01e20334885862b008221544f940a98932442a018c6970c7202a40cf83c71d0613dc0188abb04d64a72081c665020d00161df8004806310740818fef006104e611a81b1243502260ea80888087165c02140b982821ba204ac65b02ea00fe20e86391aea00fc27b40138da60254009404f809e02e200dc04f0035015602780548167013c0594083809e020a097c04f08f9039602786b8813f013c04f40a3809e028a06dc04f0805034602782368163013c8a940a5809e0dc204dc04f106d0246027882880d7013c4044061809e1fe202dc04f00d5008620e86ea803b007432b91c6803b00742de86d30032016c17d8ea30482006417d8ea30b7a003c010806111a22672030c5bd001e0ba44f684a113d100864cc894f149a27ac0b38caf02f605e401080611ad22fa202dc5bd0da6003c50486d30b7a003c00e805b133a05cc1e789ec80b71b4c2de800f003a234452683ad13d500762de86d3001e3df417d82fd0b6219745048a51003a2662027c509009101360978d908093001c0294043855a1e3c45140319ee23af421f84730c861e92009c5bd0cae1b4c01886cb0002004c04d8ca28063195c3698eec802b4a3c94b800f801e2a643a9800f897e16dc0ce800f0ada0054021804d0dee0b844c589a7049e00c2021c22b00910056007819d002a08ac021804d136a1a4c068898b1352137c315824f0f5e3b2c20b89a4809b12fc2db82fd0ded010e00a8223097e190c02182fd014a227c5808ddf240d010e00a822d045612fc0218657097e16dc34b895302a2016c00340498ada1a4c2cd81af05ca012200ac00f033a15b434984bf0b6e1bdc17080150b3606bc024c0490d3a17e42fd80390162024439887770a92472c1c48dcc809306bc2cd86930f621ea438c87771aaa433c8e5860101220fcc8c34015802a12fc32b91c702a1005625f85b70cae471c021804d0d2e1f2c0b181930b0e18dc72b852d02860914035801901b23062007c007238a12fc2db800f002a1f2c0278048817318ec4148056809f482c6f28353027205b457480ed1859005600a8856809327ec4d68a95034a2a3a00ac4bf001e18e4054841d01b60f1a007d09705c2471425f85b70cbe06740268697002a27ec1278637034e010c0d5819f078e22a41a1834f01ca02e40bf892510562a5483f85950ca6068400789870a223bec71484f88087010c024823d25c2013a0d5c6970b6e12fc32f801510ae016e1c987cb00b6249200ad1c5033a25540d3801480b7016c0db81b3040620320d3c3531d15051e72b8e550a22344c50b40d585ba09040a38cac8133194c11587ab01aa1dfc29e8098834b44443aa870c8343194c0b3829a833b013422e804d1435040e23a806d083a4934741403581f200d2029c93d00a606ac0da4053834e014a054c4890001014e49381a1128e165c7dd82eb0f7234fc0298ec3125d014e49381a1128e165c7dd87bd0eee00b4029890d1baa44b429f851112460a74262863b02064a72029c19d123206ec34c89270342251c2cb8fbb0f721b743dd8723005a014c4918f6314524b4c4a2822302ca0b4c0e680a9248e131a029c02d127a131c24f8053126906760d089470b2e) (ReplayFast.packedGroup 6 0x17c246805480031cb40008e07007900fe2a7856303de007a01eca83015e29ca01cc6970cae0552006c00d014100be00681d2804f00341464025801a1baa011c00d0db5007e00682dc803b003454c4017804a01c4959401385be003602c800d11160034009801700b200341288695033e00f200bc059001a0b4431d8017058601b200bc06f1fa2003402c82d10472090400b868d1b3e0bec0568be6802f01640f0800d809a003402e8f83021a016431d8695000e196c07981770222005c2c58143003a162c02c863b0d2a196c0798fd100de02c401786ab0dca00a400f8bbe803b3f440378695240600740478083045a2a6c0dc8a18803f016431d8fd120c23d1c81f81090dda438487a4017803e003402c863b0d2a0434003865b01e6044403a807b02ee3e0c7e8806f004e00bc00b867900463d1c81f8d2900723fe45f392c12002480c1418149023e3caa01cc06f1fa2003401380231e8e34a481f801f021a001c34a80590c76196c0bb802f002e19e402e86a1007e09f40a18645200216d40ff92031126047c5f44023803e009c006810d000e1a5402c863b0cb605dc01780170cf203cc088807d00ba3e0c7e8806f17861a840a18593007201042038bc700fe16144528043004501060038fd100de1a5425d801d00b602aa01cc00700b23f44037869525820a1c31189db09fe0dec1ab8dc5003a02aa017c04501022f0a00bc00d00ba0434003865b005e398400b80590c761a54079811100ea05dc7c18fd100de1a14569810317862f2c35081430ba6369401c85b50b6601041a68241080e02ec04f4039894a231a017c0590c76463c19f8685009e3fe2013c00d021a001c32d80590c761a54244819f083a276c01391b104d609a43448dbd0f49009e006810d000e122402e80590c761a540148e831ff23eba011cfd100de031200fc02700b10036006801f00de2f542a2858b22e1007e0378fd1001a34a402c863b0d2a012432d802901ce2ef4022801e801b022c0118fd1183201bc5e89053005e005c81f8053009204ac00680fa805f016434a80290091008e045809317ce30ec02c863b00de15147fc854b0b1601dc046884900c6008c017803909120122049c08b0345020e0378961001e020a045c059004e022c049806f12c1024e0458fd1045a2862045c6d300a6022c047cfd100de25c41168a8281173f4403780072406020c11681ad15360d64158813b1c56293c3e080a52489020e7e8806f12ea25e4444895c8103196c34a8489025101de0378695011e35a42c580f880e7017c03182e1112616bc068922c808706b42cb82ad00861c2428880b91b7901be4e4805880cb099c032406d8da6195c4bf406b9e72030a02dce1b03f500f6013869505a2094401e80a2809f09cc6de40138d3218d47e8823b00b2009c168888b2196013c093903f1e8e448469491652406004a02cc01900a5013e168888b019e2f0a026c6d30099004e15c8be700de0b0408f8019007a001c0cf865b22f2108c07380131e5d0136013810a80831964286403f8c76065a01ec6630cf6013201cce83014500762dd801c806b173c2ec806880671b5c42240318202028a017c33d222e0cea016c26b021d00a60cf826f09ed009e024864124b618ec34a80450cb619fc01f8021802e126c2528a2e803b044c01a400f801e001a00dd03f1aea3f9200ac08b00ed004e048804f019a057403540098c22186c23b40058cb6024a001cc57000a31d4001800908522fec0248449002a34240098d01086e10ec686905506de014c5158c8b017a01bc229811f051a3f740724013802a3424024800317f60024214800518ea00f40098d0d0202117c2438d0307420c5400d40158092000c5fd8009085202dc00a8d0100263434080845f090e016c681817d0c5e0e7c24b8c8a802b01245fd8003090a12ec029401397f60024214800518ea0c9400a8cd1016a004c00e8ceb01fe00840a78d0308a20c543a28c8b073e3d12010cd11031606146548cbb04ee2c3a00ecbfb016a2dec0c88189030634446548cbb03b204d4105813f1b250056009818d002a33aa009c0090852001463a803d17e61d7c1b58012802b063c0c38181195232ec13b80151cd5006e1b4832714021d0c0be875100b60fec05a822f02e100266458f4700be019c81c800900aa0122004c2811915000e6878b7b000600b40048429086e10e421890551a02322c0038bfb018201bc224801d1a060a34088839f1096006c3a5811b0065007606f816a801300b40018b7b000e196c0944003800a070c687802d000e11d40368d0d000a31d401e8bfb191601bc01090a306ea34241b784830eb61d7c37886f501d2000c0048e0d20ba05f400e8c1101fe2b0a010cd0d1a023a0c2168016800b00147f28c56800b2dec01080051a0611c423680270852315c6ad80bf0c7603ac34140278042005c0138031087d009e0108d0d089200a4013839f041200e46844027800a340c18b83750042343422487a50672190c0138d0906de120c3ad802f211a2fea013c0051a060dd418b83390f4a190c0108377005e1d6c0138bfa805f00bc687802d182200146818471089200a4378876f012e12dc64581f70d5a045c041879a800b0084686802f089200a41a1836509061d6c3a48169068e340418980051a120df401c83c7067100e61d38bfa800b)))) (q (q (ReplayFast.packedGroup 5 0x23c0088303006e307a014c0290073004460e8017002207745de40298006011c04f8017002200a402c917f0071011e001809f002e004403f806b008d00b61808c1e8053005c008800300ea01ac05a401780a60064016801f0d32094402080068027004460e8055002601540088003002e007c0df825100522ef42ad85630aa6000c0ad81230195005e02a855b0ac6000c5ee815b002d0156008802d03aa2ef201fc01100730c044498c1e805b004460e40298cf2025c09b4023817e19e4051401180a6001c02980190006196c008809f004600f407340118cb6014c00c863b0022000c01c8079004a10742448e83033e00a40af802d04a611a404280e501a100e602980111616009400180190c7609d40848699003e036404d8087004d008e001809f0129004602980190c762f5413a802317ba014c00c8bd504ea09bc13e8aa90c76000c01380a7002200e426085be8073000c022819f0212035c04583ae8047000c01c803280371a6401f400586020352001c0530036015400c80050006008c02b821f0262309a02bc275184d006e00d8053003218ec024865b00ae015400280231639006e0298019000609bc02a80050046309a002c0050112012200ac65b00910016001906101b6001402a8023043e1a6402c80490cb60192002c0db0006418402c825d0c7609f400f81c5000a003c011816f1126006c341868719e232ac32c922b002a330409980ee801f003c08640058006007c0608005021a16e432b86970362016431d82fd238e3c3c0a181df04390016001906100b218ec01180050091036e00180450091035e81f8feb10d612d2001c0550005019631d806500ad03560968052811313dc012406b983a2ef404481e900d5000e0118002803b492c00e405180a20072039c0730039005e00b801c806b00d400e403380660072069c139003903460cc801c808f011c00e402b80560072042c0850039033e8fb801c819b1b1c00e40cb8d8a0072062c401003902fe097801c817b056400e40b982ae007205bc0db00390136026801c816b0dfc00e40b181960072057c16100390046008801c815b049400e409b81360072055d271003902a63eb801c814f460c00e40a59c0e0072051d0ef00390286071801c813f11bc00e40999c6e007204bc5290039008e2de80228127148c00e408f8dae0072046c5e50039022e2f1801c8107176400e40818b9e007203fc5af003901de2d6801c80eb16ac00e40718b060072037c581003901b611a801c80c717a400e405d880a007202dc3fd003901560078052809f196c0ed404d8b02052a00ec7530039010e2b2923c8083067c012403d80ce) (ReplayFast.packedGroup 4 0x1646c88255233e0012004c00500be002400f90bf1786019c02c82a70012007c08080d90c76000c0198013000a017c85f8031007a4a740458097041a0342009c00300de0082004c00909220092004c05300b20a9c00280090232004a004c053000601c400480068027012c012401180a6000c03f80770191002602c82a70c760014001865b007a4a7407680810012050a006cf57005d001600b801100060034029801922fe00e401480130aae158430e8027003a02c4067805b015e0f9c43787f3000e03b4002401d802600340088c2301121e02009c011177a005c0298023006a000c0388013005a01a401c80190022030c84680c5019a007433c8093007500d6014801700a600648bf803e805b00a400b8053003245fc001802c804700a400b8053003245fc0018023005b01fc01f40238072005c029801922fe000c0388013002201a41cb8395012230745de802f00460132014c00d00060292006c017000600a4047805922fe0034036803e801b000c0148059006e005c8bf808f0026004460e8bbd001a00b401782a5054e19e401f8051016e009a016c63b011e1874133803501720424260400d802e00445de8c1d03c645fc001808f0ac2156403580cd0cf2024c01d802f001a095403080ad015201cc0164037802e01648bf80030052)) (q (ReplayFast.packedGroup 3 0x2c5e180590006007c13980d28017001c0008059000a000c4498301001602fc24b8bc480170054001802700de001402c863b01e605dc0594007801e0012000c00100a6001c00480590c760014001865b253a1a0c0418093013600ec040808d00e6002c18081170236047c021882e8017000c02c863b253a196c341808b011a024c01d80090136001400580c7022a467c05d400b8006016431d929d0cb61a0c045808d0012026c04980050016047404e804e8017196c02c863b000a02ec00581768003004c002800d00a6004c00f80050006000408f811d178a02644494001802601140018bc90002029c01340139786) (q (ReplayFast.packedGroup 2 0x6000800508a6009c002800900020304088807d0016000c03d800d0056037405e8175211e028400380a700ba02ac2608010801b000400580590006027c0318ab304fa006a005c00500020304088807d0006009c03783b28003001c00080030016027c33d81950049002e02c863b000a00540bb80070002) (ReplayFast.packedGroup 0 0x590002094434c80410091)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31868 : (runProg 6 (evenMask 217) (s31868,get4 s31868 0) p31868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h109 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u46 (R u16 (R u14 Z656 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z665 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z667 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z668 14) 16) 46)
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1156,(R Z5502 u91 91),Z1156,Z1156⟩,⟨Z2066,(R (R Z6862 u6 6) u64 64),Z2066,Z2066⟩,(R u57 Z2927 57)⟩,⟨⟨Z257,Z4498,Z257,Z257⟩,⟨Z1335,(R (R (R Z5818 u48 48) u109 109) u112 112),Z1335,Z1335⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z7333 u13 13) u30 30),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6238 u13 13),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2646,(R (R Z7747 u30 30) u64 64),Z2646,Z2646⟩,Z3495⟩,⟨⟨(R u4 Z976 4),Z5188,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6594,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2782 117),Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5579,Z1181,Z1181⟩,⟨(R u121 Z2119 121),(R (R Z7062 u10 10) u13 13),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z322,Z4574,Z322,Z322⟩,⟨(R u32 Z1399 32),Z5862,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z7512 u30 30),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3199⟩,⟨⟨Z748,(R Z4936 u15 15),Z748,Z748⟩,⟨(R u65 Z1703 65),Z6354,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2694 124),(R Z7822 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3568⟩,⟨⟨(R u68 Z1013 68),(R (R Z5270 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z6654,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2819 53),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1230 u96 96),(R (R Z5710 u48 48) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2185 u110 110),(R (R Z7117 u10 10) u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z418 65),(R Z4634 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z6038 u13 13),Z1485,Z1485⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7604 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3246⟩,⟨⟨Z864,(R (R (R Z5037 u15 15) u48 48) u112 112),Z864,Z864⟩,⟨Z1764,Z6418,Z1764,Z1764⟩,(R u53 Z2728 53),Z3620⟩,⟨⟨(R u117 Z1069 117),(R (R Z5356 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R (R Z6737 u6 6) u10 10),Z1984,Z1984⟩,Z2871,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4390 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1310 u30 30),(R (R Z5769 u48 48) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2221,(R (R Z7171 u10 10) u64 64),Z2221,Z2221⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z491 u78 78),(R (R Z4667 u48 48) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1553,(R Z6138 u10 10),Z1553,Z1553⟩,⟨Z2582,(R Z7686 u64 64),Z2582,Z2582⟩,Z3339⟩,⟨⟨Z915,(R (R Z5108 u48 48) u112 112),Z915,Z915⟩,⟨(R u4 Z1822 4),Z6498,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2749 117),Z3732⟩,⟨⟨Z1118,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1118,Z1118⟩,⟨Z2020,(R (R Z6796 u6 6) u30 30),Z2020,Z2020⟩,Z2901,(R Z4106 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4194 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1161,(R (R Z5535 u48 48) u112 112),Z1161,Z1161⟩,⟨(R Z2078 u112 112),(R (R Z6882 u6 6) u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z275 u78 78),(R Z4522 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1339,(R Z5837 u109 109),Z1339,Z1339⟩,⟨(R u124 Z2271 124),(R (R Z7359 u13 13) u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3104 124)⟩,⟨⟨Z639,Z4732,Z639,Z639⟩,⟨(R u32 Z1611 32),(R (R Z6254 u13 13) u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R (R Z7758 u30 30) u64 64),Z2660,Z2660⟩,Z3527⟩,⟨⟨(R u4 Z984 4),Z5207,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,(R u117 Z2786 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1187 32),(R Z5664 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2136,(R Z7083 u10 10),Z2136,Z2136⟩,(R u57 Z2951 57)⟩,⟨⟨Z329,(R Z4592 u109 109),Z329,Z329⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5968 u6 6) u13 13),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R Z7530 u30 30) u64 64),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z752 u80 80),(R (R Z4960 u15 15) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,(R u124 Z2703 124),Z3585⟩,⟨⟨Z1023,(R (R Z5293 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1966,(R Z6672 u64 64),Z1966,Z1966⟩,(R u117 Z2833 117),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4338 u91 91) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R Z5730 u109 109),Z1235,Z1235⟩,⟨Z2189,(R Z7122 u10 10),Z2189,Z2189⟩,Z2999⟩,⟨⟨(R u65 Z427 65),(R (R Z4650 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨(R Z2452 u112 112),(R Z7643 u30 30),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3258⟩,⟨⟨Z890,(R Z5046 u15 15),Z890,Z890⟩,⟨Z1790,(R Z6446 u64 64),Z1790,Z1790⟩,(R u53 Z2736 53),Z3642⟩,⟨⟨(R (R Z1100 u6 6) u30 30),Z5388,(R (R Z1100 u6 6) u30 30),(R (R Z1100 u6 6) u30 30)⟩,⟨Z2004,(R (R Z6745 u6 6) u10 10),Z2004,Z2004⟩,(R Z2881 u64 64),(R Z4050 u15 15)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4396 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1316,Z5782,Z1316,Z1316⟩,⟨Z2225,Z7220,Z2225,Z2225⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4671 u48 48) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u32 Z1558 32),(R Z6162 u10 10),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2602,(R Z7695 u30 30),Z2602,Z2602⟩,Z3353⟩,⟨⟨Z938,Z5146,Z938,Z938⟩,⟨(R u4 Z1831 4),Z6526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2753,Z3738⟩,⟨⟨Z1122,(R (R Z5456 u91 91) u109 109),Z1122,Z1122⟩,⟨Z2025,(R Z6820 u6 6),Z2025,Z2025⟩,Z2905,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4214,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R (R (R Z5559 u48 48) u109 109) u112 112),Z1165,Z1165⟩,⟨(R Z2082 u112 112),(R (R Z7000 u30 30) u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2935 121)⟩,⟨⟨Z281,Z4534,Z281,Z281⟩,⟨Z1347,(R (R Z5842 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u124 Z2284 124),(R (R Z7397 u13 13) u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4920 u15 15),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6270 u13 13),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z7768 u30 30) u64 64),Z2666,Z2666⟩,Z3534⟩,⟨⟨(R u4 Z990 4),Z5233,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),(R Z6626 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2805,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4286 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1209,(R (R Z5687 u48 48) u112 112),Z1209,Z1209⟩,⟨Z2166,(R Z7093 u10 10),Z2166,Z2166⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z366 68),Z4606,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R Z5990 u6 6) u30 30),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2415,(R Z7577 u64 64),Z2415,Z2415⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z756 u80 80),(R Z4975 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1746,Z6394,Z1746,Z1746⟩,(R u124 Z2710 124),Z3594⟩,⟨⟨(R u117 Z1053 117),Z5302,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,(R Z6708 u64 64),Z1973,Z1973⟩,(R u117 Z2843 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4350 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1268 121),(R (R Z5736 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R (R Z7128 u10 10) u30 30),Z2198,Z2198⟩,(R u57 Z3013 57)⟩,⟨⟨Z436,(R (R Z4655 u48 48) u112 112),Z436,Z436⟩,⟨Z1533,(R Z6100 u64 64),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7651 u30 30) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3263⟩,⟨⟨Z897,(R Z5065 u109 109),Z897,Z897⟩,⟨Z1803,Z6458,Z1803,Z1803⟩,(R u117 Z2740 117),Z3690⟩,⟨⟨Z1107,(R (R Z5399 u48 48) u112 112),Z1107,Z1107⟩,⟨Z2009,(R (R Z6767 u6 6) u13 13),Z2009,Z2009⟩,Z2891,(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4406,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1322,(R (R Z5797 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2235,Z7242,Z2235,Z2235⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z540 u91 91),Z4678,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1566,(R Z6194 u30 30),Z1566,Z1566⟩,⟨Z2610,(R Z7704 u64 64),Z2610,Z2610⟩,Z3382⟩,⟨⟨Z956,(R (R (R Z5165 u48 48) u109 109) u112 112),Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z6538 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2757 53),Z3756⟩,⟨⟨Z1126,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1126,Z1126⟩,⟨Z2029,(R (R Z6829 u6 6) u30 30),Z2029,Z2029⟩,Z2909,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R (R Z5568 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2093 57),(R (R Z7056 u10 10) u13 13),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2939 121)⟩,⟨⟨Z309,(R (R Z4562 u48 48) u112 112),Z309,Z309⟩,⟨Z1364,(R (R Z5848 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u46 Z2354 46),Z7495,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z744,(R (R (R Z4930 u15 15) u48 48) u112 112),Z744,Z744⟩,⟨(R u65 Z1692 65),(R Z6286 u13 13),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z7795 u64 64),Z2678,Z2678⟩,Z3540⟩,⟨⟨(R u68 Z1006 68),(R (R Z5261 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6642,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2809 53),Z3833⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨Z1218,(R (R Z5692 u48 48) u112 112),Z1218,Z1218⟩,⟨Z2178,(R Z7107 u10 10),Z2178,Z2178⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4622 u48 48) u109 109) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R Z6006 u6 6),Z1476,Z1476⟩,⟨Z2444,(R Z7587 u64 64),Z2444,Z2444⟩,Z3242⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z6406,Z1760,Z1760⟩,(R u53 Z2723 53),Z3614⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R (R Z6721 u6 6) u30 30),Z1977,Z1977⟩,(R u117 Z2847 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4366 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z7146 u10 10),Z2216,Z2216⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z482,(R (R Z4659 u48 48) u112 112),Z482,Z482⟩,⟨(R Z1548 u96 96),(R Z6126 u10 10),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,Z7657,Z2560,Z2560⟩,(R u124 Z3301 124)⟩,⟨⟨Z908,(R (R Z5081 u48 48) u112 112),Z908,Z908⟩,⟨Z1815,Z6486,Z1815,Z1815⟩,(R u117 Z2744 117),Z3719⟩,⟨⟨Z1114,Z5410,Z1114,Z1114⟩,⟨Z2013,(R (R Z6776 u6 6) u13 13),Z2013,Z2013⟩,Z2896,(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4474,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1329,Z5805,Z1329,Z1329⟩,⟨Z2239,(R Z7264 u64 64),Z2239,Z2239⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,Z6206,Z1594,Z1594⟩,⟨Z2634,(R Z7735 u30 30),Z2634,Z2634⟩,Z3427⟩,⟨⟨(R Z968 u91 91),(R (R Z5177 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2762 53),Z3780⟩,⟨⟨Z1135,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1135,Z1135⟩,⟨(R (R Z2055 u8 8) u48 48),(R (R Z6846 u6 6) u30 30),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u57 Z2916 57),(R (R Z4162 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1157,(R Z5505 u91 91),Z1157,Z1157⟩,⟨Z2068,(R Z6863 u6 6),Z2068,Z2068⟩,(R u57 Z2928 57)⟩,⟨⟨Z258,Z4506,Z258,Z258⟩,⟨Z1336,(R (R (R Z5819 u48 48) u109 109) u112 112),Z1336,Z1336⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R Z7342 u13 13) u64 64),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6242 u13 13),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2648,(R (R Z7753 u30 30) u64 64),Z2648,Z2648⟩,Z3501⟩,⟨⟨(R u4 Z978 4),Z5189,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z6598 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2783 117),Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4250,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z5583,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z7065 u10 10) u13 13),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z323,Z4582,Z323,Z323⟩,⟨(R (R Z1418 u12 12) u60 60),Z5868,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u46 Z2365 46),Z7515,(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R Z3205 u110 110)⟩,⟨⟨Z749,(R (R (R Z4945 u15 15) u48 48) u112 112),Z749,Z749⟩,⟨Z1706,Z6358,Z1706,Z1706⟩,⟨(R u124 Z2697 124),(R Z7831 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3575⟩,⟨⟨(R u68 Z1015 68),(R (R Z5278 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6662,Z1954,Z1954⟩,(R u53 Z2820 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4326 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1232 u96 96),(R (R Z5718 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2186,(R (R Z7118 u10 10) u30 30),Z2186,Z2186⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z421 65),(R Z4642 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z6050,Z1487,Z1487⟩,⟨(R (R Z2449 u109 109) u112 112),Z7637,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3247⟩,⟨⟨Z882,(R (R (R Z5038 u15 15) u48 48) u112 112),Z882,Z882⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,(R u53 Z2729 53),Z3633⟩,⟨⟨Z1070,(R (R Z5366 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1986,(R (R (R Z6738 u6 6) u10 10) u30 30),Z1986,Z1986⟩,Z2872,Z3930⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4393 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1311 u10 10) u30 30),(R (R Z5770 u48 48) u112 112),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2222,(R (R Z7172 u10 10) u64 64),Z2222,Z2222⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z492 u78 78),(R (R Z4668 u48 48) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1554 32),(R Z6142 u10 10),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z7687 u64 64),Z2585,Z2585⟩,Z3341⟩,⟨⟨Z916,Z5114,Z916,Z916⟩,⟨(R u4 Z1825 4),Z6500,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2750 117),Z3733⟩,⟨⟨Z1119,(R Z5429 u91 91),Z1119,Z1119⟩,⟨Z2022,(R Z6803 u6 6),Z2022,Z2022⟩,Z2902,(R Z4116 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4198,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1162,Z5540,Z1162,Z1162⟩,⟨Z2079,(R (R Z6883 u6 6) u64 64),Z2079,Z2079⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z276 u78 78),(R (R Z4526 u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1340,(R (R Z5838 u48 48) u112 112),Z1340,Z1340⟩,⟨(R u124 Z2276 124),(R (R (R Z7361 u13 13) u30 30) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3105⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4904 u15 15),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z6256 u13 13) u30 30),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2661,(R Z7760 u30 30),Z2661,Z2661⟩,Z3528⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6610,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2787 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1191 32),(R (R Z5665 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 Z2141 46),(R Z7084 u10 10),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z2952 57)⟩,⟨⟨Z330,(R (R Z4594 u48 48) u112 112),Z330,Z330⟩,⟨Z1447,(R Z5974 u6 6),Z1447,Z1447⟩,⟨Z2401,(R Z7538 u64 64),Z2401,Z2401⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z753 u80 80),(R (R Z4961 u15 15) u91 91),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1738,Z6370,Z1738,Z1738⟩,(R u124 Z2706 124),Z3589⟩,⟨⟨(R u53 Z1027 53),(R (R Z5294 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6682,Z1969,Z1969⟩,(R u117 Z2834 117),Z3874⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R Z4342 u48 48) u91 91) u112 112),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5732 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,(R Z7123 u10 10),Z2190,Z2190⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4651 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,Z6074,Z1498,Z1498⟩,⟨Z2507,(R Z7646 u30 30),Z2507,Z2507⟩,Z3259⟩,⟨⟨Z891,(R Z5050 u15 15),Z891,Z891⟩,⟨Z1797,(R Z6448 u64 64),Z1797,Z1797⟩,(R u117 Z2737 117),Z3644⟩,⟨⟨Z1103,(R (R (R Z5390 u48 48) u109 109) u112 112),Z1103,Z1103⟩,⟨Z2005,(R (R Z6746 u6 6) u10 10),Z2005,Z2005⟩,Z2882,(R Z4054 u15 15)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4398,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1317,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1317,Z1317⟩,⟨Z2226,Z7221,Z2226,Z2226⟩,(R u124 Z3088 124)⟩,⟨⟨Z523,(R (R Z4672 u48 48) u112 112),Z523,Z523⟩,⟨(R u32 Z1560 32),(R (R Z6166 u10 10) u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2607,(R (R Z7696 u30 30) u64 64),Z2607,Z2607⟩,Z3355⟩,⟨⟨Z944,(R (R Z5150 u48 48) u112 112),Z944,Z944⟩,⟨(R u4 Z1833 4),(R Z6530 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2754 53),Z3739⟩,⟨⟨Z1123,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1123,Z1123⟩,⟨Z2026,(R Z6821 u6 6),Z2026,Z2026⟩,Z2906,(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R Z5564 u109 109),Z1172,Z1172⟩,⟨Z2083,(R Z7021 u64 64),Z2083,Z2083⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4546,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1349,(R (R Z5843 u48 48) u112 112),Z1349,Z1349⟩,⟨(R Z2290 u112 112),Z7490,(R Z2290 u112 112),(R Z2290 u112 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z651 u109 109),(R Z4925 u15 15),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,(R Z6274 u13 13),Z1659,Z1659⟩,⟨Z2667,(R Z7775 u64 64),Z2667,Z2667⟩,Z3536⟩,⟨⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R Z6628 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2806,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1211,(R (R Z5688 u48 48) u112 112),Z1211,Z1211⟩,⟨Z2171,(R (R Z7094 u10 10) u64 64),Z2171,Z2171⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z367 68),Z4613,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5992 u6 6) u30 30),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2418,Z7580,Z2418,Z2418⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z4978 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,(R Z6398 u64 64),Z1749,Z1749⟩,Z2715,Z3595⟩,⟨⟨(R u117 Z1056 117),Z5308,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),(R Z6710 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 Z2844 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4354 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1270 121),(R (R Z5737 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R (R Z7131 u10 10) u30 30),Z2207,Z2207⟩,(R u57 Z3014 57)⟩,⟨⟨Z469,(R (R Z4656 u48 48) u112 112),Z469,Z469⟩,⟨Z1535,(R Z6102 u10 10),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7652,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u124 Z3291 124)⟩,⟨⟨Z899,(R (R Z5066 u48 48) u112 112),Z899,Z899⟩,⟨Z1808,Z6460,Z1808,Z1808⟩,(R u117 Z2741 117),Z3691⟩,⟨⟨Z1108,(R (R Z5401 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2010,(R (R Z6768 u6 6) u13 13),Z2010,Z2010⟩,Z2893,(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4414,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1325,(R (R Z5798 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2236,(R Z7247 u64 64),Z2236,Z2236⟩,(R u124 Z3093 124)⟩,⟨⟨Z541,Z4686,Z541,Z541⟩,⟨Z1568,Z6198,Z1568,Z1568⟩,⟨Z2611,(R Z7731 u64 64),Z2611,Z2611⟩,Z3385⟩,⟨⟨(R Z964 u91 91),(R (R Z5172 u48 48) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6542 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2758 53),Z3757⟩,⟨⟨Z1127,(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),Z1127,Z1127⟩,⟨Z2030,(R (R Z6839 u6 6) u30 30),Z2030,Z2030⟩,Z2910,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,(R (R Z5570 u48 48) u112 112),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R (R Z7057 u10 10) u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2940 121)⟩,⟨⟨Z315,(R (R Z4564 u48 48) u112 112),Z315,Z315⟩,⟨Z1367,(R (R Z5849 u48 48) u112 112),Z1367,Z1367⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z7502 u30 30),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3158⟩,⟨⟨Z745,(R Z4932 u15 15),Z745,Z745⟩,⟨(R u65 Z1694 65),(R (R Z6290 u13 13) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z7796 u64 64),Z2679,Z2679⟩,Z3543⟩,⟨⟨(R u68 Z1008 68),Z5263,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z6646,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2810 53),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4310,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1221,Z5693,Z1221,Z1221⟩,⟨Z2182,(R (R Z7108 u10 10) u30 30),Z2182,Z2182⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4624 u48 48) u109 109) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1478,(R Z6010 u6 6),Z1478,Z1478⟩,⟨Z2445,(R (R Z7596 u30 30) u64 64),Z2445,Z2445⟩,Z3243⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z6410 u30 30),Z1761,Z1761⟩,(R u53 Z2724 53),Z3615⟩,⟨⟨(R u117 Z1064 117),(R Z5326 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1979,(R Z6725 u6 6),Z1979,Z1979⟩,(R u117 Z2848 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4368 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1282 u91 91),(R (R Z5754 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,(R Z7150 u10 10),Z2217,Z2217⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z487 u78 78),(R (R Z4660 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6129 u10 10) u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2575,(R Z7659 u64 64),Z2575,Z2575⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z911,Z5087,Z911,Z911⟩,⟨Z1816,(R Z6490 u64 64),Z1816,Z1816⟩,(R u117 Z2745 117),Z3725⟩,⟨⟨Z1115,Z5411,Z1115,Z1115⟩,⟨Z2014,(R (R Z6777 u6 6) u13 13),Z2014,Z2014⟩,Z2897,(R Z4098 u15 15)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4486 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,Z5809,Z1330,Z1330⟩,⟨Z2240,Z7269,Z2240,Z2240⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z580 68),Z4694,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1595,Z6210,Z1595,Z1595⟩,⟨Z2635,(R Z7739 u30 30),Z2635,Z2635⟩,Z3430⟩,⟨⟨(R Z969 u91 91),Z5182,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z6568 u30 30) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2763 53),Z3784⟩,⟨⟨Z1146,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1146,Z1146⟩,⟨(R (R Z2056 u8 8) u48 48),(R (R (R Z6847 u6 6) u30 30) u64 64),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u57 Z2918 57),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4188,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1158,(R Z5508 u91 91),Z1158,Z1158⟩,⟨Z2072,(R Z6871 u6 6),Z2072,Z2072⟩,(R u57 Z2929 57)⟩,⟨⟨Z264,Z4514,Z264,Z264⟩,⟨Z1337,(R (R (R Z5821 u48 48) u109 109) u112 112),Z1337,Z1337⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7347 u13 13),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z595 u80 80),Z4714,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1603 u96 96),(R Z6246 u13 13),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2649,(R Z7756 u30 30),Z2649,Z2649⟩,Z3503⟩,⟨⟨(R u4 Z980 4),Z5192,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6600 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2784 117),Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1184 32),Z5586,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),(R (R Z7066 u10 10) u13 13),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z327,Z4586,Z327,Z327⟩,⟨(R u124 Z1435 124),(R (R Z5958 u6 6) u10 10),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z7522 u30 30),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3206⟩,⟨⟨Z750,(R Z4951 u15 15),Z750,Z750⟩,⟨Z1712,(R Z6362 u30 30),Z1712,Z1712⟩,⟨(R u124 Z2700 124),(R Z7841 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3577⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6666,Z1957,Z1957⟩,(R u53 Z2821 53),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4330 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1233 u96 96),Z5723,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2187 u110 110),(R Z7119 u10 10),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z422 65),(R Z4644 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,Z6054,Z1495,Z1495⟩,⟨(R (R Z2450 u109 109) u112 112),Z7640,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3256⟩,⟨⟨Z885,(R (R (R Z5040 u15 15) u48 48) u112 112),Z885,Z885⟩,⟨Z1782,Z6430,Z1782,Z1782⟩,(R u53 Z2732 53),Z3637⟩,⟨⟨Z1076,(R (R Z5375 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1995,(R (R Z6739 u6 6) u10 10),Z1995,Z1995⟩,Z2878,Z3954⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4394 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1313 u10 10) u30 30),(R (R Z5772 u48 48) u112 112),(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨Z2223,(R Z7205 u30 30),Z2223,Z2223⟩,(R u124 Z3085 124)⟩,⟨⟨Z493,(R (R Z4669 u48 48) u112 112),Z493,Z493⟩,⟨(R u32 Z1555 32),(R Z6150 u10 10),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2599,(R Z7691 u30 30),Z2599,Z2599⟩,Z3351⟩,⟨⟨Z917,(R (R Z5131 u48 48) u112 112),Z917,Z917⟩,⟨(R u4 Z1827 4),Z6502,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2751 117),Z3735⟩,⟨⟨Z1120,(R Z5430 u91 91),Z1120,Z1120⟩,⟨Z2023,(R Z6806 u6 6),Z2023,Z2023⟩,Z2903,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4206,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1163,(R (R Z5544 u48 48) u112 112),Z1163,Z1163⟩,⟨(R Z2080 u112 112),Z6904,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z4528 u48 48) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1343,(R (R Z5839 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u124 Z2278 124),(R (R Z7387 u13 13) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4914 u15 15) u48 48) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6258 u13 13),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2663,(R (R Z7762 u30 30) u64 64),Z2663,Z2663⟩,Z3530⟩,⟨⟨(R u4 Z987 4),(R Z5221 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6618,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2788 117),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4274,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1197 32),(R (R Z5673 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u46 Z2147 46),(R (R Z7085 u10 10) u30 30),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2953 57)⟩,⟨⟨Z332,(R (R Z4596 u48 48) u112 112),Z332,Z332⟩,⟨(R Z1469 u30 30),(R Z5982 u6 6),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2412,(R Z7568 u30 30),Z2412,Z2412⟩,Z3211⟩,⟨⟨(R Z754 u80 80),(R (R Z4965 u15 15) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,Z6374,Z1743,Z1743⟩,(R u124 Z2707 124),Z3591⟩,⟨⟨(R u53 Z1032 53),(R (R Z5296 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1971 u110 110),(R Z6688 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2835 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1242 57),(R (R Z5733 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z7126 u10 10),Z2194,Z2194⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4653 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z6082,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7649 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3260⟩,⟨⟨Z892,(R Z5052 u15 15),Z892,Z892⟩,⟨Z1799,Z6450,Z1799,Z1799⟩,(R u117 Z2738 117),Z3647⟩,⟨⟨Z1104,(R (R Z5397 u48 48) u112 112),Z1104,Z1104⟩,⟨Z2007,(R (R (R Z6747 u6 6) u10 10) u64 64),Z2007,Z2007⟩,(R Z2883 u64 64),(R Z4056 u15 15)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4402,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,(R Z5794 u109 109),Z1319,Z1319⟩,⟨Z2230,(R Z7226 u64 64),Z2230,Z2230⟩,(R u124 Z3090 124)⟩,⟨⟨Z526,Z4674,Z526,Z526⟩,⟨(R u32 Z1562 32),(R (R Z6168 u10 10) u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2608,Z7699,Z2608,Z2608⟩,Z3357⟩,⟨⟨Z947,(R (R Z5158 u48 48) u112 112),Z947,Z947⟩,⟨(R u4 Z1834 4),(R Z6532 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2755 53),Z3741⟩,⟨⟨Z1124,(R Z5462 u91 91),Z1124,Z1124⟩,⟨Z2027,(R Z6823 u6 6),Z2027,Z2027⟩,Z2907,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4226 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,(R (R Z5566 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u57 Z2086 57),(R Z7026 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z4548,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1358,(R (R Z5845 u48 48) u112 112),Z1358,Z1358⟩,⟨(R Z2321 u13 13),(R Z7491 u30 30),(R Z2321 u13 13),(R Z2321 u13 13)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z742,(R Z4926 u15 15),Z742,Z742⟩,⟨(R u1 Z1663 1),(R Z6282 u13 13),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z7781 u64 64),Z2670,Z2670⟩,Z3538⟩,⟨⟨(R u68 Z1002 68),(R (R Z5251 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z6630,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2807 53),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4294,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1212,(R (R Z5689 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2176,(R Z7096 u10 10),Z2176,Z2176⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1473 u13 13),(R Z5998 u6 6),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2423 u15 15) u48 48),Z7582,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z6400 u64 64),Z1750,Z1750⟩,(R u53 Z2721 53),Z3596⟩,⟨⟨(R u117 Z1058 117),Z5309,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u110 110),(R Z6712 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2845 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4362 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),Z5745,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R (R Z7135 u10 10) u30 30),Z2210,Z2210⟩,(R u57 Z3015 57)⟩,⟨⟨Z470,(R (R Z4657 u48 48) u112 112),Z470,Z470⟩,⟨Z1544,(R (R Z6106 u10 10) u13 13),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7653,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3292⟩,⟨⟨Z901,Z5071,Z901,Z901⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,(R u117 Z2742 117),Z3692⟩,⟨⟨Z1110,(R (R Z5402 u48 48) u112 112),Z1110,Z1110⟩,⟨Z2011,(R (R (R Z6769 u6 6) u13 13) u30 30),Z2011,Z2011⟩,Z2894,(R Z4082 u15 15)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4418,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1326,(R (R Z5800 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2237,(R (R Z7256 u30 30) u64 64),Z2237,Z2237⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z543 u91 91),Z4690,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1571,Z6200,Z1571,Z1571⟩,⟨Z2613,(R Z7733 u30 30),Z2613,Z2613⟩,Z3422⟩,⟨⟨Z966,(R (R Z5174 u48 48) u112 112),Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z6546 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2760 53),Z3776⟩,⟨⟨Z1128,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1128,Z1128⟩,⟨Z2033,(R (R Z6841 u6 6) u30 30),Z2033,Z2033⟩,Z2911,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,(R (R Z5571 u48 48) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2112 121),(R (R (R Z7058 u10 10) u13 13) u30 30),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z316,Z4566,Z316,Z316⟩,⟨Z1394,(R (R Z5852 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u46 Z2356 46),Z7503,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z746,(R Z4933 u15 15),Z746,Z746⟩,⟨(R u65 Z1698 65),(R (R Z6292 u13 13) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u60 60),Z7801,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3563⟩,⟨⟨(R u68 Z1010 68),Z5266,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u109 109),(R Z6650 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2817 53),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4312,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1224,Z5696,Z1224,Z1224⟩,⟨(R Z2183 u110 110),(R Z7109 u10 10),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨Z387,(R Z4626 u109 109),Z387,Z387⟩,⟨Z1479,(R Z6022 u6 6),Z1479,Z1479⟩,⟨Z2446,Z7597,Z2446,Z2446⟩,Z3244⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z6414,Z1762,Z1762⟩,(R u53 Z2725 53),Z3617⟩,⟨⟨(R u117 Z1065 117),(R (R Z5333 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1981,(R (R (R Z6732 u6 6) u10 10) u13 13),Z1981,Z1981⟩,Z2859,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4374,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1288,(R (R (R Z5761 u48 48) u109 109) u112 112),Z1288,Z1288⟩,⟨Z2219,(R (R Z7151 u10 10) u64 64),Z2219,Z2219⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z488 u78 78),(R (R Z4665 u48 48) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6130 u10 10) u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z7666 u64 64),Z2576,Z2576⟩,Z3331⟩,⟨⟨Z913,(R (R (R Z5095 u48 48) u91 91) u112 112),Z913,Z913⟩,⟨Z1817,(R Z6492 u64 64),Z1817,Z1817⟩,(R u117 Z2747 117),Z3727⟩,⟨⟨Z1116,Z5414,Z1116,Z1116⟩,⟨Z2016,(R (R (R Z6778 u6 6) u13 13) u64 64),Z2016,Z2016⟩,Z2899,(R Z4100 u15 15)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4488 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1331,Z5816,Z1331,Z1331⟩,⟨Z2241,Z7290,Z2241,Z2241⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z581 68),Z4702,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1599,Z6226,Z1599,Z1599⟩,⟨Z2639,(R (R Z7740 u30 30) u64 64),Z2639,Z2639⟩,Z3489⟩,⟨⟨Z970,Z5185,Z970,Z970⟩,⟨(R u68 Z1857 68),Z6570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2780 117),Z3786⟩,⟨⟨Z1151,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1151,Z1151⟩,⟨Z2059,(R (R Z6855 u6 6) u64 64),Z2059,Z2059⟩,(R u57 Z2920 57),Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4190,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,(R (R Z5525 u48 48) u112 112),Z1160,Z1160⟩,⟨(R Z2077 u112 112),(R (R Z6873 u6 6) u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z2930 121)⟩,⟨⟨Z270,Z4520,Z270,Z270⟩,⟨Z1338,(R (R (R Z5822 u48 48) u109 109) u112 112),Z1338,Z1338⟩,⟨Z2270,(R (R Z7354 u13 13) u30 30),Z2270,Z2270⟩,(R u124 Z3103 124)⟩,⟨⟨Z637,Z4730,Z637,Z637⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6250 u13 13),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,(R Z7757 u30 30),Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u4 Z982 4),Z5206,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6602,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2785 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R (R Z5656 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z2131 u109 109),(R (R (R Z7067 u10 10) u13 13) u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2946⟩,⟨⟨Z328,Z4588,Z328,Z328⟩,⟨(R u124 Z1436 124),(R (R Z5966 u6 6) u13 13),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z7525 u30 30),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,(R Z3207 u110 110)⟩,⟨⟨Z751,(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),Z751,Z751⟩,⟨Z1734,(R Z6364 u30 30),Z1734,Z1734⟩,⟨(R u124 Z2701 124),(R Z7852 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3579⟩,⟨⟨Z1018,(R (R Z5292 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1963,(R Z6670 u64 64),Z1963,Z1963⟩,(R u53 Z2822 53),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4334 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1234 u96 96),(R (R (R Z5725 u48 48) u109 109) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2188 u110 110),(R Z7120 u10 10),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z424 65),(R Z4646 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,Z6068,Z1496,Z1496⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7642 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3257⟩,⟨⟨Z888,(R (R (R Z5041 u15 15) u48 48) u112 112),Z888,Z888⟩,⟨Z1787,Z6442,Z1787,Z1787⟩,(R u53 Z2735 53),Z3641⟩,⟨⟨(R Z1098 u30 30),(R (R Z5383 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1998,(R (R Z6742 u6 6) u10 10),Z1998,Z1998⟩,(R Z2880 u64 64),Z3958⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4395 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1315,(R (R Z5773 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2224,Z7212,Z2224,Z2224⟩,(R u124 Z3086 124)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4670 u48 48) u112 112),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u32 Z1557 32),(R Z6158 u10 10),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2601,(R Z7694 u30 30),Z2601,Z2601⟩,Z3352⟩,⟨⟨Z935,(R (R Z5141 u48 48) u112 112),Z935,Z935⟩,⟨(R u4 Z1828 4),Z6506,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2752 117),Z3737⟩,⟨⟨Z1121,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1121,Z1121⟩,⟨Z2024,(R (R Z6819 u6 6) u30 30),Z2024,Z2024⟩,Z2904,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1164,(R (R Z5552 u48 48) u112 112),Z1164,Z1164⟩,⟨(R Z2081 u112 112),Z6910,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z280 u78 78),Z4530,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1346,(R (R Z5841 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u124 Z2282 124),(R (R Z7396 u13 13) u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4917 u15 15),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6262 u13 13),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2665,(R (R Z7767 u30 30) u64 64),Z2665,Z2665⟩,Z3531⟩,⟨⟨(R u4 Z989 4),(R (R Z5228 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6622,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2789 117),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4282 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1200 32),(R (R (R Z5680 u48 48) u109 109) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2164,(R Z7087 u10 10),Z2164,Z2164⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z361 68),Z4602,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5986 u6 6),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2413,Z7569,Z2413,Z2413⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4972 u15 15) u48 48) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1744,Z6390,Z1744,Z1744⟩,(R u124 Z2709 124),Z3593⟩,⟨⟨(R u53 Z1038 53),(R (R Z5297 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z6706 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2836 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4346 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),(R (R Z5734 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R (R Z7127 u10 10) u64 64),Z2196,Z2196⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4654 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1531,Z6094,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3261⟩,⟨⟨Z895,Z5062,Z895,Z895⟩,⟨Z1802,(R Z6454 u30 30),Z1802,Z1802⟩,(R u117 Z2739 117),Z3684⟩,⟨⟨Z1105,(R (R Z5398 u48 48) u112 112),Z1105,Z1105⟩,⟨Z2008,(R (R Z6754 u6 6) u30 30),Z2008,Z2008⟩,Z2890,(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4404,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1320,(R (R Z5796 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2232,(R Z7237 u64 64),Z2232,Z2232⟩,(R u124 Z3091 124)⟩,⟨⟨Z532,Z4676,Z532,Z532⟩,⟨Z1564,(R Z6170 u13 13),Z1564,Z1564⟩,⟨Z2609,Z7702,Z2609,Z2609⟩,Z3359⟩,⟨⟨Z950,Z5163,Z950,Z950⟩,⟨(R u4 Z1836 4),(R Z6534 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2756 53),Z3750⟩,⟨⟨Z1125,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1125,Z1125⟩,⟨Z2028,(R (R Z6828 u6 6) u64 64),Z2028,Z2028⟩,Z2908,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4228 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1176,(R (R Z5567 u48 48) u112 112),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R Z7035 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4558 u109 109),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1363,(R (R Z5846 u48 48) u112 112),Z1363,Z1363⟩,⟨(R u46 Z2353 46),Z7492,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z743,(R (R Z4929 u15 15) u109 109),Z743,Z743⟩,⟨(R u65 Z1689 65),(R Z6284 u13 13),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R Z7790 u64 64),Z2673,Z2673⟩,Z3539⟩,⟨⟨(R u68 Z1004 68),(R Z5260 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6634,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2808 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4298,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1215,(R (R Z5691 u48 48) u112 112),Z1215,Z1215⟩,⟨Z2177,(R (R Z7106 u10 10) u64 64),Z2177,Z2177⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z373 68),Z4616,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1474,(R Z6002 u6 6),Z1474,Z1474⟩,⟨(R (R Z2426 u15 15) u48 48),Z7586,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3237⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,(R u53 Z2722 53),Z3613⟩,⟨⟨(R u117 Z1059 117),Z5312,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1976 u110 110),(R Z6719 u6 6),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2846 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4364 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),Z5748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R (R (R Z7136 u10 10) u30 30) u64 64),Z2212,Z2212⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z476,(R (R Z4658 u48 48) u112 112),Z476,Z476⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6122 u10 10),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R u124 Z3295 124)⟩,⟨⟨Z903,Z5072,Z903,Z903⟩,⟨Z1814,Z6466,Z1814,Z1814⟩,(R u117 Z2743 117),Z3696⟩,⟨⟨Z1113,Z5407,Z1113,Z1113⟩,⟨Z2012,(R (R Z6773 u6 6) u13 13),Z2012,Z2012⟩,Z2895,(R (R (R Z4094 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4420,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1328,(R (R Z5801 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2238,Z7259,Z2238,Z2238⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z544 u91 91),Z4691,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1593,Z6202,Z1593,Z1593⟩,⟨Z2623,(R Z7734 u30 30),Z2623,Z2623⟩,Z3425⟩,⟨⟨(R Z967 u91 91),(R (R Z5176 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6562 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2761 53),Z3778⟩,⟨⟨Z1129,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1129,Z1129⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R Z6845 u6 6) u30 30),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,(R u57 Z2914 57),(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z5576,Z1180,Z1180⟩,⟨(R u121 Z2117 121),(R (R Z7059 u10 10) u13 13),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z321,Z4570,Z321,Z321⟩,⟨(R u32 Z1395 32),Z5856,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z7511 u64 64),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3197⟩,⟨⟨Z747,(R Z4935 u15 15),Z747,Z747⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,(R Z7816 u64 64),Z2693,Z2693⟩,Z3566⟩,⟨⟨(R u68 Z1012 68),Z5267,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R Z6652 u64 64),Z1924,Z1924⟩,(R u53 Z2818 53),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1229 u96 96),Z5701,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2184 u110 110),(R Z7112 u10 10),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z415 65),(R Z4630 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,(R (R Z6028 u6 6) u64 64),Z1481,Z1481⟩,⟨Z2447,Z7599,Z2447,Z2447⟩,Z3245⟩,⟨⟨Z859,(R (R (R Z5036 u15 15) u48 48) u112 112),Z859,Z859⟩,⟨Z1763,Z6416,Z1763,Z1763⟩,(R u53 Z2726 53),Z3619⟩,⟨⟨(R u117 Z1067 117),Z5339,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R (R Z6736 u6 6) u10 10),Z1982,Z1982⟩,Z2865,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4382,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1290,(R (R Z5768 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2220,(R (R Z7162 u10 10) u64 64),Z2220,Z2220⟩,(R u121 Z3037 121)⟩,⟨⟨Z490,(R (R Z4666 u48 48) u112 112),Z490,Z490⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6134 u10 10),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2581,(R Z7681 u64 64),Z2581,Z2581⟩,Z3337⟩,⟨⟨Z914,(R Z5101 u91 91),Z914,Z914⟩,⟨Z1818,(R Z6494 u30 30),Z1818,Z1818⟩,(R u117 Z2748 117),Z3729⟩,⟨⟨Z1117,Z5417,Z1117,Z1117⟩,⟨Z2018,(R Z6794 u6 6),Z2018,Z2018⟩,Z2900,(R Z4102 u15 15)⟩⟩,⟨⟨⟨Z225,Z4490,Z225,Z225⟩,⟨Z1334,(R (R (R Z5817 u48 48) u109 109) u112 112),Z1334,Z1334⟩,⟨Z2242,(R Z7321 u13 13),Z2242,Z2242⟩,(R u124 Z3099 124)⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6232 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2645,(R Z7742 u30 30),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R u4 Z973 4),Z5186,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2781 117),Z3787⟩,⟨⟨Z1153,(R Z5498 u91 91),Z1153,Z1153⟩,⟨Z2060,(R Z6860 u6 6),Z2060,Z2060⟩,(R u57 Z2922 57),Z4174⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31868 ok31868)
