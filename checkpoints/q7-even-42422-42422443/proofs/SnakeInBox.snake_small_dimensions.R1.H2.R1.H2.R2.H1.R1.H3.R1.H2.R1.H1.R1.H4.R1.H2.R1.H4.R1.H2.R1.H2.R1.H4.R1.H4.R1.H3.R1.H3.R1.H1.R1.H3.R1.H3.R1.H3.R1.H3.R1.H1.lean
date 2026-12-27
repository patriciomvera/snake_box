import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36325 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 8560289130689348747284) (lf 155653)) (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 9372026952319524274228) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022408385213284378) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646737) (lf 3277113) (lf 1153024870511509552) (lf 1646737)) (node (lf 33538393350181) (lf 138547391594596) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 17046683738) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1022425978875985968) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 1035941170838618140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832836819) (lf 9372062995410194464846) (lf 14832836819) (lf 14832836819)) (node (lf 1153054011597586608) (lf 124809468690512) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51129237069837) (lf 9060515868) (lf 51129237069837) (lf 51129237069837)) (node (lf 1405189058262794264) (lf 810743597149618222) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2040025) (lf 1044959917515800588) (lf 2040025) (lf 2040025)) (node (lf 13872496543862660726840) (lf 8559955861018387841038) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1204359) (lf 3244303) (lf 8191345245313766752282) (lf 1204359)) (node (lf 15503532199) (lf 1035940073541779532) (lf 15503532199) (lf 15503532199)) (node (lf 918844288368394372) (lf 8855364999165921312826) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3227973) (lf 1153049059767681072) (lf 11476885643)) (node (lf 130304812884133) (lf 1144050653720461432) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 7896134317226884448332) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1022435875017654328) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 3408241) (lf 12147925139) (lf 12147925139)) (node (lf 1466531) (lf 139646433181724) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691524) (lf 9150666042126304673878) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007219) (lf 140752723886174) (lf 2007219) (lf 2007219))) (node (node (lf 10805797007) (lf 11677319173) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124558541550665754) (lf 9371864819434403758126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 124804099866638) (lf 68725718491165) (lf 68725718491165)) (node (lf 1024123) (lf 7305739393590442262542) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3162395) (lf 8191201133424225517600) (lf 1613957)) (node (lf 7046897705) (lf 1144027563506122759) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 9372026955618059157562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 846766896543399972) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918828891648401540) (lf 3244369) (lf 8191345264005464424508) (lf 918828891648401540)) (node (lf 91277957880799342247591950) (lf 963869282075574300) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100949364581849158054887438) (lf 1080976068271882316) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 990895278759051324) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 3219847) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 9371729710346070769708) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1117019159478976612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 1153006176397639692) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966513807) (lf 1035926879268028468) (lf 14966513807) (lf 14966513807)) (node (lf 68723570860085) (lf 8855473078959908634670) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1022424877485293588) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 1153043559927758862) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 598033) (lf 3211559) (lf 1153025969217847332) (lf 598033)) (node (lf 3154468875) (lf 1144031962157006934) (lf 3154468875) (lf 3154468875)) (node (lf 14564270279) (lf 131955220676686) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 846767996055027750) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3440987) (lf 140750776565830) (lf 5435957261)) (node (lf 62125695688745) (lf 16107044892) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 9298122896727891165262) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1130522266879852612) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 9060515845) (lf 14564139161) (lf 14564139161)) (node (lf 16577405079) (lf 138550008840236) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061472918) (lf 1022399588180606988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 846753701128798220) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319065) (lf 14362402902) (lf 1319065) (lf 1319065)) (node (lf 138551150149804) (lf 8486430114392524308532) (lf 138551150149804) (lf 138551150149804)) (node (lf 17248788641) (lf 1022418280549646358) (lf 17248788641) (lf 17248788641)) (node (lf 9445881521099734106334) (lf 8117360107336654782484) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 7969822184643240591382) (lf 548871)) (node (lf 774711505958748292) (lf 17046683653) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 113262180548666) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1022420479841370138) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3391803) (lf 8117450194722365145136) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1080990361923141639) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 16912449636) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1022438073504071728) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3424615) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 1144027563506122780) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832787605) (lf 1117010363385856086) (lf 14832787605) (lf 14832787605)) (node (lf 958515) (lf 17181925456) (lf 958515) (lf 958515))) (node (node (lf 51129505521685) (lf 138547391594524) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 112161863598126) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 1022399588314824718) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238713) (lf 6493974567954688507918) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3178773) (lf 8560027928508030550048) (lf 1597579)) (node (lf 15503581351) (lf 1135019265209892940) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 963872580879171642) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498665) (lf 1022424878290599968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42333143965709) (lf 3162439) (lf 7969885253729721565240) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 918828887084204060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 8855365009061525962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980517101) (lf 140752723574840) (lf 16980517101) (lf 16980517101))) (node (node (lf 1252013892092182534) (lf 3539313) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1482805) (lf 138546787418140) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 9372062999808240975958) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023603) (lf 639588118269378572) (lf 2023603) (lf 2023603))) (node (node (lf 12819112087) (lf 963865983540641797) (lf 12819112087) (lf 12819112087)) (node (lf 105016045559963) (lf 9150512897748741242926) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072797) (lf 1044959917650018318) (lf 2072797) (lf 2072797)) (node (lf 2072827) (lf 1153024868229808142) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3178785) (lf 8560181050895361425440) (lf 319495)) (node (lf 15637749927) (lf 117656670470230) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1022425978070679588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105863934074886) (lf 3359063) (lf 1153049060572987452) (lf 9961593105863934074886)) (node (lf 97318524477583) (lf 1116991671687872540) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 1135019264605716556) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 1044938474623098940) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 3441021) (lf 3825475609) (lf 3825475609)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 1135043453861691492) (lf 135804653084887) (lf 135804653084887)) (node (lf 2040053) (lf 8117288045344570212364) (lf 2040053) (lf 2040053))) (node (node (lf 999887088542466190) (lf 1135006071070359604) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 33538661785629) (lf 112162266251316) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579599) (lf 1022435872601735188) (lf 140202699579599) (lf 140202699579599)) (node (lf 9335178535360133824700) (lf 6493947549655459119124) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 79791760605869320014184452) (lf 3326247) (lf 8191147093527231856678) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 136348368306266) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 14362034262) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 91266109538342) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3178845) (lf 1153043563685855302) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 927853678659469340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226540220432) (lf 1080977167783510094) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510992464) (lf 140752723673156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10404368996933625331722) (lf 95666437472284) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16577454231) (lf 927836087278747692) (lf 16577454231) (lf 16577454231)) (node (lf 1549304248486510664) (lf 1022408384273760268) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17114783975) (lf 7231979437793722482700) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 1106010) (lf 11208532131) (lf 11208532131)) (node (lf 174830805049402) (lf 963869282344288308) (lf 174830805049402) (lf 174830805049402)) (node (lf 1153043565163249824) (lf 1022424877619511318) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 9408965512754617893054) (lf 8117414150532183326740) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 999881586957221910) (lf 286739)) (node (lf 1368103) (lf 927853682350473292) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 126456320278586) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 1022435873004388378) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812062219) (lf 3522875) (lf 990888681219424304) (lf 1812062219)) (node (lf 103915460059301) (lf 1135033558861054054) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140421) (lf 138553901154406) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 140752723509296) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1080981565829988380) (lf 3557187603) (lf 3557187603)) (node (lf 14832836757) (lf 1080981565830103126) (lf 14832836757) (lf 14832836757)) (node (lf 811091) (lf 1130531064315183192) (lf 811091) (lf 811091))) (node (node (lf 33537050976269) (lf 11543814188) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614280857) (lf 11677761582) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961242) (lf 1022408384407977998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 747675608838094862) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 792721500716531744) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 113258758094926) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1022438072430329888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 8191327247407931654200) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1144008871808172060) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 963882477154910284) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1022424880169648188) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253527) (lf 3473779) (lf 1253527) (lf 1253527)) (node (lf 33538930286613) (lf 1135033558256893980) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 136347495727194) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 14966841505) (lf 1080959577006932014) (lf 14966841505) (lf 14966841505)) (node (lf 9224227824150620029098) (lf 8486466139891008454702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1022401787740766228) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050675347548) (lf 8117459183229922230286) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1368199) (lf 3326241) (lf 8191345248612301635616) (lf 1368199)) (node (lf 12416589993) (lf 1080981567239487574) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 131955086458956) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 1130522264732368932) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 3178841) (lf 8560289153779092930622) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 1116994970222805020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 9371981929517390020684) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 140754334220348) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805780631) (lf 3359103) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 112161729380396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 9298276032309361573990) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 6936714439023520940044) (lf 2007221) (lf 2007221))) (node (node (lf 999903581216882830) (lf 13691314252) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 103916399665325) (lf 12080414772) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967087321) (lf 140752723279892) (lf 14967087321) (lf 14967087321)) (node (lf 14093884496544902529086) (lf 6936696429023057936404) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384583) (lf 3457325) (lf 8191210143922015158310) (lf 1384583)) (node (lf 12550791339) (lf 126452763508836) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 136353804124246) (lf 5167996995) (lf 5167996995)) (node (lf 614443) (lf 1022438072832983078) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3244383) (lf 140752387293264) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1035940071326973980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1035941170838798414) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 1022438074980466758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888236565) (lf 1089564) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974287270038) (lf 9298122878036193493036) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691900403601495359512) (lf 1022420478901846028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023655) (lf 990868890010124300) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1116991671688183860) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 1022435872735952918) (lf 1859683) (lf 1859683)) (node (lf 17249067249) (lf 8560145015501272629268) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8117360110635189665818) (lf 1204357)) (node (lf 10847144907794660253702) (lf 112156897542149) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940559313576148996) (lf 139650460008506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3350935) (lf 8560280138883256778800) (lf 13624254603)) (node (lf 130304007577765) (lf 1144046255204073479) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 139654083887216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1022424879901212728) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182728842672787832836) (lf 3506539) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550840499) (lf 126450683035676) (lf 12550840499) (lf 12550840499)) (node (lf 16443482309) (lf 8855473100950141190230) (lf 16443482309) (lf 16443482309)) (node (lf 2023669) (lf 1044959922884509788) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663781805736280084) (lf 94566926286892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399003) (lf 138550143057966) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 1022420479036063758) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 792711605111881742) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 565253) (lf 3227927) (lf 1153018272367902752) (lf 565253)) (node (lf 3825541157) (lf 1080977169192976462) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 1144016568389943354) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738601) (lf 140754333990944) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552868493) (lf 3440975) (lf 1153030368875036732) (lf 112711552868493)) (node (lf 26941189316623) (lf 1135002771930857500) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 9298122895628379537484) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 124807186874428) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 1135043453861691420) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 1135039055815114842) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8559955859918876213260) (lf 2007157) (lf 2007157))) (node (node (lf 12819062927) (lf 927840488345157684) (lf 12819062927) (lf 12819062927)) (node (lf 9224227823600260169882) (lf 1035923578652672046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576312102422495310) (lf 1022413882368851988) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 114852565098911132447113276) (lf 140747018469390) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598023) (lf 3260709) (lf 1153018272636338212) (lf 598023)) (node (lf 3154485291) (lf 1135024762768031830) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 117661569302606) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129196200) (lf 140752723410980) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473615) (lf 3293529) (lf 8191345268403510935620) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 14362001436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 963883576666538062) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1022439173955239998) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 3473791) (lf 12416393365) (lf 12416393365)) (node (lf 12819308695) (lf 11543543852) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 9372081032898448162936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 792710505600253964) (lf 8121147479) (lf 8121147479))) (node (node (lf 158331889221656) (lf 13825531982) (lf 158331889221656) (lf 158331889221656)) (node (lf 103916332548268) (lf 138550545711156) (lf 103916332548268) (lf 103916332548268)) (node (lf 14967054497) (lf 1022405086409916438) (lf 14967054497) (lf 14967054497)) (node (lf 141304358953199) (lf 8560009907512451268628) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1384581) (lf 3309873) (lf 8191183127821809025072) (lf 1384581)) (node (lf 1417261) (lf 131950455947364) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 15435874394) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 1022418282294476848) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 3514795) (lf 1153043565162250332) (lf 1543675923)) (node (lf 132503030849705) (lf 1144026463994478620) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728707) (lf 8855473096552094679118) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014896) (lf 140754334302278) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15944730714125) (lf 113258757996572) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 8855473077860397006892) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1022435872064864268) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 1153042460281896972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8855473082258443518004) (lf 17114325167) (lf 17114325167)) (node (lf 811043) (lf 140752723296278) (lf 811043) (lf 811043)) (node (lf 17249018097) (lf 999880487445594132) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8560009908611962896406) (lf 548869)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 9372062981116543303732) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1022413882771505178) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1384601) (lf 3309881) (lf 8191210149419573297200) (lf 1384601)) (node (lf 26941055082509) (lf 139646903238756) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 15435874404) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 124806381568048) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328744) (lf 1080977167783411740) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564352197) (lf 9372081009808703979598) (lf 14564352197) (lf 14564352197)) (node (lf 974965) (lf 138003608223824) (lf 974965) (lf 974965))) (node (node (lf 51131384569883) (lf 126452897726492) (lf 51131384569883) (lf 51131384569883)) (node (lf 11511308765289616048152) (lf 9371756733043346669614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777817) (lf 140752723214348) (lf 1777817) (lf 1777817)) (node (lf 13872496542763149099064) (lf 1153002877996924942) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1153042461221421082) (lf 1335431)) (node (lf 11745419427) (lf 1080976069681348684) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 9150512904345811009594) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3260741) (lf 1153024871048380472) (lf 13624369291)) (node (lf 130304812884109) (lf 1144052852273938437) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 927853679464792140) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1022438074040942648) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147957909) (lf 3441009) (lf 12147957909) (lf 12147957909)) (node (lf 1466515) (lf 126450683117596) (lf 1466515) (lf 1466515)) (node (lf 990910679371776148) (lf 9298239994716249522262) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056439) (lf 140754334498910) (lf 2056439) (lf 2056439))) (node (node (lf 12819112091) (lf 11678031918) (lf 12819112091) (lf 12819112091)) (node (lf 94905178124558541550600218) (lf 7896134300734210031662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656044572) (lf 1022435872199081998) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1040507) (lf 828740402130911246) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3277083) (lf 8560136014899087638560) (lf 1105927)) (node (lf 11342766245) (lf 1144027564110495822) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1022420480512458788) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3260753) (lf 8560280145480326545468) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 98962086723612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1035940071327170636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 1022438074309378108) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 3375485) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 1135033558256894052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841495) (lf 1080962875541815348) (lf 14966841495) (lf 14966841495)) (node (lf 33539064438813) (lf 9298194936729743179822) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114587343) (lf 1022425976996937748) (lf 17114587343) (lf 17114587343)) (node (lf 9445872513900345131196) (lf 1153049057485979662) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 335897) (lf 3227943) (lf 882795692287361060) (lf 335897)) (node (lf 3959775267) (lf 8926298202) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 136353267253326) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1022420480646676518) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 3473755) (lf 8191327255104513048646) (lf 3288604689)) (node (lf 62125695688721) (lf 16643981340) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226540220488) (lf 9371909873022863589454) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 1022438074846249028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822190145161576596) (lf 126452897726469) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819259543) (lf 139649520484396) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 1022401787203895308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8117414146134136815628) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 737285) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 8855364995867386429492) (lf 1564735) (lf 1564735)) (node (lf 17248755873) (lf 846759199962005526) (lf 17248755873) (lf 17248755873)) (node (lf 9445881521099734106302) (lf 8191147083631627206676) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 8191183113528157863958) (lf 155659)) (node (lf 810740302977712260) (lf 17046741118) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161600707) (lf 117660227125306) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1022424877887946778) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3440955) (lf 1153029268558086192) (lf 1138699)) (node (lf 97318390292645) (lf 1080990363466727526) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140427) (lf 17046683748) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056395) (lf 999895880944042032) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 117653784674332) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14161584277) (lf 1135024762163773526) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 1022438076188426328) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 139646903238684) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 113261375242286) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189211) (lf 1022401787338113038) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956185305) (lf 720654011073822734) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1335443) (lf 3195157) (lf 6789194540624220913696) (lf 1335443)) (node (lf 8486285992611741450374) (lf 963883578881130574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 963872581550260282) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217805837) (lf 3211591) (lf 8191246182614638837816) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 927836086473162780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 9150512914241415659596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 140754334187576) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 3359091) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638579237) (lf 139646433263644) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854576788) (lf 9372081014206750490710) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056419) (lf 5903624713299868942348) (lf 2056419) (lf 2056419))) (node (node (lf 14966595735) (lf 963865983540641799) (lf 14966595735) (lf 14966595735)) (node (lf 103916399648923) (lf 9298086850338686091310) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 140752723230734) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 8191210130727875624974) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3211553) (lf 990879885126402080) (lf 581639)) (node (lf 11879653541) (lf 117656804687958) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 13690945612) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 90166597910564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892722831) (lf 3424599) (lf 999903577189777470) (lf 13892722831)) (node (lf 131403519221927) (lf 1144013269854748700) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 8855473095452583051340) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1044959920737026108) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972959257) (lf 3473789) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1144050653250650212) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114357) (lf 8191075021639542636556) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581619568790) (lf 12483338298) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 68723570810925) (lf 113261777895476) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967038159) (lf 1022438071625023508) (lf 14967038159) (lf 14967038159)) (node (lf 2089087) (lf 8191048004439824875540) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1106053) (lf 3375405) (lf 1153018272770555942) (lf 1106053)) (node (lf 12550774955) (lf 138547391594586) (lf 12550774955) (lf 12550774955)) (node (lf 1044953874296258756) (lf 14362116182) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909355) (lf 124805710479398) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3244381) (lf 999917870841004112) (lf 10805715087)) (node (lf 11216124826914795126824) (lf 963882476215304220) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716465226540187664) (lf 1117005965339344974) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992432) (lf 140754334285892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 95666571690012) (lf 12550627475) (lf 12550627475)) (node (lf 16577257623) (lf 9298086849239174463532) (lf 16577257623) (lf 16577257623)) (node (lf 1549287205854838808) (lf 792710506875322380) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783959) (lf 8117423153333391573004) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 819205) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 9150548929844295155764) (lf 12819325103) (lf 12819325103)) (node (lf 140752388325536) (lf 1022425977131155478) (lf 140752388325536) (lf 140752388325536)) (node (lf 17249067261) (lf 8191201126827155750932) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 8560289131788860375062) (lf 548883)) (node (lf 10846892702916925472774) (lf 927853682484691020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55530505183301) (lf 131953878499386) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 1022438072027676698) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3162431) (lf 140749300170800) (lf 9597722763)) (node (lf 103915460059277) (lf 1135039056419192944) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 139653412798566) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 140754334122032) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 3359083) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840803) (lf 1117010363385823260) (lf 3959840803) (lf 3959840803)) (node (lf 16443449541) (lf 1117010363385938006) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 140752723837016) (lf 811059) (lf 811059))) (node (node (lf 51129237020685) (lf 918828890909671468) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116994424494424216) (lf 126455514972206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 1022413881966198798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360920) (lf 7969741115451901263886) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 106501) (lf 3326229) (lf 8117360113933724549152) (lf 106501)) (node (lf 3825541159) (lf 113256409186309) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 9371909862027747311674) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 1022439171941974048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 8560289150480558047288) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 11677319196) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 8486466156383682871372) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906480301) (lf 891816086956720188) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237139) (lf 3252619) (lf 1237139) (lf 1237139)) (node (lf 31339638464533) (lf 1117024657037197340) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1080990361923141722) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 666609716033650700) (lf 1859763) (lf 1859763))) (node (node (lf 10403111055) (lf 1116988374025961518) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150620029082) (lf 9150548926545760272430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1022405086275698708) (lf 69825364451415) (lf 69825364451415)) (node (lf 14020088513050675347516) (lf 8191246159524894654478) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1630343) (lf 3178789) (lf 8560280130087163756576) (lf 1630343)) (node (lf 15637815465) (lf 1080981567373705302) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 136353133035596) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621465800) (lf 1022438072698765348) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187857) (lf 3211609) (lf 1153043563148984382) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1135009369000722460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770998050958) (lf 9372026965513663807564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 1022424880303865918) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416393367) (lf 3383707) (lf 12416393367) (lf 12416393367)) (node (lf 12819308723) (lf 113261241024556) (lf 12819308723) (lf 12819308723)) (node (lf 135804653068487) (lf 9372063008604333998182) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 738667310071709708) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 13825064965) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 126455917625396) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248805085) (lf 140754333892628) (lf 17248805085) (lf 17248805085)) (node (lf 14093884496544902398014) (lf 720657309608706068) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1646727) (lf 3522861) (lf 1153025969352065062) (lf 1646727)) (node (lf 11745452171) (lf 126452897726564) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 138552827412566) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3277151) (lf 140753058463824) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 1080976068271767580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 1080977167783592014) (lf 6107586627) (lf 6107586627)) (node (lf 141303419347177) (lf 1022439174492110918) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 18143888236557) (lf 229383) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986675349635222) (lf 1035922479141044268) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1549304248486395928) (lf 1022424876948422668) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2023639) (lf 999876089399083020) (lf 2023639) (lf 2023639))) (node (node (lf 55528357437477) (lf 16107044869) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866543) (lf 1035926877187637300) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1022438071759241238) (lf 827491) (lf 827491)) (node (lf 141304224751857) (lf 882786896194338836) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1153018271965249562) (lf 1335429)) (node (lf 10847144907794593103878) (lf 112159112331340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940561512800755716) (lf 9371864826031473524794) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 140752723329050) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403045515) (lf 3547567) (lf 1153042462697816112) (lf 10403045515)) (node (lf 103915728511117) (lf 1144046255808168048) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 138555109113976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 1022425979412856888) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182836929063844724740) (lf 3539307) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 131948912263196) (lf 12148170915) (lf 12148170915)) (node (lf 14832672917) (lf 9150621006130030886998) (lf 14832672917) (lf 14832672917)) (node (lf 2056437) (lf 140752723869788) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736280076) (lf 1035922481221517356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064487963) (lf 139649654702126) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605901) (lf 1022424877082640398) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302006923448) (lf 8191147080333092323342) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1155205) (lf 3277079) (lf 8560118000500578123808) (lf 1155205)) (node (lf 7046766629) (lf 1117005966212005966) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 1135009369001066554) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 1022408385884373028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774698310208405636) (lf 3457359) (lf 990895278289190972) (lf 774698310208405636)) (node (lf 34637904994319) (lf 12080021532) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 9371909871923351961676) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 972880880249536572) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 1144050653250650140) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1144046255204073562) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389599349) (lf 8117243009348296425484) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966546575) (lf 963869285229969460) (lf 14966546575) (lf 14966546575)) (node (lf 1548349) (lf 1116988373153300526) (lf 1548349) (lf 1548349)) (node (lf 1576329145188302926) (lf 1022418280415428628) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141304224719037) (lf 8191327224318187470862) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 204805) (lf 3309861) (lf 6936804524210208047140) (lf 204805)) (node (lf 3959791659) (lf 1144031961552699397) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 13825163342) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579047833768) (lf 140754334023716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3342681) (lf 8560280149878373056580) (lf 5435957263)) (node (lf 1450033) (lf 737308) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 8486466157483194499150) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 1022425980218163268) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877013) (lf 3506559) (lf 14563877013) (lf 14563877013)) (node (lf 16577454265) (lf 126455380754476) (lf 16577454265) (lf 16577454265)) (node (lf 8191327264458147414166) (lf 138001326563388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 8117360102938608271372) (lf 8523800679) (lf 8523800679))) (node (node (lf 158331889221648) (lf 14362001413) (lf 158331889221648) (lf 158331889221648)) (node (lf 1135011022429913260) (lf 139650057355316) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248805025) (lf 1130491477466808342) (lf 17248805025) (lf 17248805025)) (node (lf 141304358953183) (lf 1153009475469443092) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1646725) (lf 3178809) (lf 1153022671488221232) (lf 1646725)) (node (lf 26941055131685) (lf 136347495727109) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521035) (lf 16107044954) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 846773493613166640) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 3375461) (lf 1153049062720471132) (lf 1812111379)) (node (lf 132503030849681) (lf 963883575726948380) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728659) (lf 9371981930616901648462) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 124809065988176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537051025429) (lf 117656804573212) (lf 33537051025429) (lf 33537051025429)) (node (lf 1405154423310975000) (lf 9372026947921477763116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043081) (lf 990868890479984652) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 1153043559793541132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 9150620987438333214772) (lf 2089151) (lf 2089151)) (node (lf 1892579) (lf 140754333909014) (lf 1892579) (lf 1892579)) (node (lf 1157564759124410608) (lf 1044916484390387732) (lf 1157564759124410608) (lf 1157564759124410608)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1153018271696814102) (lf 90119)) (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 9372080995515052818484) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1022418280818081818) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646745) (lf 3326265) (lf 1153025970023153712) (lf 1646745)) (node (lf 33538124849165) (lf 139647037456484) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 16107044964) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1022435874480783408) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 1117005965339246620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564352149) (lf 117654455795798) (lf 14564352149) (lf 14564352149)) (node (lf 958563) (lf 127558583386192) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 136348368306204) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 102266258800686) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 140754333827084) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 8191029986742780477454) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3293455) (lf 8560289133987883630618) (lf 1204363)) (node (lf 127005338427555) (lf 1117004866700378188) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 9298086856935755857978) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 846764697520144416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 8560145035292481929272) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 1144052852743716988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 927853680135880780) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389500973) (lf 1022439173552586808) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 131948912345116) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691476) (lf 9372026971011221946454) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023651) (lf 140753059471464) (lf 2023651) (lf 2023651))) (node (node (lf 14966595739) (lf 11677319175) (lf 14966595739) (lf 14966595739)) (node (lf 94905178115550791936065562) (lf 927837186790375470) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1567320846287601692) (lf 1022438071222370318) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 1007707) (lf 8191183109130111352846) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3490077) (lf 1153024869437767712) (lf 122887)) (node (lf 11879653543) (lf 117656670388310) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 9372080998813587701818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803303) (lf 1130506871569350692) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448974183116652550) (lf 3293521) (lf 1153042463503122492) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 98962757812252) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 1080976068271964236) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 999902478013808700) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 3391869) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 7896017206044386557996) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 1144040757645852772) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 6936696424625011425292) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966841487) (lf 1116991672560844852) (lf 14966841487) (lf 14966841487)) (node (lf 68723570860077) (lf 102266661453876) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 81370504888340) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 7969669061156398088212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 598041) (lf 3260711) (lf 1044925280483409956) (lf 598041)) (node (lf 3959775243) (lf 126452763508826) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 138552290541646) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3490139) (lf 8191345269503022563398) (lf 5436088337)) (node (lf 62125695672361) (lf 16912449564) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396576851988690042896) (lf 113256409284686) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129722695761) (lf 1022439174357893188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 131950455947269) (lf 1269787) (lf 1269787)) (node (lf 12013854871) (lf 8855355984270085161004) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 1022405085738827788) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8191201122429109239820) (lf 16712130775) (lf 16712130775))) (node (node (lf 1335331) (lf 1089626) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9150512901047276126260) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752388325592) (lf 1022420479572934678) (lf 140752388325592) (lf 140752388325592)) (node (lf 9445881521099733975230) (lf 1153018271562596372) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 1153024868766679062) (lf 286731)) (node (lf 810742502000967812) (lf 17046683655) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 12482986042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1006739467) (lf 3473723) (lf 8560181059691454447664) (lf 1006739467)) (node (lf 103915728511147) (lf 1117019159478976517) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458688581) (lf 131956831289446) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 1022439173015715888) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3211625) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 117654455762972) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 1144031961552732246) (lf 14832836805) (lf 14832836805)) (node (lf 974931) (lf 1022439175700070488) (lf 974931) (lf 974931))) (node (node (lf 51129505521677) (lf 783720902088310828) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 117659421818926) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 1022405085873045518) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 8560009904213916385294) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 3227925) (lf 6936768493214165762080) (lf 1597587)) (node (lf 1384489) (lf 963883579015348302) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 8855401027962940342330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 124805307826208) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 999900278654894136) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1080958476085461020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9298086866831360507980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 855787289937690684) (lf 16175177901) (lf 16175177901))) (node (node (lf 1252047977019793414) (lf 3391859) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 33538661834789) (lf 1080990361923141660) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 126450683117658) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 12819112079) (lf 95666437832750) (lf 12819112079) (lf 12819112079)) (node (lf 103916399583387) (lf 9371873826633658515502) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 140754333843470) (lf 16980353229) (lf 16980353229)) (node (lf 2056379) (lf 1153025967741452302) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1171591) (lf 3244321) (lf 999887084515360800) (lf 1171591)) (node (lf 12416524453) (lf 1035945570965700694) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 13691027532) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 124805576261668) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892706443) (lf 3473751) (lf 8191327250706466537534) (lf 13892706443)) (node (lf 105015240155279) (lf 12482723868) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998051014) (lf 9150621000632472748108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 140750105632828) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 3506557) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 102266124582956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1144052852273938532) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 8560009903114404757516) (lf 2072821) (lf 2072821))) (node (node (lf 999903581619568782) (lf 13690830853) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 68723570810909) (lf 117659824472116) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587351) (lf 1022439171136667668) (lf 17114587351) (lf 17114587351)) (node (lf 69826438225983) (lf 1153006176934510612) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1187975) (lf 3391789) (lf 1153022670817132582) (lf 1187975)) (node (lf 11611234443) (lf 139646903238746) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 126458199326806) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 1022435873809694758) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3277149) (lf 999920069864292432) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 112156226453532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 1135020364117262414) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 124807857963078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 98959536390151) (lf 12550627467) (lf 12550627467)) (node (lf 855785096216887446) (lf 8486466138791496826924) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1549304248486510616) (lf 1022418279878557708) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2089207) (lf 8191210129628363997196) (lf 2089207) (lf 2089207))) (node (node (lf 12013838499) (lf 1089636) (lf 12013838499) (lf 12013838499)) (node (lf 1564859) (lf 9298122882434240004148) (lf 1564859) (lf 1564859)) (node (lf 140752388292768) (lf 124804636737558) (lf 140752388292768) (lf 140752388292768)) (node (lf 141304358969585) (lf 1153024868632461332) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 6493974574551758274586) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 136351925076026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288199) (lf 1022439171539320858) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403029131) (lf 3277119) (lf 1153040263674527792) (lf 10403029131)) (node (lf 103915728511141) (lf 1144046255204073477) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 136355548954736) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 846777891659677752) (lf 7584194661) (lf 7584194661))) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 1135024762163740700) (lf 3959840787) (lf 3959840787)) (node (lf 14564237461) (lf 1135024762163855446) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 140754334449752) (lf 679987) (lf 679987))) (node (node (lf 51131384569877) (lf 927836090164428844) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1022418280012775438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854497302812360888) (lf 8191102044336818536462) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 172037) (lf 3162391) (lf 8191147090228696973344) (lf 172037)) (node (lf 7046766631) (lf 113258623959118) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 102261293006906) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 1044959918857977888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787531) (lf 3457357) (lf 1153025970828460092) (lf 112709673787531)) (node (lf 26941189349391) (lf 927837185984806940) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 8855401037858544992332) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135039063399170220) (lf 1022425979681292348) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 64325255864341) (lf 1135039055815114780) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232775720983) (lf 1117019159478976602) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8117234002149041668108) (lf 1728691) (lf 1728691))) (node (node (lf 12819062935) (lf 12080685108) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150619963546) (lf 9298122879135705120814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1022407285298987028) (lf 69825364451407) (lf 69825364451407)) (node (lf 14020088513050675216444) (lf 1153030365788028942) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 204807) (lf 3195173) (lf 1153042461624074272) (lf 204807)) (node (lf 15637881001) (lf 1117010364258517078) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 138552156323916) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664621465768) (lf 1022439172210409508) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140973581) (lf 3227993) (lf 1153049060707205182) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 13690830876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770998018190) (lf 9372062994310682837068) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718439) (lf 104460249071678) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 3408255) (lf 14563877015) (lf 14563877015)) (node (lf 12416606359) (lf 117659287601196) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 6936768482219049484300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297054836503805968) (lf 13825515598) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139100906021037) (lf 131953475846196) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967087265) (lf 1022401787874983958) (lf 14967087265) (lf 14967087265)) (node (lf 14093884496544365527102) (lf 8117288049742616723476) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187973) (lf 3457327) (lf 1153043561538371622) (lf 1187973)) (node (lf 12550758563) (lf 131950321729636) (lf 12550758563) (lf 12550758563)) (node (lf 5167996939) (lf 139652339056726) (lf 5167996939) (lf 5167996939)) (node (lf 1958125) (lf 140752723427366) (lf 1958125) (lf 1958125))) (node (node (lf 792721505079378060) (lf 3318163) (lf 8560289168072744091736) (lf 792721505079378060)) (node (lf 97318524526761) (lf 1117004865827602460) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 1117005965339426894) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 1044959921408114758) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 33537319477275) (lf 1105948) (lf 33537319477275) (lf 33537319477275)) (node (lf 1107989974287171734) (lf 1080958476085837868) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777879) (lf 1022425976460066828) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 1080962874132430900) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1022439171270885398) (lf 843875) (lf 843875)) (node (lf 17249050873) (lf 8560172037099036901396) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1153024869035114522) (lf 1597573)) (node (lf 11745435815) (lf 112159246549068) (lf 11745435815) (lf 11745435815)) (node (lf 13758931139) (lf 7896134307331279798330) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3178821) (lf 8560289146082511536176) (lf 11476787339)) (node (lf 130304812916909) (lf 1135043454465704056) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939107644646129676) (lf 139654620758136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 101161714188344) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12148170899) (lf 136347495645212) (lf 12148170899) (lf 12148170899)) (node (lf 16443482261) (lf 9298194958719975735382) (lf 16443482261) (lf 16443482261)) (node (lf 2007267) (lf 140754334482524) (lf 2007267) (lf 2007267))) (node (node (lf 85837127663780156267462668) (lf 1080958476085460999) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 32439015923739) (lf 918829987535618094) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398229021) (lf 1022425976594284558) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854496202495295672) (lf 8560081961807954444302) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1220741) (lf 3293463) (lf 846764696245076000) (lf 1220741)) (node (lf 3825606697) (lf 1144027563506122757) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1144016568390025274) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 1022413883442593828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918813498284261508) (lf 3178833) (lf 140750105477180) (lf 918813498284261508)) (node (lf 34637770743847) (lf 918833285130780700) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104501263) (lf 112156897656908) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 1022435875286089788) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 3473785) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 1144052852273938460) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 1144050653250650202) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 6493947545257412608012) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966841499) (lf 98964972798004) (lf 14966841499) (lf 14966841499)) (node (lf 33539064504365) (lf 1135002771931217966) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967038159) (lf 846758100450377748) (lf 14967038159) (lf 14967038159)) (node (lf 141304224653501) (lf 1153040261392826382) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 204817) (lf 3326245) (lf 1153024869706203172) (lf 204817)) (node (lf 3154468899) (lf 1144031962022789206) (lf 3154468899) (lf 3154468899)) (node (lf 7047159881) (lf 13825245262) (lf 7047159881) (lf 7047159881)) (node (lf 1117024664621220008) (lf 1022413883576811558) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 2214731789) (lf 3359067) (lf 1153049061109858372) (lf 2214731789)) (node (lf 26941189365801) (lf 819228) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 124807723745348) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 3539327) (lf 12416458905) (lf 12416458905)) (node (lf 12416508055) (lf 131952938975276) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571222) (lf 1022395190134030348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 8191147079233580695564) (lf 8523800663) (lf 8523800663))) (node (node (lf 158331889188880) (lf 14362386518) (lf 158331889188880) (lf 158331889188880)) (node (lf 138551150198964) (lf 918833286070501428) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248788697) (lf 1022407285433204758) (lf 17248788697) (lf 17248788697)) (node (lf 141304358953151) (lf 6789194534027151147028) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1253521) (lf 3211577) (lf 8117414165925346115632) (lf 1253521)) (node (lf 26941055131661) (lf 136348368306276) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 16643981402) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 1022420481317765168) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 3391845) (lf 1153049062854688862) (lf 1812127763)) (node (lf 132503030833321) (lf 113255738097692) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 9298239990318203011150) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837104) (lf 138003205521488) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51129237069845) (lf 6040027141) (lf 51129237069845) (lf 51129237069845)) (node (lf 1405189058262892584) (lf 9372062976718496792620) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136903762043033) (lf 1022438071088152588) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 1153049057351761932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414891845003001860) (lf 16644087928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 1022405086678351898) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 8191345242015231868948) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 7305739397988488773654) (lf 155655)) (node (lf 6641602578041397330052) (lf 16912539772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 107598382910851810972958756) (lf 846761398985261082) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1646761) (lf 3359035) (lf 882802289357127728) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1080990363332509798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 927853687049044106) (lf 16643981412) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859787) (lf 1130522265537675312) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 1135020364117164060) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832787653) (lf 1080981565830021206) (lf 14832787653) (lf 14832787653)) (node (lf 958547) (lf 17181728848) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 136347495137287) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 7600896323561772761134) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1022398488803180558) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 1153003977508569102) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1335435) (lf 3326223) (lf 6493992592248802672672) (lf 1335435)) (node (lf 15503515811) (lf 1117004866834595916) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 9371873833230728282170) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3342661) (lf 891813886658396216) (lf 1155085)) (node (lf 8707709976289488486564) (lf 11543085084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 8486430127586663841868) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 1044959920468590648) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 136347495727132) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070428668052) (lf 9298276023513268551766) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023635) (lf 5903597691702104670220) (lf 2023635) (lf 2023635))) (node (node (lf 10805764239) (lf 918829990421299246) (lf 10805764239) (lf 10805764239)) (node (lf 94905178124557991190806554) (lf 8486430111093989425198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810637) (lf 1022439170734014478) (lf 1810637) (lf 1810637)) (node (lf 1007675) (lf 1153022669206519822) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3522845) (lf 8560172043696106668064) (lf 188423)) (node (lf 12416524455) (lf 117656804606038) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 113263388508236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 1022424878559035428) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3342673) (lf 1153043563014766652) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 1035926877187244060) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 1117004865827799116) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 1022439173821022268) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893717) (lf 3416479) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 810742497637990444) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1144046255204073572) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 720652911562194956) (lf 16980582645) (lf 16980582645))) (node (node (lf 855771900466610318) (lf 1116991671687872519) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723570860061) (lf 7600896326860307644468) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089183) (lf 124804502519828) (lf 2089183) (lf 2089183)) (node (lf 9445872513899808129212) (lf 8117243013746342936596) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 598057) (lf 3309863) (lf 1153043561404153892) (lf 598057)) (node (lf 11745468587) (lf 131950321729626) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 139651802185806) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1022425978204897318) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3539291) (lf 8560289158177139441734) (lf 5436219409)) (node (lf 62125695672337) (lf 17046683676) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 1035941170838716494) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1044959921273897028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738724379) (lf 139646903238663) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819161239) (lf 9150503889449974857772) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882073) (lf 1022407284762116108) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 1153024868095590412) (lf 2040055) (lf 2040055))) (node (node (lf 2617548835) (lf 737287) (lf 2617548835) (lf 2617548835)) (node (lf 174826577149998) (lf 9371873829932193398836) (lf 174826577149998) (lf 174826577149998)) (node (lf 122060556402848) (lf 1130506870629826582) (lf 122060556402848) (lf 122060556402848)) (node (lf 9445881521099197104318) (lf 8560117993903508357140) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 8191246163922941165590) (lf 548875)) (node (lf 810742502202318980) (lf 17046757502) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 12483067962) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 124804905173018) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812045835) (lf 3506491) (lf 1153030368069730352) (lf 1812045835)) (node (lf 97318390292621) (lf 1117019160351539302) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 136354877866086) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 1044959919931719728) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 1035945568885309526) (lf 16443482329) (lf 16443482329)) (node (lf 974899) (lf 1044959922616074328) (lf 974899) (lf 974899))) (node (node (lf 51131384602653) (lf 11543085061) (lf 51131384602653) (lf 51131384602653)) (node (lf 136901614280873) (lf 11677679662) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825608357357961290) (lf 1022407284896333838) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956054201) (lf 1153011674090078222) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597603) (lf 3277077) (lf 7305703374689027883040) (lf 1597603)) (node (lf 2751782949) (lf 113258623877198) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 1044936275599687736) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1135001672419213340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 963882476483821644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980484301) (lf 882808887701962812) (lf 16980484301) (lf 16980484301))) (node (node (lf 1252047976952643590) (lf 3424627) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 33538930286629) (lf 1117019159478976540) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721043) (lf 131948912345178) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056371) (lf 6936642381429482881036) (lf 2056371) (lf 2056371))) (node (node (lf 14966595727) (lf 95666437914670) (lf 14966595727) (lf 14966595727)) (node (lf 105015911211163) (lf 963865983809404974) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1022399588717477908) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1153029266276384782) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1237127) (lf 3277089) (lf 1044923081460154400) (lf 1237127)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 126457528238156) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 1022435873675477028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892968591) (lf 3490135) (lf 8191345265104976052286) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 1080966172666970140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999912930287337614) (lf 9298194953222417596492) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114734831) (lf 140752723607612) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893333) (lf 3539325) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 9371783753541599313964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 9372026979807314968678) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 1153009474932572172) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619536014) (lf 13691297868) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 68723570745373) (lf 12080332852) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587343) (lf 1044959918052671508) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902529118) (lf 6493974571253223391252) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253511) (lf 3440941) (lf 1153024869840420902) (lf 1253511)) (node (lf 11745452195) (lf 139647037456474) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 131955757547606) (lf 5302231115) (lf 5302231115)) (node (lf 1007659) (lf 1130522264866586662) (lf 1007659) (lf 1007659))) (node (node (lf 10805715085) (lf 3342685) (lf 1044956066809086032) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 112156897542172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1144027563506221134) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1022435875957178438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102264984453258) (lf 229381) (lf 102264984453258) (lf 102264984453258)) (node (lf 1107989974287270054) (lf 9150548925446248644652) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900403601495359512) (lf 846753702403866636) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 8191237151226128269324) (lf 16577781975) (lf 16577781975))) (node (node (lf 8338730055520019054755) (lf 15435874309) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 1080962874132348980) (lf 17114325179) (lf 17114325179)) (node (lf 140752254075040) (lf 137998776270870) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249067257) (lf 8191210134026410508308) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1153009475872096282) (lf 1138821)) (node (lf 10847144904496058220550) (lf 112159112249420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1130525562596212762) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3309887) (lf 8191345257408394657840) (lf 11476770955)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 138554572243056) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 1022420481854636088) (lf 8389533805) (lf 8389533805))) (node (node (lf 83417800140907063963435012) (lf 3457387) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1144031961552699420) (lf 1482931) (lf 1482931)) (node (lf 16443449493) (lf 1144031961552814166) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 1022439175968505948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569869) (lf 963864887183458348) (lf 51131384569869) (lf 51131384569869)) (node (lf 34638710399027) (lf 136351119769646) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825607806998102042) (lf 846754801915494414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812229816) (lf 1153012773601722382) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 303109) (lf 3211543) (lf 8560081971703559094304) (lf 303109)) (node (lf 3288670245) (lf 1035941172919189582) (lf 3288670245) (lf 3288670245)) (node (lf 127007486189767) (lf 1080966172667232314) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 140752723378208) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552835723) (lf 3490125) (lf 1153029269363392572) (lf 112711552835723)) (node (lf 34637904994343) (lf 1080959575597105180) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 9150548943038434689100) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 103360737443900) (lf 1957999) (lf 1957999))) (node (node (lf 1761431) (lf 3408249) (lf 1761431) (lf 1761431)) (node (lf 33538661720085) (lf 1144046255204073500) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254343) (lf 1144040757645852762) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966546583) (lf 918833288956182580) (lf 14966546583) (lf 14966546583)) (node (lf 9224218816401005428890) (lf 9371909855430677545006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 1022408384810631188) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050138345532) (lf 990869989521752078) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 335879) (lf 3227941) (lf 8560289137286418513952) (lf 335879)) (node (lf 1400875) (lf 1117010364392734806) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 139651667968076) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 1044959919126413348) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 3277145) (lf 999906875724660804) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 13825064988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 963883575995449422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1022438074443595838) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (node (lf 12819308711) (lf 11543461932) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 9372081028500401651824) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7231916387398939181068) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297054836503805968) (lf 13825064967) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139100905971885) (lf 136351522422836) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248805081) (lf 1130488178931875862) (lf 17248805081) (lf 17248805081)) (node (lf 115457101795695841518534718) (lf 8191075026037589147668) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253509) (lf 3244337) (lf 1153049059096592422) (lf 1253509)) (node (lf 12550758539) (lf 131948912345095) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 819290) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 140754334040102) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 3342687) (lf 8560289170271767347292) (lf 1204243)) (node (lf 132503030849709) (lf 1135019264605519900) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 1144027563506303054) (lf 1761491) (lf 1761491)) (node (lf 1153054011731837160) (lf 140752723689542) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51129505521691) (lf 113254932381701) (lf 51129505521691) (lf 51129505521691)) (node (lf 1107989973884518550) (lf 1080958476085919788) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885015) (lf 124803965648908) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077785) (lf 8560280119092047478796) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564847) (lf 1116991671688265780) (lf 1564847) (lf 1564847)) (node (lf 811075) (lf 1044959918186889238) (lf 811075) (lf 811075)) (node (lf 17249050865) (lf 990873288056635412) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 8191210137324945391642) (lf 1138823)) (node (lf 127005338443943) (lf 1035940073407561804) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758963909) (lf 927843783860142138) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3195205) (lf 1153043562209460272) (lf 13624270987)) (node (lf 103915460010125) (lf 1144050653250650117) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 139654889193596) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 124806918438968) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268876947) (lf 3375473) (lf 10268876947) (lf 10268876947)) (node (lf 1532083) (lf 138546787336220) (lf 1532083) (lf 1532083)) (node (lf 16443285653) (lf 9371981935014948159574) (lf 16443285653) (lf 16443285653)) (node (lf 2007251) (lf 1044959923018727518) (lf 2007251) (lf 2007251))) (node (node (lf 10805797015) (lf 1116987274514333740) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124558541550665770) (lf 9150503890549486485550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 78071970005006) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 1153018271159943182) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 3326231) (lf 8117414157129253093408) (lf 1351813)) (node (lf 7046832169) (lf 1144027563976278094) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 9298239979323086733370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891447050372) (lf 3211601) (lf 1153040264479834172) (lf 918828891447050372)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 1035940071327088716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 1130522266342981692) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 3187075) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 95669054717996) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 1144052852273938522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 8191048000041778364428) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819030159) (lf 98962757812231) (lf 12819030159) (lf 12819030159)) (node (lf 33539064504349) (lf 1144009971320176686) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114587351) (lf 1022420479438716948) (lf 17114587351) (lf 17114587351)) (node (lf 141304224522429) (lf 8191345238716696985614) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 335889) (lf 3162407) (lf 8560145024297365651492) (lf 335889)) (node (lf 3959808043) (lf 1144031961552699399) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 126457662455886) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1022418281623388198) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3391835) (lf 990900775847329862) (lf 3288473613)) (node (lf 62125695688749) (lf 15435874332) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 9150548944137946316878) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 1022435875822960708) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 113258757996549) (lf 14563942553) (lf 14563942553)) (node (lf 16577405095) (lf 136350985551916) (lf 16577405095) (lf 16577405095)) (node (lf 9076770979996205891734) (lf 1022398488668962828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1153018271025725452) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297054836503805968) (lf 14362001415) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198956) (lf 927840485325258804) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832836769) (lf 1022408384944848918) (lf 14832836769) (lf 14832836769)) (node (lf 141304358887615) (lf 792714903646765076) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1384593) (lf 3227961) (lf 8191201142220318539824) (lf 1384593)) (node (lf 33538124898341) (lf 136347495727111) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980291) (lf 16912449626) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1022424879364341808) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 113256409186332) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 9372026966613175435342) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 124809334456400) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 33537051025421) (lf 8926298140) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289616048152) (lf 9372080991117006307372) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777865) (lf 1022439170599796748) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466033208) (lf 7969660050658608447502) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88255274414894044227608580) (lf 16643981319) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 9150666023434607001652) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 8560280123490093989908) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p36325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c1c48e45140e0222722c7ad05fe083c60b87ad07b62d845ec83bd03ee3912922c8bf2487250440a524183860dca91fc15f247b03cc044523b809e01441b952398d0248de32786f69cef39dc76892370f5a303a91bcc89078e2b7273bce770e461c6c2c08796a44f161c3cb52258b6616d466c4f1d90aa202273bca850c9e1eb478e92271d2648941c483db05fe0a5472d822f1cee0e348a45227846208dc73b8e5b068645b278ec6811e3a1bf28b9c06922e6235a90ec34507b93c763d6921d150a48943c88f151e12193c34587751b0a489c78e92358b4e12aa919c06909da48b6916880aa46311640a5857309da48be46a922d92662302915c2ff01113c76070803308b210842018ef90096313424a8f1d0a36374c0a3880d80d2203448e922991ae15ca913cd851e121a2c2548eeb09263132912cf090d16010401d84a91dd636142498a1a950b1a0437b48579266215a541ca83150a0222911c161011148862bb855ca43f16d4670521d85360f7a295c23703f1148e291871f0a55469620584030a412246448889b11cd460e3d49182919724ec46549138ce61ba48d28912a2171aec2d9875d221544d63d381670b3a44d290dc89b1121242e493890aa433254444387d18f461f44387839ea42f44c44a152158dd60b6c16852138cf219d41fd9100a31b17d48c652118eb61b043e7520f8856183a8dad1752369195632a920d84a20e4a905c47d094948262338088908324fc4205207909e48168b98068a407213443fc93310fd220e47a88828a8313c42a052018aea47ba8ffc6ab0ded201640287cea3fb1aec3e751fb922e19ca4a2c76b0fc120064008944a30b136437648058b3e1e944a88955100a20044a188df230a198c3db51f982ca479a8d0c7a508e61a8c8d051f7900a250c3d951f5a37a1a421f9c7ad04e20fcc36e87e90e520ee28f9c0cf09a547c61359186a3df13dc2ae51ed92a623728dac7a50b26164433491b48fab1e8c3ea51eb8d8e1f528bac7a112a2255440288011286237c8f551138f5a444a1c1c06922ea0e0a8f5c5930b22198c38387b0a3d309dc0b691b187da46c28c3c7ad063e461a8f3c7ad063e0fb41d951e589f213ec01851e3826e072a183c0cb06010c0e183807f060547863d683ef2201477e3d683ef0fd147763b9813706ed476e3b983768ac304dc2adc5610e4e156a8ecc485090600c28ebc7a30f62464c8eac7a30eb61b043e846138bea184a8e9c47d234547461fc87e2a39f17ec2ff822aa217442c3e751cd900a244c33951cb8f724726339894312a6244a472c6ad22a60a9c17b822a9007200c47251c78b3e470a8e2c6a30b36470e2da87a323821ec44a1880511ba254488f51c18b6a11dc36387a30e061c1c3e7912f0b1d46fe4a388dea37b120423f8030a25f44bc46f44b5896a1bb28ddc3d50d620a9a8dcc6250c2146de8c78956a36b1c343e751b38bfa17fc01851b18f5a0c7c1dc51af8eba16dc3e748b5924e22d23e3c5ab0d5e1f1a8d6c69b09b211bc055849aa3571bac8d4c945128e24828d3d109123d46964a9891ea3471acc8a751a192aa200446f8951100a250c2cd87b10e0e163a8cfc6bb233b1e8c3e8519b819e466613883f105a9465e13882d4a32b1dcc09b8370a32745ec4a851918e6a158a8c7c93b1211245648a8672a31b10ac309518b81e20c228c4c67311c6249c48b518787da0ec2894d1290fad46163d2859f0b1e1c1c3da47cf8f461f3a8c1c5a90e9a1f028bfc58f093645fc46e518192a245fe4a988b2a2fb23748bdc953128521d64938874a2f30e048bbc06922eb22048b9c91d101945c6191873702160dc28b7c403088145b601f824303d2082a05dc03b053602ea8b5c14301f6045c0ec91699056459e4a0884aa2cb03740ea4105820a040c39b516386320ec28b0c31706e1441601e8317064604922a4c771220915162a285490e6d457e01e8159011145762fd86190d21456e0f48208a2b31d441a6515780a6102423e843ea2ab17f42105153848a090c15351519c56113471644c5898a440c22184030949440e22f84a4898b1314881514f8f5a09ac348514d8dae11f4348514b847e08ec813514980a2091c0445147820204928a2c23d06f5154e08081590249153e2a9854f0e6d450e02984630111450614d830aa27b00ec89e513f853e44e289ec101068e049289dc6b3054d44e601d80ba90ab250442a48a9927e22a289bc7a1226e164c1d088dd0e1220144a187b8a26f1e84443888f100a200c4a188e50b22164c38386630f7144d61d287150b29199607880bc8cc319843dc8943100a221c495839f0cda1c5a330c6610cca1c5c1cf892f1276222a899c6df09ad15ee3b2857b0ab144c64a98886a25f20044aa512d826e0742895c7a307ca1b2412f87d52253445c1d151118be61d143509110a24f04dc2ae512586320d42891c83912662082890c7730e6d447e3d186c708ee1f3c386858ea23b0c7c39b511b8e861a941e587b2a2331eb418f83b0a22f2554444c94711114456187839ea2270c7c13883b0a22307dc304510f8f46237446f88051002250c4aa87b10cbe1f3a886c81d127e22f2885c67312aa24564a38914a213254c4a851078e9a1f22882c5fb0db208a431051038812111a880c76d0fd143fe35c86bd19e1195603e80830615194e32980870ca9) (ReplayFast.packedGroup 6 0xfc103420f807e083a105c03f0415083601f820c8843010421043b18f5a0ec21d9c7ad07650ed63d683b4876f1eb41db511b8f42446a3e4c7a90f911f0e3d487c28f831ea43e0528b8f424a2a011c03f004549ae356926aa39f01448e75155808245523fec7fd00294a86073929f889a1a0294ecc9717320b7c5b0529b888617f42058736a5331cdc0879294a52f13f427f8030a52b1a2434380a523654906920836e890f00b40128486a5271b04308529188121102947c71d0e4a1e4a246c5fb04521232946c6a103ee0a1a945c7a50f4634fa944c5ff0d12082c15452878be617d46a152278e92489a942c2ff0ddd449e3ad875d1a3941ce2e091269f5b3eb415c907287170e341c552838eca1d242bb8796a4af1b243608bc2890b00a42429256903b13dc293479d8e9220723cdc79b0e321e72940c46108ca10322c4c5890bd949fe368927d88fa134a1c5c38b011149e693c8189031a3cda93ccffd030a3dd293bc7670ca20e2c3ca402380e2008c10552758bde06942f251f78e9216143c9517b8ece0e340988370a22b1b4491b50618f4247da7b4d10911f52a163d0917a921300f4020890892a3254c4a891d4922f1d0434e87b38f421eca437c26b055101ae437806b24d6280c01f832913da26441e581f7122e49e2438c92710e1245e0358271065249ac2be92769213160429148dd80760104257406b80d61cc438e8a84910f05e46fe406b80d621be91c89b48f6b1b4426a46f98f421ed2247c25f2229123632287631cb50a36146869080d727b43b38a03065201d403c857d00d60c04247848d07b600fc4c883cb03ee4172246c07500f20c0434e85f30e860ca418f848d141626441e581f7134627c436482590eb6221c1f192750d0a1be4311860511f623fc4a9893b120a21bc30882b7050d221e01f83ed20c11bbe36886fc891f191436686f8891b0fbc77c406b94061a742f987670e861e8401d80410afa242477c8a0b13461b2403589cb0782097c18783e5073e221c4468953124e250c48b87b90ce6166423684ad139e123c2468f6880d71a743b387a1007601ac00d803f00f20c7c13583b907620aa40b283bb12e249fc32286ef0456453c93e836f08da1ee43c489430e6e254c27788dd0b2a279293fc31f07620eec1dc81650d3a1e84035801b00f227942cf87b91286254c46e921913ba477411586cd0c3a457421e846d13aa16d42c9521989e216cc2c8517b8f6645ec90c48bb924e22ea93dc5b30f9d2426484864513e2242431183e314061a742f987430f4200ec02089a30d8a0fb44e583c104be0c3c93d839ea4fb00ec02085990b4212bc4e751f7a3ee221a93dc887111a254c49388fb1286245c30187b90ce61664246846d095a273a93cc3db20b949de18f83eb24eb0f841d8526b807600fc17b82670551498e14388ff127621ba91cc74b2471497634286fca4b30f741565239807a00fc18b8389069d48b60fb8e429e6308bc7394f23a4ba01a2484c74912110b1616282cd07713c2613883eb05b13be636787e29d571a141544e77807a00ec0208f390c023cc272dc6cd0c3d391636886f69c7315e43c94dfb8b021e4a484c5810ece1e4a45cc909127622e26c2c31f06dd15f66c2857c9ba715dc2ac4d85807a0104396871b103924064938900950b00f4020881d8b02149a063c045127e207406348d5808a031a405c6c10c1d1e7e499880b00d11cbe46381d711322142340c4eb0ccb48b4034457d8cca1c6c3919239150a194434086fd1cee391492c92710c8a188c3cf872f0dc23c2471c88d50f223614044857d02aa056c6e9926b1df2113493980351bf6011c75581491e12039434086fd24c609e417b8f2303ca49d472d823906663c760348f1d03f149d6397872322da0dca939c7410d3a17cc1a7834d03e20eec30287b324db23fc49d8948a4c71eb4931526b8e5e1eb438d8443005e3c8c17b8209069e498e1ed92651da13c8e397872304560dca6c2ceab02923c2407280f101da36146d6808d008a031c40e893f1e2b21240ee48d59e121c6c39192711c7203943ba8f1508b2052c27588c1126623542b946658e361c8c91c8a850ca21a0437e925924e21914370877509623c2471c80e51e461e5c78a814b0cca111493680ed24c519967848f1508b212c439687230a5a15c446a8933118213b4332926d0abe03b4775c15301111996244844122de00a477584930cca3612791cf0924d615f404480ed1b5a49b425d85471e4549ae258844524da03b493542c7858e08aa938d23f247a1e5a937c8d1106b24fc41a526b8b120222934c90b11c548f60ae923ca4b31a04345804d00a6134492c879124d249b4935492d928e24b438b526d9e123be425c8daca4d71cb402780530e46157c5168f150a723be2934c04f1bf5499e25c8539145949969328b4d07822d0a932c3c507962f12931c38d0111491e0eb924710714986469882b928220aa924d24903bd497e22a8572a4bb490c404525b909a077a92cc051009e1c8c3978372a2cf03e40954e458d02391437e487790fe21da40ad1671029495e22184d6a4ab013c0288376a4a71d14497c93b125e1c5a928c821249f24cc46a524d9092492e49f881ca4932354923c9331099487e923921f1a15491e2d985b719d939165428e7724721c8c38d85810f2e0e3432887230e36)) (q (ReplayFast.packedGroup 6 0x4d929bdc0ef01814de608b9377905620da9bac6d70d214dce07480c0a6e31b243eb536f8e9e0f4c18c87c30cfa0eda9b6c31f06e14dae11d9204a6d31cec37c5367903220ba9b2c3eb04e20ee29b1c47309394d7e902935ea6c305941db535f91ae15ba9aec6b107aa1f0a9adc22906ed4d6607084ed248a02c29abc6a30f6d4abe1c492aea6ab1db41f787e2a6a71a141dc53418ea21d9c9a053518ea21cda9a7c6d70ede10f430e534d83ee1d14302534b8ce20e9a9a4c70f0fad4d1e1e0848ea55f0c5c95753458e9e1f0a492c76d0dba24929a1c757125d4d061c48796a67f099c155533d84ce0b5299dc2670d214cb6351932ca6731a743528b769bf71d846fd5337a3b21a4299ac7b123261f4a999c7610fc94cc60498030a65f1a943d84bc18d922f0296fc74325bd4ad635192b4a36b1d0c88791b4a65b1a945b2532b86320eca994d1750fa544d63659134a64f09dc1da532588ee11cc6545323879a1d0c37c53219022250a903d20703a94c7e3cf8820a63b0204210531ba2fa164a98cc41d0a414c5e21d8030a62b0c641a6531387a61f22988c30f07494c3e12d83a2a61b09ac1d8530b86321cda984c66509cd4c1e3aa873b25f14c1634e87410f614c0e1359162a60309d413b91e4a5ff025c89c52fd84060a9a97dc7690daa1f8297cd10f0b1e198c33487b123261f3a97bc89b11814bd6884858f0cd21f3a979c9010c054bc62b284230a7d4bbe8c987b2a5db1b6430e46b58d6a1a42975c403087d4ba636a87690c421874973c2490cb94b9627b8520a5c7041419d8124a5c346fc2c752df879a1ee296ec415114e01a296dc46108c61e4a96cc5a709494b5e499877b25ab232449a52d3925a2552968c379069516163a485850f2d4b3e4008936a39711bc8e552cd8b4e1792965c2550cad4b2639e86270ef94b1e12a865aa58b20244338212a58716a429252c18a7e232c47052bf90f2202295ec15902494aee13883b0a573041409242f1901221e417852b78b4e17ba95ad17d0f714ace120823312554ac600a881ea55f1d2c1a652ad8d5e1f02955c47d09994aa63b087e0a54f1a8c3d852a1a2fa1be294fc73b25271a8c2cd921922fa1ec2939d217074548f645d88e2a4631abc2d687c0a43313c42cd84730b1d483e36d91fb8b861f828e5c7a104be0f1c8e551d184a6195a8bfc4770b1d45ae404887905e5459e34e87b8a283094c32d513584b22462267c683099d447e2018442a217012c950507380964a7a4a9c7a124e5251e3d1910a92831e948bf46618f421982242c01f090924fe239913491cb0144472493b82e245aa49cc0e5246124ce3af920e898b014c26249318b6a447a495c5f52525249e3b99072924b1eac8e842c58f5a0b12247c7a7091d24760239166901717d440542c780a20b1a48dc251247924163d192188a5700dc29548fd81e245021d1c7a70745180e2f98602822f00d408b460f8bea183a0fdc03703f507f601b81fc83f300dc0fc44178072105a20ac0390829106601c8418816300cc05840ad806602b2057c033015d02ce01980b28257011c095412f808e04ba096c047025904a60238128823700d408d40c5808a0312064c045019108560248214842f012410b42138092084a10dc0490435047601a811c883700e420d41ff806e07fa10cc0490431046601a8118885f012c2174431809610c2216c04b085910ce02584328fa71e8c3e946118bea1842436c94710d923e64a388fc9023254c40848c992a62412461c9531191228e48e88a290cb24744324859923a216240cc91d1031208e48e8822915f247446148ad923a22ba450c9331141218e4998862907324cc41c482d926620b244dc933115921ce44d8872908f226c42348cf91f2233a45bc8f9116d211647c88449233249c8fd4911924e249247fc93b127123de49d88fe9133226447b48ef913223ba453c899114d243e44c891091b7226446d48c79132231a458c899116123d647a890e912f23d444b487991ea21e2433c8f510cd216e47a885a802b250400a489f9282227a3fec93f0ff9224e49f889290bf24fc42f471792621c5a408c92b0e2d19ce48d8672901f24643394069902201a2404c80f00d1201e40480688fff201c03440158ffe0052894c3e50d921e8c0b3825f225146e635c85f523714a964aa88df928e237c2cb51eb8f4647aa1cfc7a7073d0e9e3d383a687431e9c1d043a58f4e0e923d8c7a10f611ee63d087b88f6f1e843db47d78f461f5a2c9c7a50b25165e3d285968b1f1e942c745918f4a16422cac7a50b2918162f986048c0f17cc30346098be61822948c05325214a163569284a50317f49404ef98f563be272dc5fb1cb5237635588dc8afb1ea42be49458f56251205dc0f10175441e3d49106a2df014c8b751bb84d646ea8cdc6df23351f1e3d487c6a35f1b1c8d751638f5a458a8adc24322b5154e01e8552a28f00f48a3513d82b244f2951c095227d08ae028822a8887014c221444780a6111a220c053088110fe029843e888b014c22247e58f561f923f1c7ab0fc51f9e3d587e68fc31eac3f047e98f561fa2880c7ab2201082601f820887731eb41dc47c58f521f1205fc03b017d02f601d80bc83df17fc0f7440d8bfa1032092c03d0249034602680d08c4317ec31040c18076030230fc5fb0c3d18762fd861c840f) (q (ReplayFast.packedGroup 6 0x165a9f2c25502ba4f92a2bc74726b9515636686450ded514e29384a10a49210e4118842a8a34af4293544f87a64d129a8c4f726a151363b38370a897200c4ad91aea56b48642cd92b48e034bbc3e746ff8e0219d437f49338bea24ca9aac6cf26a951268be8594a88f1ec48be917ea8731da4a1c52cf8f624b3c3bd51fb8db61fbc8fd52d78d7a17d431592d6a88b23244a1544392962444374443d887a1dbc2ac527b8eba49eaa20c767223950fe39b810506324af2a1ec6350ef550ee35785ad220d50e61f793dea86f13dc9c0514d8bf6453288ec7ad223950d64ab88ff0ef550ce3a8834a8ac3172c2b05407a80e1deaa18c77d11fe248a496c5a90f910e76336839d125950be3549182a85b4734435542b8b864beaa14c1e30bd9509e3018499116e240a107c24f041d509629085230e4e13ec95e8796a8471c9c27c87932843119c210541f8a42148c39383450f2d50763fb9230a8371fdc8c15419885646bc2db8959117612faa0bc4f7124d50563d5876d276d504e3f59182a81f1a5c5c88741281e1ec2a08c41d08194b464ac8957120223fc302877d03e24b42a07c59f171d23e647c8920a81b13144ab540b8c6a1814a03877ca81318d4301540791f224da979d2f3127924a64398928a80b189430154038ece0e248b054018e860f043d953ffa34e1f3a035c65100d602229bac2bf04251e1e221843f22ae4dd2085c7910f0e0d7430f41098216042439b53fd88fa1b7c9e948b18026002c25c88d5085a22c441353fb8db20b429fcd3ed0ffd12be07c811a894f12bc33d84a6a7ef039439784e4a7eb045c9f9c37b110620c29f8c85b114908563068214a7df039492d53ed906a04a29f5c03301c21ffa9f4c67d0d1e12aa9f3c18502314f963c68392a7c703ec0b88118a493019c031805f249215aa9f0c5dd0df913562008414899f133c26a53df8daa1fa2176c80910f20bb29eec415114e206a9edc76d07f61f929ecc46308894f5e38c87270a494f5633a868309554f4e359933aa7a3189468d53cf8f22196a9e6c091018d482634b9208a79711443cf53c9862e39428c8c773026e46448ee53c78ee21b64114861ea78b1ac43a787c886eb08e401b8047027e48121b6c3750e520db29e1c53902554f060f3805d00be219c441885b042e0dfc31381fca77f140c2898736a77b20e409553bb81f204629dcc11926ee24729dbc3170e6d07b60f6820aa76b0d0409253b3822e4ec600580aca75f0d841aa8736a75b0d9439b5367a6ce04629d5c0fb02f204629d4c82311e54e9e04a80bca74b023446a80af2747490c40f53a1864600c2274c4e9104144c60b4884110251f4688491310fa14e66399872506e54e2e3d39387123222344ac87d0a70f1c2c3899385a33a4c1e88b839ea46b092c1055209a3561ec28f7c24d041139463b3836e9bb701049044dd7a40a01a441d88b10256004c216472d8b6644a2262c8ff0ef90a3e368847d0b8a134c35584cd051e1bec12a9387246a03a48a1815d098a4b62391c5b3260d1a363a891e50a4d131625085e6851f1b4423e85c509a6376c35586f5098a1a4414784a90da211f426980ed099a1aac1ad938523de447a262c7f90da211f42e284d30d5606fc0dc81ad019a09449c586f5099a131424484b10dc21a34391872d0aba4e1488f8e51095202ec6eb8c6ca70b0d6c1ab8e5aa61303f40944f1181b2035c8184f0382b20d141c94efd81222352770c0e501b63e22274c8390251138e271806109d1379e3b886209bb711f435586d10bf6376c3c682550cb2118c6f384cc9bb71c942fd85ff098a1aac23e938709121b4425886e10df609441ab8ee1009a4e2c0e280cd035a06e40df84cd23664a5c9c280f7223e1124254829b1dfa3c0c6ed8c6c9e0717ec36886ab0df63b840df847d038a13349c3804d0e4a03349c28251010a1cc40dc87332366043c3ba812107253bf677d8e6d1e1e38bc6f88edf009208d4072813d26113b8636886ab0bf611f49cc84d09d0f116478244c588fa1b4426284d11c2f07142664def9dde39b43068f0e9bcf1e3412a865908ce174c2524643901223d43214ddb9bce14d46ed8f009bcf376449c8dec9bb7138c46088c7107221446ed85351baa37947438dd89bb738cc6fa814b0251375e6f7845909c62304463883910a2375c29a8141025203f470b4dd79bae379c6ed8e8782ea03940a581d69bdf3c0c29a8dee9ca31aac3688e5105b61bec12a8e6f88c61962728c2790d5611f488f84a909121b4425886e127421a4477e8ee11d0e114c37a8357052e3c447378e5109c608d430081e703f6216c46253a18d5611f488f84a9091212c437085fd0bfe3bec76f8e850886114c37a825106ae4e440428f0f072639b47278329046a079c0fc885d118e138a147c251051d131636886ab0c16131423e84d3035a4e7e2d385e6a52f4a5c2ae539d8e524e6e39a855ca733131426942c384be0b0a88fc45f223d47be128805308fa4e1c21a808902a647ba9cbd2c9272b23fc4ab44c58ba616f4262539383ce07e29c8c29704114c2601c9308a71f0f0c55d538da71a0ef41df8aa6a71b2d341e48acc851f0a3c9c5c2cd01da0c029c4c3cd154d4e1e020803b09514e162fe87310886172c26981bf0ab94e0e35287b6a6ff09ac9bf935ca7031eb418f9120a6ff1c841db537d863e) (ReplayFast.packedGroup 6 0x1ac48c1926f066a0f5c39287310bf61c743df87f50fee176c32985250a42055c02c9147024a157407b911f25b605346fa845928f620fc46d856b0ae614d43bc8f1e9beb19fc34384cd1bea37ac25b853319ae37542c58df2a8f704aca0dc5350a723bca96dc67f0d0e133439287310aba3c2c7868df11c223bbc2c584b70a7a335a937c33507ae17ec75487bf0fea1fdc2ed85e30ca63a9c74f845b1d4a3a84398871d0a4a055c02c81251bc203dc0a0853513ef04ac937856a821714cc08543358d62506c19a8e2307ae27dc754516b8c4a323a4fbc5fb0f7e1fd475186531d4e27dc626d49128f527de0c6818902ee35b46dd94b91c090cd61eb86b104f252cc19a8241189a4b6c0a49481297a5274a5887bf295a0a7c14d94bf1b6a36e401b8dc708b61b9c4fb916aa97f06247298e8906663bfc3738bd4a97b19fc3fb86f6a90352cca5e87f7290152f61eb86b1230651e63df87f528f14b6e626833507ae17ec71b8db30f7e1fd43fb8e31296a064c6b2829f05363e1c71092db17f62fdc5ffc62517fd4b6e2fd8e2d0dce2fd43138bf8989b0cd41eb86b125b638dc3df87f50fee51e43bc8e2f0a2a3132a5bc0d524094b6e1eb833504821ac40a494b10f7e1fd43fb94b5296e4b6ca3c54bb853652e470152db82920904a568779053e0a6ca5c92db1c2152e68a3806f137d4b6e08886870bf617f42eb815b0afe15d48a394a525b6110c6ff8e151c1e034c7068037096e1b9c83954b780b205dc0b98df31afa011c14f829b1ca63a2401b80e328f20774a55884d0a2a1e7c22b8ee2a96b5274a3d4335a9663c94a5983d70f7e1fdc3f58335296a51fc02cc14f00b1205640a81d6a96b00f4a378e350106049407b80ff1bee05240ec8951a7da212219acf191c6a1c9439985fb1b9e062455d833528fa0ccc8b68add15be2b9c57086950c0a0dbc47d83e312a152ce2fd94b10fea1fdc32954b18d62460aa57c5fb04aa196404283929f1f17fc7c754818d625202a56c1d3257e52ac0c68d790ef235b2a55cea30ef23c2aa54ce9f1d32124c6b654a78e621c7429054a58a2a049425294a3804a02f2a50ce051bfe0ccc6d8549f8c0238a2a4ec5fb29235244a4dc62b15bd52668b69398a92f04f4095516b81c645aaa4ac04b008e37aaa49cf251e261de475454918bf6523e59686271649523606584d2989b38b471886870bf612947148491189a189c627548b8bfe5226127820aa90f093c154548585fe1bf2a41c8f51011151e2fd85fd0a8e110a4b5c2b905d925a64b4896b0111520633f86f6a4771c94399923a937f00f44df547f8e4a1ccc2fd85ff06e20dcc1fb822aa8fb395c6e783331d4d51ee2fd8b33964e2ccc3128b2ea8f317ec3298c8f15c627f46438c950c4a51baa3bc069114e106aa39c5fb00e601c432b54719c6235f40c281731b96154c709546f9e3238d40bb8189138e38646e7806f228d51b69d68d7d030a372a9d6c189031a357a96dcdb9228e380a95fd2bf1c6235f40c281731b96517c70952bfa57e35940bb81891ac6517c6af52bf831a06040c98dfd28be36ca8b9c177031238442a98dc8938f3c640bb89c69f7b1e7ca3742e9a57e0ba27d7c1610112094412682a89f4f1c9438e92da9f1f09341054f879c4638741998db29f073bcc78685391be939be25c910a9b5b1cc438e8524938f386478c8189031a373c6c089bf8202186e04a91b28c3317ec04280830cad161636d85cf220115be35d87552339015e02380571f0d155e8b9856a8217116425b842d25ee1392084c8ad11ad015e02580491f6a3e5c2ab86170c32186c2b780570f26042c3ca405780ae01247cb835d1f4e36ac6d6804b1f6a155c30d856f0212185c7e1916d1f1e16147de8779138e51b419981251f0516160248f9700ae45b47c78dab1b5a012c7da85570c3615bc30b8fc306ca1cdc9df85050b0915be0258fb500923e5c2ab86171f86186c02b8dad1b561c841ae916d1f4e3e3c2b78fbd277e145c2c2cfaf28e63e0a2abc05700923e5c0258fb5009e36b46d5836b06ca0d747d385570a9a15449418fbd22da39bc7c7856f1f85155e7d380491f2e012c7da911f1f5e16143a4916d1f1e39bc7e1856f0c023ef44df85170aad39be1248e6e8b0b012c7da911f1f4e01247cb8dad2536118423185851f7a45b47e18faf14fe3e3a2b7c74914fe1de47d789c70a3e155e1998f8280b303fc092405780923e5c0258fb51b5a36ac3a893ad00b2015c3a880491f2e012c7da804f1b5a36ac1b3836b06ca0d748b8929b0e6e3e9c30b8619044e13e47e1843f0ef23ef4282834f0b8a00fc8ec84d280b327fc02b8751065201247cb804b1f6a001c02a8dad1b561dd42ab8f83023620cc46d947100963ed402a80590a5a15342b78fbc8aaf1d44a3887510aa20cec941405780923e5c2ab804b1f6a118c7e184611f7a0ca402a805900ae1de4442c37f110a236c2b94a7f8ef2180453f54759146235aa39c3330c0226faa38c04f06d60d941ae87950c2e4a6a2abc35d1f4d15462a885570e6d4eb62a88557275951be42681dca8db053c0a98f8306663e9aa35c74d246151a60789138a8cf0c7c3b8837097031d0c3a08b80a8cb0c9413a83b0a8c7055c09254618d660ab2a2fc15b228d502639e9408a8bb1aac07784aaa8b7013c02681d0a6c34d842cb545989e2)))) (q (q (ReplayFast.packedGroup 6 0x5536230843eaa97212c0ef554981f253e2aa2c0932a89551e2298493030a2bb49fb85b115d5551607480bc86b714f4216435386b60d4c39b554389ca230445e88a12496105400788d4aa83141428b93aeaa7f1b6c3f3553d801e02ba9e5c04b279554ee00c8021011154e600b801f011154de22684b709c94ece92193b2aa6b10142105533824a1d2408255318096100496e552f84aa1962a96c6d70c3d54ae1a292bca7c7050c9f15529821a05baa93c3450aa5025e04b80990d21549601a81df10962134415879f000e0462a91c4bb11a9548615f80c4aa3f12e446a54d3806a534aa8ec035028e1164a69551b811a124c05854858d5a5212a8cc5a92a2f1d343e2551581d244e2a89c03b01de0222a88c6db0fd1543e39d87b2a78b0f5c9e244cb898e132c348550d81f60ccc08b550b90125426441837aaa0f0124228860d101254164338216a6d700dc0a0804708ba4daa4a8c13d01fa2542930c147023249842b5550384720deaa80c445088e020401480d0a9ff13dc2bb87490a4d4ee609d80f902fa4ee2a7ed377023153ee4569205000610b2a7cc18929ef075c8b48118a9eb117c26492eaa9e7024406254d1a9a2062c0ba8d62a9e30a9c15680f1017953be29c8df6a2a7454c1638370a9db026c8d9461ba94a186aa75c04d00da0b64184432f865e38fc74b83371b7553a606b8da0a9cf1b9c71654e587123e3aa71c7310e3a103c2934be18c1a2f82a70c13b29bf03e409454dd8e4a1ccc0d681a706ed530e3128ccc97ef17ec5f98bf70c562fd2a5fd4bf1dce114c7824f31a9863cc472b54db802207e2a6cc3372725535e37a8652a9ab052c0a18dc8a9a74814417811892a325440ea54d19c1205cc6b84383831636046b98d791aba11741208382a99f3a5c0c58d6ca99b00fc01d82aca9971de4022880c870700e43bc804501ae0e0a690c6890e6617fc38e82ab054e26fc69054c981ba531e04780aca46b17fc91a54c581ce03646d053d18b5a1082690c34d0415344e2fd8d2127a2344a5ffc1af05b12fee5ff8bfa865f53146df832f1b69531619883331c85530e11d82351c75530601c80371c8d52fe22d84571db93c760f38f1ca97b52f40c381751b6152f66df81711c1152ee06e80e51aed4ece41593b2a95f2bc43138aee99f333e46b881851b7d33e60c38cf8a94b007c03680bca93b52d470c547b854e51c61a38f8e866b1ac419a871d125945ce02480451b21455604980d09f5f0fdc1684cf98316357a4b5c6e712d531366268e8f046239ca626c23f046a39722a3c4610a8d0cd634386890bf617f435883d7066a4554626816129621efc3c787f70bae52bc68c8e77072601c403c822d04a2091c7d7949d19f215d42214cf9a8e21a1c33f84cd294a00d48b9804b19f238d4a378f051d1e050c071910b889a481a67cd4b522161144a3d8e2d0dce33e2a3dc04b006a050ca3d80e3240a03e429e94b3907604aa885ce2103123a2267cc4b7006a17ec67c8e1f1cba050c8855173a2e638aaa52c5fb1b9e371c6dc8db70dce370c67cc4b70c1a33e2a4ec161294951c67198f171e3e52d40c494710aa63732a48ce2902e2382a626c6b1189a460a9cbcdc30a7236ba96dd4b51e4939de03f807d0725346e15c8da8989b0cd41eb87310bf617f43fa8c4d1a32249c2214d19810a021c1c94c4d87ae0cd48aa87bf0fea1fdc3f58d1b0b5e1704a578c4d0e621c7473b8e351c56346470f860d1a1e14e4a488dd89a331cc438e8d189cef52bc62683790bf652748b985391cee2c4c5878b0d162e1d5c9cb92109cef52bc626949d0a7236b40888f030aa64b6c1238e771a1e183473854ad8dce3a228b9cef11dea52d48b981890aa6370aa4ed4af0e621c74a3d94b51bee524602c8524a8f751ec2a9946d00760254a48804f020e46caa48cdaf290306246f9547ba8f6384c6f9817100b2372aa3dc18902ee36c402c8dd4a8e33c5c0bb8e14a2e73bc40bb8e0c9cef113c025814b1f1e06340c481771ac64b6c6d88dff297600dc11d80e30aad346e3fa87f707ae0cd4a5791550f7e313439287310ab245cc38e8e771c6a38ac71985331a1e183470f8d19848e3c0c2924d0f8bf6343c68d86351a3139de19a83d70fea52bc3df91551f1e052c73b8f1928e2394c778845d053600dc11d804b1d1251e60718fbc9cef1fdc3df85fb03124b6c73b9479191a189c64254798fee51e273bc7bf0fee51e40c492db031a17ec73b941b8c56320a96dd46f007a373a73bc6351cae39dca375173a96a3c7c77a853315b131362fd8e2f1e163c3c8b98c4ca4df04f40a18df100b237228aac33507ae19fc34387310bf617f438e86b102ba4b6ca5887bf0fea1fdc2ed94af0726249c0438251048e110c26691551df63c347878e851bde3bbc37384b719f145563448f8f02ba0e4c12882a90bfa17ec0438443048e08b403c8071295e1c9439887330e3a455405b91b30a4a03dc08080ff06ee52540d6926f1e0239347768f051d0636846f68535006e114406c81410aad49be22c8df5028204a441f88db283615aa8aac15d0726021c398871d22aa148219ac71d0d620cd493792db8bc6177c3e0526f8e3a0cd41eb926f0e4a1cc42fd92db1df60534a5887bf0fea1fdc2ed86531e0a1de422e85250a4215cc0ab805911a204946f6855d106a03dc88f947aa5b7) (ReplayFast.packedGroup 6 0x589e1ab82d4925324a4376562581ca491a44bc8971079588e26c86e8ac43502447cc8f90dd1587e3af892eac3b1b543b4861eaa23170ca88561b807e00ec15243f98dba0fe4880561988ca179a664c6990d2a3322b0bc47d0955444e3898918a07f0f848894fe981561a9c1444f639fd23d8c0c2903eac2b1a9c48c561384a20c02b08c191032640fab07c26b06320f441db530387a24c0ab06c4770b2d461635e9184ac1718ac3754d518c6a3542b04c3ef07721a148f05607893e128c348540b8d2a502ab02c4730b29580e04b80bcac0353c404a82aca3e30f548f855ff8d2a18d4a0488f90dd557f623e91f2abef03c406055f58d5e482aac2d585076d3f26afa8fc9031257daafdc7630c3d57e61f59112abab0fc4aea55f79f9205f480a4fc99f9205dc7e755f5a0663f840b89018a6b7091c11548c99192247a7cecf9d097a4232858c22927f542a63b8935aa01342c4804853d215157ce3158d448147028c04a84aaabe30aacaa2933cabdf013c02681ceabdb34f468085b11a5157ae055942cabd344643429100abcf1d5c35c862b0c224b543be48cf919e150aaf2c5c5019e0732af1c90b0c25578617b919aa3e71b7c8f9493f88fa1aac93f9515095519ce23986731232486c471893ea5c349ec27885b325c22552aefc095017d56f62d595bcabbb118c32e55db8d5a1bf297ec26925f9576648089110c0a0a0437555d784521dc49e3836f0c460de43be55d584e2458aae9c0cb099d5746137822303dd573e34e87410c09573621d84ccab97089c0f7531b88e6166c98d9304ab931a5431a89011222502424886e8ab8f095432e52158db24f1c1148623242957161359118ab5315249e395a788c610faa16c2df04b250b41445431a8621baa7a8c0ab07923d42439c3cb04b20b7c88d928d10e6253a977d2ef23395666a009217268d54960a19524910b0534442406b8c9e01aa6ebc0471bad4c2e22a930aaa1308e4a8454f7828653daa9ec0e12a7954c62259530a9fb04fca7e5507846a541aa75c07129d5348633b8d20a9f7012ca7d54f9828653e2a11c50328454fd60a293f4a5af1d7c96b541f8e96507a94dc053253525062398940870305341c0556388b256a2a81c45d2b4d491e07e9246a83304f4a8145bb812216ea871c75521c54e1e09e95629163036c458466f8d8e50621cec66f0739199e3339386a51319dc944493b806a24eaab3c45d2acd55a60a29598aa1b0514a86552381b655a2a8fc0db2a3d546e06d9522a78705049e154d981b6546aa14c22f29b149be0a5926e8c3700ec30d53e782864f9a9d2c0d52749085611a8214a79f09549e7538f8b8a50a21dec3bd271d4e261e59388a5931d5c9644dfb8fde37eaae1c24f0a3d561e1e995868033048400c5393845e4e4aa04c695281153260b994c8a7930e249e449338d8624ca9bfc3d526fd4e4612593909e23036c7884ee181ce3b82959c75b25654cb634b932ca6731a5c99c492b8eb624aa48ec13b1239202e3ad880a858f091416348fd84a223f2ac6c7f52b1950be3fb942eaa2b024ca8a4057808a015a8aac0e922a94f7e1fd8584a5d71da49ef467988be4baa2bec6790af945be22f916ea2b700fc8ad55c18dbe033c16c55bf87de446299fc2f7267d4d161eb9344ab6f16d42c947e38eda1f8a911d12f0fad15b612892228ad315a4032856ca7e3115c30080bd2272122413c841b27e256daadec6af0f91147e23386588a17142c28f8736821314ccade81090ad556f629984b708590e063bc83809baf375ca7d8001296556ee0438081061156e602381410f3d56de11a86012b6b079c0fd55b389760322ad8c6d10df656be33d84d2ab5b03ec0a395ab82fa0462ad4c4bb09c9569e12095a5829a1e7aad1c6ad0df5559e0a69566801300e4450879f00121052ad0c0f12af9567e06a808d0976548caced10d09c9566e342868f09ad4ec608c827927615666199811cab2f20bc08d5595a5d2194aac9c6750d0a0a9aac8c0a301421a4205ac0b5006151d62298491261751d420a431d8f5a4c2a18dc31b063a476224cc46f0931563e8d486ecab1b1d1c918558b8a4614843a8914689d33bf407e84e885af492c41a88d5001604a2167c2d70d0a0b3aac4c5f50d724732ac3d1630e9e561633e87c8aaf355e425255839296240430454058d2a5012ac0c539217155fe077957d812a44e2abdc6ab04a6376c25250eb8d2e5002871c73b0e013eee7dd90eb0972438aabcc6b32272129aa6fc0f929bd0d6e2298401096e0d6a9ddc13b277554f6a9b84b72a7955de13c820caaeb162c58554fd86fe53f40945573892a064cab8c08d01aa02baaa7c4b72a9d16e62c585b8aadf079c109556d8072114c9024815902a02baab5c461011155a6048951eaacf1de42b9556589121392ab1c17103ad4f7624993dd2aa50abe41d8128854b0a9433e82ae8d1b14b40954019804a008400c802b0d1955863b88658aabf057ca895475a8ea15aaaaec8db0ad5556e0bc9550aab3118c2215557894202f2aaac0ef017945a68b481d4a75303bc89c45bb81b612ec2c588d5275216eaaa9c0e1092602baaa8c08f015d55260a195488b931dac2e49510aa7b230445f889b248654f4aa7c44d0859491e09e9247025553f6441883ca9bf04eca7e94de86d3035424984bb27490d8e1b183690e6d)) (q (ReplayFast.packedGroup 6 0x171c3f2540d8eaa5034b6557538d7a1afc5d6575198fa18d463b4d498c5618946a454838b021d243cb4641a9061902ba7c4cd2e9b1184221574b881e1482ba1c59d2e855d262ce92e0ae8f1b1c97057458d764b82ba1c6a701562502ba0c75d23f95ae63b38798a52f167cb9351dd8b8e4f6a896c5b1252515864009304887316cc94944358eaa1f3a050c1370ee6172c36f80cf07ee44b40e796b90872088c10e91dd252e15842ae80a1086a1cd416a891b06e147760af808908c2133a21cc3f70b9646448ee95c1087209cc9d056b9819e1b7c07996b8a82f15d4a0b522189ee4882b9fc027005605ba78ec22f1e395cf604680c4ae770a6cad0573980924812b9bc7470f814e1e2328041009a03b42b6524d81ae4e1c92694f2a5e74b2431392f2ae6b0f545e1573382ae451ab98c0f106155cbe35586faae5b02fcaef8277076d5cae2278108ae531af490451ff8da247fab4ac8032d295c9e27885b122fd49b6ae7926d26094d8e2ce9362a9933c8ca6457258b624ad2b91c0f929a55c862398918ae3f0f045ed56a78e665a9ab2cc4572cb158460c29610aac7036cab155b381b656ca1c0c241070122c622688b0887b16f421e56df8eba5b7ab57c75b2d5d599e355967ca6771ea499d55cb8d12599a664c69719910c8619095caa69b1a849a653cf88d24f3a6fdc7491bf55c768a18089009a133a9fcc04927f10e0e0a48382a5a31cf4968568980fe19725e1c6b1220d2ed65da8bc308562eaa93cd68901da073a5a5c3bf07862d2a828d27920a23f5c0c98f4aa68b0efc1e18bdb193e4d145b149458cea2512b39c7692ce519b647088e7125e486c33683a4a55b1aac37b957b0df91d3e3a792acae371fc457052318e9e48c2b8cc7eb0fe2325ab1fc0e32c7d5c5e3f88c6e97eb18ac3138bf4ae2b0f0c5b157138b7a179ab88cc8b0c6a32628c2c69923095c3e93687b0ae1b100c210534b911246fc9a5570b905a4eea5ffc1b117fd032e06580f48b1b1634b7d57098d761ba2b83c6a30d3a2bba99bc6d1266d27de0a089f6ae0b137425f56f58ea21484292841f2de95c0e29285290afe10829a5d34b0b2d5c060f49488adff1e9c364825f12315bf63a787c490bb236c42e56fb8f4e096c34d891889bf137c2708556adf35024a1e840f0aca1482a1ec73d28795b5e3d496d6adef17142f556f582460222b79c5750b7a17929a2c6b126895bc6572816718fd5bbe13386d305ee0b424aed21b12ba223c40184f10b661f5cb76c6690b2d1dbe27b85750ab6157438c876f2dd745bc29356e98c5624ca21ec4f70aea10f2b73c1672c0b1674b0256e58b6e31a25f1c6c717c55b8e2498814adc31b1c2da87d6adbf1b1c2db87d6adbb0a2c14c8690adb7096416f8fe8adb309ac18056d78dbe4ceab10c6352c415b5634b87b0abc709448af44ad809e01340e341db808200ec25641d983b201740ed48cdabc62332b69d2a7232646bab68c25f2d6d501e31a94072811513e1e991630cfa513ab67c7a704b658562379614ad9b18ac30756cb8eaa47f2b64c905225f44bc93d56c78d7649ea407c6a1101d5b16ac8816ea2270f0c12d869b22255b0e88b856ead8317ec3298f24acbb1dc4b2e5555812a5552b5fc30f0eaa4e161f286c904be4e12b5ec60506561df2b5dc0cf0dbe5ae68f9868f05a95ade365846f2399594623b9650ad6b1a1415556b38d92438ab58c6ad05515abe3608612ad5b57e4a32822aad5725349915273a4e61be2a00c25f07494c86187932128015aa634a8918ad4f1c748ad834aa7430c849d056a5a17e43243bc90a2ad4702ac7af56a1abee1bf2b4fc76b0e6d0cf619e8736ad3b00fc01e8350ad371b1c237938aad331afcaff5697817e577c13b91b0ad2b2534953512d87ee44b2b49c31506261ff442981f8ad231b248ce568f87ee575a72dc7711cb55a36121822aad171aec34b92ee8ccf19b43335689839e072c04d80d0a3eb01443d686ab0da64df4138822302d6599c8fa5687811a035405856858aba156c27e84408fc70fec3f156838eda5a061fd8ef8acc359841dc567f875a1a42b3ec47d095159ee1fd91008b9b0fec2e69100acf30f54ae2537981f204ec9bc5677a7be2c0ab3ac46d094959ce36a861ca6771ac419a933aace31dac36e85cd07f959be3b58558acdb1b741fec3fd0fd159ae2fa86c308ee2462b34c77106dd4d0e2fa9342accf1c9418f83ed236205b492a816b23655996053819aacc7054c906535f88ba4d7ab30c26b07c1597e1fb9214a227444c1d255fd8b8a57f2b2ec6d70c39596e31295ce8e971d9c3a583890f3122fe44f88be876b0ee41da831907c159663008416acaf116c3cf565588aa4d7ab29c31926c957961f895e4a3971a8c36591caaca31b2c48c564f896e183ab26c05100a61882b05c6b92c15592e043822aac93108c3095245a48a1392b23d11f099959160f4822aac871ae431587570c2159061f79302ac7f138406e86ed0cd2126ab1ed24d03ad58ee09e93f6902b023c06e817310294de69bc8128ac7323044508416ac6f18ac3ab877cac6b0594b04c31f2c1157a61f795e8ac6724cc46486ea919f1d7c2fa84770b6210ac467880eac3f17d4b0f55d18642574224cc4d9093158c61fb90a8ac5f0fdc8ca51e38b82478ab16c5950ce20e8ab15c09502dd58a63b8822906e5) (q (ReplayFast.packedGroup 6 0x252c480934d16c60a9c99cd5cb07b94a6639287310e661cac38e81a903464a628bbc2e722ee17ec3fa8652a3a317ec8bcc08100fe195a8bbc5fb05ce194c3c586230e6617fc38e91772f26327c99c8c8b16c61d04a53840f0c0623dc4a4911b122e2f6c1dd834aa2ef327c64c82e71a8a17ec329878b0e621c7434b8c8b0a421d0431186890cee17ec20784670c06195c47b824f12925db41534a0999162824bb59178a1ff17ec2fe977c9a8b17ec17386530c463264392867f0d0e1cc438e82db04a64744bef808108c6119c234830b09a21e5c19a8521090b1cc42fd85990ba615ec2428d451a9a33dc87f8d170d2e58ca242c4851aaa33ec3a09728890b1a5435c86eb124624848c78801260a340c4998d2a85cf3264392871d05ce1e54bf142e799321214beb97e70e6217ec38e97ed2be6322cbf58ea71cae3c3cba58e8f0b521484207814d047200dc34a8c93141a2d8c64e86b905ce07dcb10837b08b245daba5cc992fce16a416d85fb19325fb4af98c8b0e621c746498c9d0d725d2caff55f3afda5f5c242923b193219fc34385e30bba175cbf997dd09a65fd4af98cf71e0a3c7c25d8da8afeb19fc34384d30bf65fac7828f1f1b5212ec63357f38bf6539c64597eb1d4e395c7828e8f047a03945058b63138e07dcbb357f18bf6322c3128c92afdf2e6c16f8b62afdb32643fa97e6afbb5f7418157eb8c6a18946a955f38bf657cc6a557e98dce3a42242cc990bfe121410683352fcf5f54bf2c7fb2fc717ec6458c930c4a5b02bebc3352fae5f543fd57e18e4a1ccc2fd85ff045648f2befc0ed06125f763928733059a0b241b7492d81fe4a52242c71d090a19dcbeb97d512595f6639287310bb6178c2ac57118bfe0a54467c24b04111216392871d2e221e541a497d9193217fc2428209066a233a920c67f0d120fdca3f81a705a9233e399871d1916327464f863512a5121601f808700e2090c392873306e6049c1b7867f0bf6490409b83f7026606fc8d984851916324c5cd8c751902319c60c97530d2a097c3d284f1119d5c4639287330bfe5f543fd83350412456c125836f06e60fdc0df97111d1e346c5cd54e79c6a539c71057d58e4a1c74bea57db86ce0b52becc03f2b955f5e392871d0f2a3c94b88d711193924b649687faafab16043cc57d3a2b64e62be8c36f03520dcabe7ce530c023b8abe6c7310e3a5f2e2328524a99338a46b98e0b01ba050ca6457c980164f9aa76c10729d95f1e39285fb0e3a194c124879708d2195a68dcd1b1ce54b0e27b85750e9a4b0a7a7c18503a93d067a0901703023d3a7a0c177031a3d02be2c47308ee311abe1c0f32c255f06bcd8635098b13144a457bfa42246dcb5757bd8ff617b2bddcb8f05be2d5abdcc3e1230d5986b3083b2ab5f19d4ad754439b0637440c28e36a59f11b448a51218fea460a872d3a122411c8e2788722a1c31a8c39d862b28864a9a328c64f0ca202227dfd0ed1f7e12e48724fb99f7212f487050f18e764b3a874d0f121d212e47e044358d8e10d2bdbc47725c10c1e8f98306a6771b64114861f26755ed61e6979aaf67046c00881fcaf631d1ca2057af809e014c2b152b1a5622352bd6c6b324155eae3b6920eaf5311e42cb57a7892a5e9625d93a4aad7014cab541db8d1e19f40ed57a38d621f22987c3c3261d5e6623e84d0af1b0f1412d83e5150b1b24542495d8eba25723e6d7991006167c1e1816708e65e8cb7385930f9a5e32bd1c25b07861e94b7386a70e2219cabd0c59b254d4d2e35283cf0f7148f61b781b506e51f5e23b9727247a130a1d3c5b309e225749a583a712aa19ac3eb560d89e25832494c6990d7e0b7c4948fe8af3f1d7c8c6579d844e379ab54c5f32d5147262f9869d2392245a830d0610749198638887050e161c4c33053078bf61962542ca852f3a1c24983579da33a1c0c542579b8d2e1ecabccc3c50d4a096c447894d0b3e059c3dc97978e120e92bcac69f0e82166c3dc480f8be61e9c12d880e8c3f188430f84092b4d5e4e1278208864b0c9413a83b8a86f1d34a1b56eda21247b427885b32dda49ea8c6c6c323195e4627885b30eba4be2adbc4772b6d5e3e04a8030af1b1c54383866b0cbe41841cf578b8396026c0e757898ea200fc01e834eaf0f1d44b3d867f282944ee13583d122755e1631a862719195e0e0248f1c9df31fc477c57818c4e24ca90bd217122d5b462f996d1123e588abbfc5c72cd9588e35e9622aefb118c220577b8d8a183abb4c5f32ed14cfe356933eada31e9cb6857798c0a09ec3755777878e2b9abbac68f09495dce31a86bf05be4822bb8c4232edf189c405576d8776245ab11c6352c4515862cc8560aed708e4ae7568f8e721c84b4752f5a3da4bd2ae4d5c925c15da63509134970f1b1c3648b86aecf05240ef9203a4060dea9cac7552d964e54a1e57658eba2c4a263c68f098e0b62bb1c25f2ca144de2cf83c7226d5a063f89680aec309ac1e89186ab271ab4ac986fca6931714267488d8f461b1c2378919111a25649a4839eaebf216444048cd824e084446685428fab1aec3ea575d8c4a24ca8e5c5a12395593eb2786e8a62f1b5c11384d3099a033498b575b8daa59eabacc6ad05ee1bf2967c7570d2e18ac96757578d2e590ca2287b0aeab1b1c2da87cea44716cc9118904ae8f11dcba347e587ea) (ReplayFast.packedGroup 6 0x1ccc2ff871d2f120d2c1a6939112593a5e74b8e23030e533c4df8dba80db26fc036957cafaf160494757d1afde3262bbed76b1dd95d9ebb38e2aaeef12c48b7576d84a21a1c39886770e3a12ac29280f122bd3a1e743845d08b63bea743ce871e1d5dae782860d1cd55d9e70f860d1c69568ead18f24ab071a743a0958326095d2e22b845d1dbd5ce676d86011c91568e73a860d1ded533633b8689299a19fc04482ff2b455ca67928ee90c023962b8fcea91c6957ce0b5816d2365573e60c9777193d528e95e949f8b4e528a9d6c1bd076d49c63c682550e4a17ec38e92cb24e24eb2a3fc46924c5221e44392c9830a05cc6d8526384a64c1a916c5ff119d254e6b984951db924de34386770bfa4f44173c4ab08410b1e163942f05cd0b1e39885fb0e3a0b1ca3f8255126e48b432c851f1e06254a916c9370776327c645869d1416283ca3f82c7293e0b9c33f867707120e34328878d17b61bf416d82ff05f62d8c5cd81f7269a096493149379416327c5078c8b28fe0b1c173893729ca0e241c6865117b64b2417f922ca5930b1c49b947f0f1a0b9c33f86770df924de64f8c8b0e821a742fd8c93058e51fc12a83790e621c7464e86590a3e11a49648937100257cc3d8547f993e282cae5947f058e0de4a4f87330bf61c746458c932e3e0e2464e92c9127a24dc48088012b9e245c0f883bb06a15c7e60c949f2e3e0f74765547fa8fe00f4ae5547f858e4874a4f86890e663b2ca3f972929720edc64f971f18315ca6a4f82c71f1e395c76586890cee5ca2a3fd49f1d960b1c3448677068e327c72b947f2e533604156828516c551fe50786890e6626fc1db97771831147e2fd82550a3d51f6a298420a75b19fc33b86fb0f1a1bf296fcd711d62124c75c43739aca38841418e1c86cf08241a182aa858f0b1c505836706e60b9c33f92df2732572ca3f83df0492568a96fca0b24760b1c399871d25be0d3c07f91b315ce044464f8c8b0e821a741b3837307761a2433b91e907be306415480b7014e315c2d087b9129a21140ce816719014ce6124822aa5bf282c163836726720dca932d34d223323dc4a4911a86e71ccc38e834b19165ca464f4367858e45dc1b3871d0e660d2c02c832f17b50d9e8bb8367058e527c173911905360bf41b983d100b249945ed4887910e36ca932cf8728fa2b9c9d687310e3a322c64f869d0e824b7c4a589010c06103c293879d08d24c1a1b9c73305ce446416383732f120f7288cd11907bd490612291cea2331ccc1f097892b9534860a6855686cf0b9c2fd85ff1a4245dc920824504560bdc1b383df033e4df21b3c2e71a4249042fd85ff048a08ac17b917706ce0b1ca4f86890e661c741a59119193e499476586f51d9d490669091770e4a1ccc0d4836e9a430b9c2fd85ff1a4221dc12492410455348639987252fa10df611c823d1c790b1e17382c7246a522c43b42c7807e0b9c39287330bfe0df4125820905ee473c163836e86fb1ccc1be81f12476527c17386890bfe21dcbc9824f1a420edc6458c9f1832573c47b89492eee245a1bec349293e0df24a9c4690a4d21de33f86770df50df6399871d1916254c64f42eb9c4638841be887705d55ca63448677054e2f6c916d22d16c55c3e398871d0a5148ae2ff803f049648ac104454d8bf617f42a68442858f17ec2ff82c722ee48ec39287330e3a48d4b889391069a03fc0df923d25290dce91d87250e660bdc17e829b239e0dcc1b7522d879648b2af9c5990a41527ea4f8c8b0bf6324c3138c9cabcf1cc42fe871d241a34640b081590a4e1494a56c5a70841527e17386230ff219fc33b86f6a2ef1c9439985fb0bfe0dc416393989d53527c70e43738e4a1a24399867705523aa417b82fd06e65f8409981bf25293aa6344867705520bdc17e91ce9d231d7c3084e5d819a134a6a2d70f0c05259e07197668f1f1ae435e8cfa8be33bb476d84931ae91586074808885cf0b9c1bc8c990bf617fcbf8856107120e1432997e5193a0cd41048e57066a2d8c2fd8c930eae322c39e86b90d2a5fc433f86892bce50c410882db05be0a0c5cd8d812a2a0b4a2b0cc9905ce1cc44b38335193e5f942f8878d0f1e249cbf88f0f0bf6324c35c8c8b18ea1d7c6a28ef50c1e447c4838561294d351663a85fb192614cc2158f1f0b8a319a2f8cc992fe23c9464c82e712ce0cd4bf28c8b0d2a17ec965879108c6351419a8c9f17b630641e087a115ce0f7475e8eb50be2250c640859f25bd351650595ca8be3322c3a285fb1926282c39885f1124e572c63a8c190ebe14c4187881092cf2f6c7c797f1191617ec5b181f71cae194c3c68e58890b52b478c42e785ce12144b34a0d9cb23a441418d829413396475483331ba1259e2fd86530e4a520a242c2e723a235142fd86530eea186464c878b22ee1fd42f089671d0a39e47108e83029a039422c857311ae121432b822d049e092471e8e5d006e5ce2242c5d30fea188c33f868708c6133424249678bc257ccb9480e30b32188c2fd8c8b1926327c34a87410d724c144a589011222573c30186e903e208dc2298967141a052450457299c5a388c7178459047a2212af9c6230652522caf956338492473a4b3ce3f1d42388c74f8037029611642b988d7240a012c02489671d36397c1249142abe70ca42cc86890cee322c5058c9f260a))))) (q (q (q (ReplayFast.packedGroup 6 0x4676e82191d32051408880350e6617ec38e804f099225b4440882f292253046cd8045100e21544b58e47069e0ccca8681171c1603dc00881f903fa2adc6b982831cfe2b1c1bf97f92ffd2ade2ff85fd00765e3a4b5cedd292200d426482191d320514a608d9b008a201c921896d105e013c088867f0d1219dc2ff85fd007e0d3473f896b0652045c07b800b01f600c470580951ae602b413c979322b63b9c37d8e6505a61b9c15c8ab692d70864088834d1cfe011474c8145006a17fc8b6948b041a3994773827912d5530676e949112da20bc264804f04323a640a280350bfe530473f94c91c8e00fca768e0b01f6045c194833122da522c1068eb11cca3b9c13c829f300635cc92182f0a99325b441794c11cfe3b74a4884c9009e086474c8145006a0ccca8681171c16001c00894ed100e00ec42a8d73050607e2a60c2191d3204441a68e472a1a06cc705549181b603946cd81a71c5125b676e885912da039c06d94911cfe4fd66cd8e6526eb0914962c2c9239d25b601a8edd0992086474c814512da4812769d5451ae525b60248e65000e086474c8ed322da391c199896c9da70ca49fa44c98892116422697fd1dbd0bc604780df01590bbe426887f05a3051411c833306f5086610c8855022200d439887330bfe17f476e937505de3994024949105a239fc118941d1c52050ca608ed305e20ae46cd804d09924b1401d80932fba00c2962c4c9283a0bbc73282d11cfe08c40249375006a35cc96294c889930b4473f82ef1cca00d4024821910aa5244118941d1c52050c76e937529823b4c17882b90372366a178cedd09924dd417854c78f7e0f7aa60c23100920adc17884c989923ba2059c4950165507608887310e3a14a49d8c5e11dd14b162ff8279050647bc72342d1843221541778e6529224dd49218035258a366c9d88d73011a507471482d1298255c4056895304f23b8c91697c31c8e0ac411781a90bbe5cf46f48edf2b722082a60c1790346382a168d41d1c5203cc9628d9b276235cc0468251043221541778e652922490c33f86890cee0b64be1830904f202b40c98ee30baa178416886f6a83b4b146cd93b11ae6023410c885505de3994a48804926ea490c01a81432fd60614723822f240d4ec69628d9b04a2086442a82ef1cca52440249375006a19fc34485ff0e3a4e440788e47045e4ec414d88fd2e760c0470582b105b20244a0e8e2902861e7c41080c4a83b4dec1f8941d07bd4ec62ff93911c8e4b141778e6504322154415867f0d123ac419b942904f251a404a8e0b01f605ec08b8143027638a46f497c306b20b62962c21910aa0bbc732949110560134a638e47298238a40a192c50076024c8d980f72fde3ac419b8187022d4b161778e6504322154a4894c726ea530471481431056490c6b981852762391c11780ed04a20c0415892c4a98f01341288219248617fc01f8f8f04124e441a1832904f235cc75881912766531c09d8e0b29da37a2a60c2ef29b9524676e85ff01ce036c0708e7f1b3635ccbf793912fe23ac4723827928510bbe9ba8edd048e473c17780e701b639fc1648d9aa6eb11249ba42ef85de0d746f4813b300200d4902883b29c10bbe12391cf056217fcc03883d107621e441182ef1cfe0b246cd973d019235cc25884b927223b6c72390ff04763b9a177c247239e0ac42fd85ff046e08fc7238ee729ca082432982790dc20bba10cc837300e08629bac5fb1dba1164a5f8edf0f2254ba264c5fb0dc21b9c773878d0ca50866732804910c2212c01a87250cfe19dc2ff9805009e0d640a984c90fd20b1c77482d11dce5d2c11a82190c1a3b6c9ba821303ce391ca728f8f049a08241a183350ff653342308edd0df63b7c9c881471ae6038440353759da60afc6cd8edd034e06cc7149491028648d607281d684333b4c2fd8219042e0adc1f281e71cfe30447239235260648b2168cee51da61c9433f8ee91cca1a1c39886890bf61e34a9794d71dba118c2348e7f05a23b6c26685591dbe0adc29984b7174513262648143028e38a42ec8ede89930d647698861006a17fca60980d1dce5d2cc01937503ce391c01f8f8f049a08241a193031d6213246cd80d901aa603a264c04f0bf617f4a768e0b073230443068edb09921554223580db01a0d647698153009e012443098111c8e079c9bad3750382366ac08c2550bfe00fc04484491dba201c07080e7301f35cc9c88e7ea98308c411a8e7f29823b9ac06c153009e17ec040980d045e08c411a8e471cfe3b9c91592cab01b034c04080490bf6201cba58ee72a5e1e4476f980b88b23b72c02c8373009602629685fb0bfa14d429e8edf2e9a3b6ac03c35d300b53846f45803809208d440358018092011c732835d1bd153062fd8ee90f1a535a962c0491c8e53040f392c4afff189c773574b88925d2c22897fd8a9a3b6a1a6c7330e3a5c441a69234aff721ec1bd57f58e621c74bfa8ee8aff31dd42fd94d71dd15fde1ee81ad07715fd62f085e30a415fce14f9514afe3024ca3457ef812602eabf6c2530dea195abf5d711245a3ac413c818b01595f9e046951b1db95f9663b81f716ad5f6e33f86892fb658cabf1c9ed269a2642be3c7250e3a5f1c3ca57e18c4e189464a51a98dd646a4bcd57df807a17fc2fe809b020200c2beec1bf021d533e0c28d66925b) (ReplayFast.packedGroup 6 0x1a1c2fd861b01461a04269916f1d621c947058dc10e6217ec008867f0d0e030c04a84d322de158c6eb80ef017a55fc19a80411dba3b8c5d28ee5058e068c3f44ba58e4a370439885632afe0cd46e68ef3032a3b1cb9d81a31d1a030c33f86890bf63b6416a82bb176a167c5d24ee58eba17ec008916f1bd2057c2b287250e62158c343867f243e16cc6728a310bc616043a092ad19d6501c6744ee39e2e3bc429e8df29dbb19fc34380c309a61c945168cd719c2167c6e58f171dfe37cc48e883b034657cc41187e91dae3074ad983e5058d382e00886870cee17f470597cd05cd382e06180110cfe1a1c2fd84d322de382c758c68d1c533c0425c8ef29c17004428685fb22de1cc43928559033e37a462c4d458e821a746a24de99f0637a429985351bd537a6777853d1be1254e33f86770bf6336466d8ce10d3a1d043dc894b1202180c31186250c4e1bdc9478c948d03028c30d804501860044392867f0d0e1cc42fd8e331b6600d42698e2d22de036c25d8e2b22a2254c2cc850d1c5e15640a3853319b2336c2f68dd71aca064471387bf19c21a743a093051296240430186250c521a026ebc5fd012a128498e955692a717ec8b78e2b1b6638cc7188193032a3594713973b1b82376429e96190bf645bc8a88e2b1b661cc438e85250b02254a6e0c04f020e2ada051c61b01463286398871d0bb2172e2ea85248147186c02280110d0e19dc2fd85fd1b6638b406d85cb08ca14342a381b7084238c48a88e2b1bb2122425580a3032a12e409d80f91c4e02ec7108ca11182139c37094e71c6e366e3c58652994300d42ff882d0f3e046c11682370652082c70e495381f204ec2fe8421091252cc71685fb115e53ec273822d0cb2539a2e5c0c3002219fc34385fb12a613442e5911e92a738b471784590c3636cc0a38ca101b6004439287310bf645bc71584b912a62adc083855f1bb214e466c8cdb1ae638d43148dd69ae71cc42fe871d08ce51f24a9c61b1b6635940c98e310ba638da30dc0c300220104392867f0d0e19dc2fe871d0a2a040428d89530c3606947178e311c5a32848d989bf014635942108197092a119c22f8e271c6a134471595270972388c3cc8779195532867168e2f018619fc343804f00a64cc46ec84d124ce38aa30dc1010a36145402280c30cfe1a1c2fd85fd1e1a3c5c7198f0109a6116406d916f1de612e403684210c36119c6bf8f1f006612540cb84e51d8e2304a9395031d4901b60ab914702021a1c33b84ab014601b40b781a32605254e0088953158f16bc343851b018619fc2fd84d322de1a3428a87310b5e1c942fd916f0ab2040402086770bfa38c47858ef102ae14cc8a38cd919b628b48d980a30842119c78c862719be0e24bea49538b5e0404392867f0d0e1cc44a989bf012a014cbd7816f099a1a348ef8a2d146216cc16349538b5e1a1c2cc80110a2a030c33f86770bf6134c255916f0d1a086639885af0e4a17ec008916f0ab20862346c4bb097a3bb210ccc5b0cee16742cf8ca1195a16cca0982c680231c9433f86870cee00446e082191dc61a345638d9b1bd2382c0808d731dca3ac471485e30aea460c76e84a509a61f8425d861b058e254c90f8ca30b3e2ba276fd3a301593ac66f48e0b04323b8c7588ac71b3635cc77280111b82040434386771dba1294bd392029ae700446e08de91c16040434682191dc61a1c33b85d91c521294758861b1ae537a63468de904323b8cbfa8e2902ee2b1c6cd8ee50b161a1c33f8edd09a612ec57e4edb908605a26b9cd73158e366c34682191dc6151c76e89531db63b4e25c93a4958f1a345638ee51bd3175c7744ac7958e086433b8687094a01340088dc12fbe382c77181811da52b1e10c8ee3009a00446e097df1c16162c33b8687094a55144a98aec92db11842a648818a72491a346d4a704332b1c0088dc10a223b7cc05821889934b2ca414219802237042648e0b0a223b7c72e8d9b02021a3477485d31dca08644408de9009e26fc6b9856b24a25f9a440c0111b823b7c0808219025b15ac4688835025913264b6868d11023b7c9fa85a7009e00446e0803d01fe46cc0458ee51dba086426480e50ad62344927924b109a546c0eb8d9b02e63b4a9facee511023b7c6f4980901fa3b749d8c45913ed1a36008868d1b814cc63928731009e014c2af523b809a4cc2758c0111b82063c0c68eb11ae6549c91d89bea4530aa41f052038c3635ca773d36b24513a6607f91b29cff17eca574e658652016272ec04d2fbd25ae0f89582910300442888dc08d1b052c2888ede84333b940088dc1007a19fc34385fb0bfa14b4c0485331bd23b6c02784471cba46ca008c2191d32051434688811cfe00446b9896b283a38a40718e47a40607724b6c5d31dd10046346896d00212b1e9d88e2892db06140c98e2927623b8a440c219110245dca488edc9103220410c8e9902220d3472383330d1a051401a91772a16132476e4881809201149fa468d84323a64088823d047239fc1a68e4680233b7410c8e99028a00446f480f9110235cc4b581170d1a039c8bb8e7e92d7086474c85ff06520ccc1988e471d620a7c1064881802237a407c8edd04323a640a280e10d1a045c19483332932391a346c0f9008e3b7410c8e99028a00d42fd85fd105220bc41a92050892113476d868d0885)) (q (ReplayFast.packedGroup 6 0x108c33f80c309a20a04273850d0baa1c943988559033e37a457d44e78d0e19dc255891b158e069478b42818d0e108c33f80c309a200444bc80410cee4a5427382810956246a140c01108461a1c33f80c309a225e4020929509ce1c94398828101ee036c022850d12d617542ac8f0d15fa2bec2d982c725321fa24b5c0110a1a17545558aff08461c9439885ff0ab22bec2998dcd2a3a08b40f982091ca9139e21187250e62145407f855f15f6146c78585391be50a06343867f09a22bfc19a8b070e821a742fd8b010cfe19dc14083bb0f72252c48086030c46186a140c335160e2bfc344867712d60ab2051c423089a003400880a30502139a48dc7310bfa1c74be584208503166434384230cfe030c26880110cee17ec2fe8aff16020a04255842115d2119c24a8d810c3718943138b03160a1fe437b42818022166434384230cfe030c268844d01b60114077861b15fa18a43408979083e544c116848912ee17ec5808aff0e621c7427288c10f3e0a046d88525028a16047028b050a3e189c70c42818a2a0a04708462995d203042cd8335160d0a0607780410912107c2729513118208b442b879f2b7205346ea8e0500b251c448d914906520d146ff8e031c02382414093928c3703bc34384230cfe030c26889790b321cc438e957f1b8226fc9d38335160e149457f87410022166434089790bf62c04392867f0d0e1cc42b28ca10ac62bec3af85e30b024ab458294071605139e343867f0186134406d80450bf617f46fe861b1b82376457f8b0112f226fc55b8db301ee04ec5d28465084212249dd94d3105e08b431488af1c6a139c3708656974b16646d6461b81b635940468495248a02ba063c24905a5028e3438091084619fc06184d1089a036c2fd85fd1cde122424a84210102119ca8f8827118e13ac57e859b15fe2c045838625066a03046c0400d8022028c0068dfd018e38b406d861b1c6205f46d985151c5e11645d2848919da38ac25c8e0a99db036c2fd916f0962254a5d2ce2d018619fc34385fd0842020422f80c109a238ac19a8ba48c3738b406d85fd0a1a146c2508e2f1ae636cc21081471c6a00d40bd808108be389c0608e2b053e0a6c25c914b29ce41ca063cdfd1aca221c0c0851b1c6100360518011001a031c28d861a976b3c94bf48f068c37004406180c7176a186c76c86870cfe134467685d50022143477281791af235dc76e8d7e9dcb00442868dc71b9a372476ec4b905cd3b665da850d0e4a1cc42ea855899db35d40bc8dc2976b010433f86870e621ccc2fd805322de447c94a84d30a361554087461b8022031c70780c31c1a12e47068687002219fc268850d1c221c9439885d50ab23854173c53318b1031e06180410bf6186c8b782e700e6112423297cd252a03dc07f8bb50bb637a46768e0d1c1e385425c80c699db33b40c08f0b13ee37ca676cd6113ee35e25dac6770d0e12ac38e87c1176a3c6c0c08d611aea35e4672c53913ed2ed67068e0f1c262e9625c810a85cf1a1c33b85fd05cd1a0602087310bfa0214041806f00fa057c34084208c371a1c33f80c309a21a1c33b85fd08be0b9a006c0c3002219fc34385fb001a08668b7911f0b7a134a006c01101462e9400682191dda383430d80db09121284778817d1b861454777845912a713949e688bc8433028c00680110baa1764343867f018613445d2821909122ed406d844d0356139446088bd1072492ca91951f1c22375400593c28d035bd4398871d083e14940ab953b024914ae2ed8f1a84331cc407785fd0e3a108406080bd0a4a02142338335004a0494b07810b1c261c9439882190356157a085c10b195a167c65142199e1608640b38c1d0a7206ac6f942199e3217ec6728ce70c4e1d2c675410b8b3a1684676400d8d0e004433f80c309a22e9439287310d02003428a851b0ab2031c295848912a6042c00885fd0842119ca918821104e493c44c8ed904323c2a76cc5fb0a6616e466c8cdb0ad2189c78c495384323bc2295c7310e4a1564343867f018613442958eed1dde3b6488695628a573b94085cefb1dfe14cc2c58cd6818f1cc439285590d0e19fc06184d11c2238347078e130a66036c66b859d0216558c00780c71179003600886810d0e19fc06184d1174a03bc02285fd12a636b4232842109123b747068e0f1b62384c06d844d032a139470488c1117a231c42b924b2a3e00d4045800d227202ec13c829f1c0637fc11b852b022a01a276ecedd1de23bfc772c0db2a46209c46395369dbb05f46e38dc31cdf036c2268e0bab3a548a4a9c7250e62004407785990a1a12842ac80c1066a178477b8f131c363744299817b12a51a060778e151de63c047058ec70d02373401a817d1e2e14342508d731e1a030478f8147053e0a6c72a8e8d046e1b9c73746819c2a382c7638ef31e02113406d8ba50bfa145476c8827118e1394244842108ce1a0276cc0db1df91a0678f8f011e1a03bc392867f0cee1c7406080bd0536009474686fb2a561b9c3cc86811d49382e0bd81831b9a146c78b4ba58bf612c48b78eb1174a2ed62ed8f06974b17ec258916f0972176c77b461b81de1c9433f86770bfa1c7421080c1017a119c23280251dea3bbc30d851b1de2060c75a829b2a563a0437d87991d361b9c340c7791929186e398871d0b95028e06180110cfe) (q (ReplayFast.packedGroup 6 0x376407f91b301260dcc1ae8e1f1cca4e4a123c0e71182146c71884ed09121254aa28d64842b04d4716804d008217fc2fe821501c23594049803101fe45dc09a804d0bfa17fc0208e2d042a03846b28093006203fc6ec85151c5e4dd407687250e6217ec128915f08be38acbb3855f0a7231b210ac5871c3a4dd470f80ed026a14547178e5d1c6a38b422d823b006e013402085ff0bfa08546b28093006203dc07f8dd902824fe210ace1f009214547178e351c5a116c70e823b006e085490288d7048e559c71142479c6a387470f8037042a079c128915f08be541c71542158a2a38bc0a68e2304a2457c22f9767083e37f42fd851b1c6212540c08af0826b38d4716845b1b6604d46b280e1042a091c0a281471c464e1c71742478b0e38749ba8e1f009238d411d80370082201c4158247275637f2123d3751c3e01342ff85fd013653b40188dd901ee4fe210ace2d026a35940708db31c6a116c2c38e1d047600dc02680410e4a19fc34486770bf617fc38e8e2129ce1bec1b982a916ee26745bc97e1042a53b46ec813b05da0ac42738193032238c4713850d0f7e1e641f08329071e3c741158e1e842b35944438aac826b36cc02680410cfe19dc2ff85fd01d2024c01880f7026a051409d81471c46376471794ed08ca4e1c6fe84211c42539c37d8937048d04d602685fd0bfe0104049803101ee03a46d98e2d1c6a161c70e823b0e621ccc38e864101ce38849ba8e1f03ce04d415882cd0d1a53b46fe82c5126e0f6c08b8829105e217c42c821503f238ac13c845f0a9a514c9b943db9b66387419483371f0e389c12888fd02a60a6c1c987f307b524de0be95571c611a369ba87250e660dda09ad375009a17f42ff8041012600c439287310e66455409a810f03720dda09ac67f0d0e17ec0e081352c8d1906aa28e350b0e387411d80371c5a116c320879f1182201c415804d0bfa17fc0208093006203dc6d98489094236b408d8f87270e539c27646418e6217f438e804b008e38ac6ec845f0a9a51f22c3ce35009a010433f86870cee17ec2ff85fd1c5a116c3468e23048225dc7188aab1b660d3448d8035028a3884a7386fb0956039c0748093006203dc55a8e2f0b0e1dd432094d315125f8453b4641832a545414f8e268b0f11947168e2101ce539c71a845b008217ec49b85770b0e447c0448e2b0486012cbb38640956b388c71a87250e3a15943bc8799126d2aae4bb8e310d1a388c71a8e2d0e4a1a1c33b85ff0e3a145471787990ef224dc9c897111aca12ac7138197092a2bd24bbce350d1a388c392871d0a1a38bc3cc8779126e25ae28d834c926f19fc33b94e70df63252346ce351c5a17fc1268f8f28e2082419483431b66158471781471b5a1a34412c4a12a891a3601a8e2704f2116c34486771aca0aac07081912766600c9628e1e8ac3013402086870cee17f4232850d02c210842b084aa85cf00341738e368b970d24a4545558bfe09e4bc98372848f12247168e3508b617ec07384ed118220b408c93bb027205146ec80891c461534123976716590b9e00885cb0aaa19fc00887250baa1a1c39885fd0b4e108422f8559099a3bdc7838f131e4212dc173461b8bfa119ca5645cb8aaa17940d78daa8aab143428a891b00821a1c33b85ff0bfa12ac6d5804d012600c43988733034e068408744c98bf62fec5fb421988be52b2051c67f0cee17ec32992630df90036008800d0146132410c452b8d2a5882264c0110b96155428d81570bf612c48b7868d1c52176c30d852b0e4a17ec26497d68c37176c33b86870bfa108425580ef0e4a19fc39992ad009e01440d883768b9717ec258916f0d1a38a433f867708ce0b4c2e594b50bb61bda2e5c7250bb647da2aac5fb096245bc3468e290e621c742e585fb096245bc34685d91c5114ae32994b505a73c1425c8ef4843317ec258916f1c5612e471640a3801a004405182191c5617f422f8421091217ec88f916f00a6030c33f86870e621c7471684d30a8e15547178dd908b20b4ca2989bf19da37f2169c4890d0e19dc6b284ab2ae2146c40b970b1b65086606180110cfe1a1c2fd8219018619fc34384d115fe1a1c33f80c309a217f4008852b08ce1084169861b0b4e1a0230dc01108ce17ec32b89790bfa108431186871bb6544ca2e89370b3225aa169c0c30cfe1a2412982491d02399c16982b9156914ae061867f0d0e031c2688ef50cfe19dc2fd852a818f19fc34385fb0431028e00680c3002219fc34386770bf6108c0518e2d018e1344782852b9602186c57f44e782765c8a140c8671049031e2fe84670842122421180c30cfe1a1c9d284d11aee128434089792a26094c12480c71d060ae473540c78bfa119c210867f0d0e1a242688d77094225e43408ab5018e544a051c423001a030c33f868709a2028c14080111c62143421185fd15fe14ac273862308ce4f444b5cd45160d14ae71784230e4a1cc46ec855f0a722bea273c5fb16022bfc392871d1c6a5d9c3138b0506ba1e62140c0a30d0e108c33f80c309a20034008828109ce14ac211896b12ee15d457d497795fa3c5c392867f1dc616cc16381a90fd125ae78b84230e4a1cc478585590a662bea273c0ef0e4a19fc398850d0a3612846b980c1066a2c1c2ea85e10ab21f849478afd15f60b1c3918b048503004400680a30d0e) (ReplayFast.packedGroup 6 0x3c2a058c8c5001a190405a8e8705d605dc0ba8eff1e323a8c76180b104820d2405d829b1ca6024c18180371b4a0ac4022931f29e50bae462800d0c821c9405a871d0f323a1c70c8e111c1e384c70282eb031e090464a8e090dce0d247018dff017600dc04994cb1b15231600686410e4a02d438e879900de004474385ff00b2049455b8ac7118a2bfc106829f165b384c0c78e08958f2b1ca4e4ab7804a010433f86890cee17fc37d8ab701764e44a34841f29e12bfe0068641016a3a1c2ff88c502ee05d4106829f1d852b1ea5a8108956f0094010867f0cee1beca3480f105fa0222084c00d002217ec6fb8109248e14b488f406f802202d474380410e6217fc2fe871d010a020c037807d02721084b7a8525023e122402c92bd2972082c0188093118a2aac70c8ab58aaa36a2555c7250e3a1e64743800d296a1b8453b85551b42368c6ca8779127129de7088e0f05d624e2462c00d03a60044020946f0e5e21e40bb8e111bfe3b9c6ea48799e16394c7738df28e5f0bac0bb94aa816b004439284671ae602d404181590c324c1c3fc9226816b004400681d30bf621e405a42f388b21394917856a816b0034179814b0bfa00442338421091235cc05a8eed1de211643978071045a092412789bf1cce39247068049006e05dc90340b585e600442338d73001a074c2fd80b5118a4c1c5448656918b113c025814b00e208b41278253137e380c6ff803728f102d6179844f009600340a585fd0022119c21084891ae602d40bb81751dfe3b0c2e58e53006e1cbc1168fbc8e5f17ec98386570eea1b8449c40b582ca113c025800d029617f400884670842122402085fb0bfe1cbc46293070cae1dd43708a77009e03fc05a8dda918b08b41278ab51c991cbe227800d029617f400884670842122446286e10e5e13b2462c44f029617ec32987750ae6493c9f742f38022119c6b9800d03a617ec77d8f0b155626fc7088177118a3bbc025844d05e6195c965822d049e19047278ab5806e481a462c00d03a600442fd8879a2de5c4c88f42f38dc200446b9800d03a6119c2fe8421155626fc7088efb09121a1c22684ed117a231492588792a46368c07495151bb655ec13c822d05e63a12555c07128e64c1c544c7f90bdd29de49c8e0f1dda22064408dec933b157c6c08d791ace052c11d855692ef052c09e8df0926f1b9c6c984b91d01221e02580491ccd21de78284951b01215e39e92f28d031254ab846418296161e0a48ea08abf00dc0198d668aab011400680110bf60e640eb82b11092213c9258efd096245bc2649205006e3934a918e48899308b48e78f30873358f4a7942ed81ca53a2173cd871b86371c123c4b927ed060e01a80371b6904d633f86871c2e4552084ce191e0a37dcb1280c79e1e53bc77a40b18e4a1c743cc94ab090a3252009c5fb1996333431a8cc2801b004417380b1026a003406385e3048e1c9433f86870e621a2439985fb035a069c0d081af0762157488f8de91d0e133400981091dfe3bc476b8f171d8612dc1cc8c1c8213004c6f487250e6215740848ebd1e1a060caba4109858a37d46f640139bd238447068dd51c2a383c0a089f700260422175ce1105da3862123c7250e6217ec0d381a1035e178c2ae911f1bd20bac123887707b74dd4a6e42ed8ef23812175c6890e6603ac34081ad03420ee42f1804d00821c9438e87990fea0f741c783452f9a0222123ce87048e344c687862b0c4e3442123cf0f1c320b146fb40c781621784173406d8bf62fdc26497e10c6a2fe2006c011001a0b9c05881350bc201b4398871d0bc61492036c5fb0a2a368c063911f1b3a01b429985db1b4d031e06397d880db36a433f86870bf6447c6ce806d0bb61fd4a178da109a2369c6898d0f096e189c66c406d8bf6447c6ce8da90a2a368c22e851b1b4a19fc2fe82eb084201b46c59799048e3682175c5fb223e367428a8da30cfe1a1c039841f1b4213441238d8b137e357424a8aeb1972167c6574247858a36240d58da70b1612dc66b413581620b9c0068011026a178c1238da30bb606a40d18da1018e36246c584591bd20b1607e89f6848f119c10a82470e4a19fc344873305aa58cc1b7413585ce02c42f1801105ce02c409a87310e3a1784292413581d6013423382150bfa108402086870d121ccc33b85ff02ae397428d8ddb095654541278093066a0a9c01881212fed02c6173800d0022363409a8467042a02c4123c78d0a3d08562fd97ec81630044173800d1b1a08546d98e23028a38b401a85fd026a119c21084890c461cc42fd871d1c42039c11e8247260e195c3ba878b0fe61b847178d730a4a11646b285550b320b1470e948b06520bac70f8049100e490c41580b10016046a175ce231c4208f4b1982b105d50b1634487330cee1c740f88333069e0aa45a48d45168d091e7118e2d1b6605142fe84670842013402086870cee17fc124824f1c3e38747c382471c5e14342558093006203dc08d95091061091e0248e2101ce36cc01a856508b235cc2aa8f1c842b17f409a84670842013402086870cee17fc28a851b1c5e38b4255845901d2024c01880f701fe047c0908dd91bb6522c0a0822d0492094c70e8e1f1c4200dc07393f8826b38d42c38e1d047600dc02680411c5a116c09a85151c5e085471094e7156a039c12388572b72)))) (q (q (ReplayFast.packedGroup 6 0xd36008863300dd0866006814b002217ec2fe8f0501ca08648b7845f223e12c4210852d09120bca10cc00d029601bc1a68d8104323c140728e871dea012c0199206869b3bd4025800d002201bc78280e502963a1c28d8dcf006a1122056c01100de3a1c00685fd0c821cbc056834d1e1e3c146c080e50a3612846e78421006a117c77a804b0893155c40380c7105637049f18e18869b0044037872f015a00343208e870bfa146c1a68ea11d3e35b46dd80e5094200d4210845f1d36012c2ab88070a7220ac6f093e31b8238121a6c01100de146c1a6872f015a00343208e87104a112243bc0fb29a5112603780110a36003443b80e505da169caa28d76869b1c9438e87990cfe19dc2fd8035030637241a687790df61122412c01100de1cbc05687250e3a1e6402288250ef227fa412cd79104a368a43bc06f001a004440380691056236cab38dc91af24f8c6eb8e108e5f1cbc11f8241047639e44b58e3e8e5f3a9c11e82391d1e25ac72b40ad801a0374008806f1d0e02b410c851b2a4a373a10cc00d0022061428d8dce815b01bc0068011015a08640c2851b1b750866008806f015a3a8400680dd00661c9438e87990c823a1c3198e9b00961cbc2ab94930a66174c75240ad801a1904008806f1d0e02b410c851b1b91086600680dd006600442fe87790432146c406804b1b8502b600680dd00661c9438e87990c8200440378e87030a18cc05687790e5f261c40640ad815a3bba319c5fd043102b6120800d030a037401985ff00964f2c403881710564f9c08e956900160ca47279577015918a6008851b00dd157e3bc82411019112654697e114f5047e11f8237047a395ca388ea6821306fc1b7406f80de00340e980110d0e19dc2fd85fd095610842338109023e3c3c7858d79092a06345788aef1cfe17bc3128af50ff22bca08fc00d0212039400885fd0cee01bc34384ab0842117c2338449010a246c0a5811f0ad6235c927884d0abe48d4314818d02ee063c6ba8d631ae2012c8a38349133918a66be8ef1006605cc0c5804b1c263b0c902952704823a8a2afc00d01ca00442fe86770d0e12ac210846700e601044e381de823f00340a58109002217f433b806f0d0e12ac210845f08ce11240438073123601042fd811f138e3c6477a887715e210ac9fb411f8cee1a1c25587250e3a047c120823b0aaa157c3cc8ea3031a125473f8af48abf51c47988e490a720d746ee45559ace51c46b6411f8cee1a1c25585550bfe047c019855f28e2082c6b683290ef222122aac04b292a3bc46ba855500b206343a58986823f052c0729205100e213c46b92430ae61dd408f923529a23c0c39745559de235d40c684951cfd047e72e85551de235d408f8d9c8aab074c29c85e7036e35846f98d89023f06343404109802217f433b806f0d0e12ac210845f08ce1124039891b001a010477f8efb1aee3c14776814b0066063406e804b02120abc2ab85390a66047c6f68f01036e4a52157c24104763a7ca388e4c823f14e42998ded03823c02084c10101fe2204707406f801a004402087310e3a01bc06980e501c60bb477f8e83009a024c8d980bb1d72063c08485251e0a0134020809323665514392871d023e107c55b976d0f3252d2084cd7304a6047c6ed406f8e621c740378524816b02d470981711b9502d60bb81891b6102c677f81891b8d01be05a800d0cfe1a1c0378e5d1b8226fc0299331294a134424480b1021236a406382d3145904260298dc112ee3a1c08482af0086231c46d84ed1df63bb46f685390ad5010e02185550c4e18cc4b080688aab010c2fd8a7312c618e403442af8bf618d43158a728213014c6e089771d0e042446388db0ae63bec6d18eef09721392084c6870cfe014c2688051008637044bb8e870cee17ec08486fb189a01a44af896512c624dcbbe41099b8225dc2ff93912e763cc443c8069031e00dc72140b1a662014c02885fb130626044bd8def2efa031c3138625127101be0378011016a3a1c00680b128e215549378059024a03dc55b82af158e1dd408486291c310426743800d0212496c92785731be2393c023803704761e7a157c00d24de3a1c0e98011008251bc31481771e16394c6f9936b055d18a62fd8e111bfe375401b823b008e155c2968539223e38322aac0b1001a0d142aa8b2d02ee05d476145558cee02c4a3887310d0e004405a8e87001a010433f88c50df609440788aab0aaa052c4bb8efb1e16013c175915f2dea024c22f8da309a23bbc25c862915f9155633f867700221bec078825128e200342aa8ab51e6229dc0269545083e457a53bcd8f14ee364255ad37506ba25446c44aab9c3238446ff814b006e08ec53b8e0126ea362c022920694ef00dc55548c5816a29dc4628e18955701249034a77816251c405a8109118b1d2ca5a42eb809e3a62084c0111d0e003402085ff0bfa3c3c084814b009e03fc2aa8031012636a2058c011016a3a1c00680410e4a17ec2ff85fd0e3a1e6432088c501620bac56394b5009e03fc70c8031012636a41cc855505624e44747968d1a350bae00686411d0e19fc39986770bfe1c7437086fb27220d2c05d829b012657dc2448a7715562ad2058c8c5016a004400680410cfe1ccc33b85ff0e3a02c437086fb27220d2c05d829b003e57dc4e384890e5e29dc0bb8eff1272) (q (ReplayFast.packedGroup 6 0x246c34384ab001a060c0a18465008219fc2fd911f0a8e153429684d3012646cc07b8119290200340c181432779060e00880030bf6060c2ba911e8307003400880030a2a19dc286891b0d0e370c255821900de37046d7813d091202b46dc80e31b8e11340c184ed118e21440ee42198022000c28685151236122400680ad1b72038c6e18dc7089a060c27688c710a207620c1c0ad0022000c28a8db90bf61b843738dd11b36373a056c0110006143428a891b0d0e19dc05684aa816b55246fb40ad816a5cec07885ff27220044001851508ca003402087310e6602b407282ed1b8e3934707804d01264dd49c393e3236639ac74f8831021e0ccc0aa808904a64f0478240ad816a5cec00880ad0006143428a891b0912003410c8dc71b62060c6c38247104e492c463884903ae01942728ced0972370a123c011000614542fd95231dfa5ddc6e141838bfe4e4400880030a2a08646da8dc7016a5cec0c180ad08ca003402087310e6601340499375270e46cc6db8dbb021e012411781490a9a442c6e14219802202b400680410432013404991b301ee53da10cc0b52e7603c42ff9391002202b40018465001a010410c856d06ce091c1738dd50bfe4e4400880030a2a03c402084650ada02d4b9d94a11c1e1ccc38e834f0cfe1a1c2fd81550a9a02242688253048a38047068e1909722f82173c0fb29ed091e00681430022000c2328d951b1636846c78d89047215346ce804b089a190210cc00d0286013c02982e7069a0044001850d0a2a246c244800d1bd636242268246816b03c42ff9391002202b400184650a2a0034020867f0d0e1ccc38e8351016a08649c3856d05da013c02984d105ce0d9c6f58d891bba379425c833713710d9e006834d82860cbe8b493ba85cf003417680110006143477f95491bd908660088003016a02b400681430bfe4e4428a832f023a20c4441821900be03941bd8e9e8433004400180b5015a00340a185ff272214541978209a2d2047205ac011000614542ff9391030603c40568465001a01046e380e5016a013c0aa854d0ada02246e18dbb045a012c2268149240d02d600880030a2a36bc8bb800d027a004400185151b8e143407880ad123612242328041270e15b40298dc3089a0b9a056c0110006143428a800d28da01bcb9d80ad1b96063c6df40ad8022000c286800d0312061c761406f8022000c2868515016a0032001c01100de186c00685fb0bfe02b4001822d0c5208247878013047e08ec11a8e851cda4e4429b8433045508263148003045a02b4008806f1d0e19fc34486770bf617fc2fe821904760d34250842108be0d9c1ab822b06ba11247c7820927220d0caf844499b6a377472480f919c90d9e2ff8c4d27223cc21a6c003043208d431480ad001a0d3400686290006086411d80ad045a08fc1b3853700be0d74224453799f25c44a678db486cf1a2433b85ff1c7a0d9c7c744498bf617fc11582b126ea10cc6da8d671bba363cb9e912329c110ce2ff82092e22539499f94b4869b018c02f822d0bfe36dc6b48f311f1e08241948279030a10ca10cc6290006018c02f822d015a01bc00685ff1b9e08647c7820906520d0c13c8ecb030e0d346c08433a766552a1a6c6291b9e003403780ad0006004410c8f8f06863b2c0c385ff0bfa12849c88421189a117c924835d018d086602f800d00223cc42648e57056208dc1ae8e8f1bee4dd4a708da9107649344118e192e7a375c6c040139e1e08ec7274003802201bc28d80031b920034a6a80ad069a010c008806f1df6039474386411c22004c6eb8d788027000c00694d51b923bec072834d006a3c3c77793cb109a3d3a001c0ad002201bc743834d00860864006814b06f2000c244851b00261124219879f0aae213429b8dc31abe4e5c2998dcd036e4b240eb45378086052c1bc8433101a201c41585570c82052c2aa8537030a35d429c85331ac206dc6bf45378eea19fc33b85368aab1dd433f86771ac64b2429bd4b5023a1bec19495e6889301bc0088e87015a0d342fe80030912146c0098449084202040218219001a052c1bc867f0d0e375caa280bd09a2022c29b80350c821e7c7068d8b1042547a29bc14b1b8636c46c384b92a462084413924f0f3e231c2b58573006e28cc27585370eee502a224c043001a052c3978dc7006a155a009c00d05da5514a5d4003802201bc006844900de004474380ad04320d340018043001a052c1bc80130c6610cc41288072486155443b851b1b8521de28d8dc71b6212e425b8d8703763732412c043001a052c1bc843300d2231c41246338022146c2508dc71b8612e4aa28d86802701bc0088e87015a08641a68043001a052c01a880700d2490c41588c70c6620942508557101a1cbc3ba84ed0dc218ac00948259aee35d4a9b8d7f0ba6360a319c00d030a5f24057455582e65542219c035006e00cc2aa8d5e8087221c1ae9494800700340a58011008210cc319872f09ca2304463882d249e15cc02180030a36370c01a93e300d23834022949529da3672001c89b2796000c21786270b4e2862397c00d02960044776804b0a6614e47808ded036e383c320851b1b8d19060b888768c670044006844981a60bb4a5d80932aad10ce0a5856b11a222a422480e501c60bb47768e8308664dd4bb544498ad6235c17994fb1dd9) (ReplayFast.packedGroup 6 0x18d454145618b4e23722aac5f324a5153634b87b68a6f17442ee87e0894312841fc85d31249128625083f88a3f00f402087512f12138e39a8528894300f402085230bae2492242c03d0082114638c87270a511126067959b2b8110ce18b978887b711b4b6b42ed811a035476f973c8433086404482ed282e16bc00e80cf07b6110c26743db8dbe0fdc2a48229098e47ca1bdca490b66298a1b3ca150b66285a177c5f3239a21ac94642ed8432022401e85af05da04dc3b742ed86ce086404485af07f20bb41774367843202242d783f9282e0bb4536434d8fe65cda1a5c773026e1574b4287352c610bbe52285b7145d0bb617685b30b6228fa176ca5d0b6a28aa166c03d008215d4291423f8ea20c5cb4e42198b5e0fe4026805304320b34521913307ee08fa166c0530b5e0fe410c805107ee464453085b114dd091e028804f0e6a1c9c1bb423f80a20134347868305b1086610c823f048e28b42d98a30848f16dc2da8a46847f014c028804f0b5e1dcc2b1873507ee0dda10cc05300a201342d786df2b360fdc16c41e78492118c30b8656813f117cb86409d81a200a4013809d013e4574b25844083bf05ac1939364838b00cc02294b68307036cab640ad8a0a145c39b4061847a259a006c061001a010c6ec8003081e1a1c33b8ded01b63624aa284a50bc237e2030c061015a04d60c18002815b01840568003081e1cc438e85df0a4d0186056800d00c219dc3438003081e034c09a802525b202f209ac1570006103c34387330cee17fc38e8135024a079c9c8834b05364b64afb4061815a0034344873300c2068c04a81012a4e0ec40b74061815a055c00680d30006103c392867f0d0e1cc42fd85fd0e3a071409a81df03ce094411f85210baa134c2ae84471bd2018410c80db1df508fe001840f0d0e19dc288857f094a54e405e42199b46178c6d541e7a98a364c06d8e8280c3018416241df9b16036c70741c581a6003401280bd021f19dc3438003081e4b62056c00d0086034c00187250e621ccc2ff80ad0086043c7164183881e5c3a087c04301b6039c6c68e2103721a32056ce2d01b6039c6c68e2101264dd409a93911c3e043c70e93f1015a38d209ac03b0bfe17f491d400d801a037c06a80e1008638b46d083db1d0502c6001840f294d00366bb80db1aba00346ba80b10086359403081350bc6360a09ac003081e35fc6b087310e3a35e405a8d631cba149a05ac535058902c60218d650006103c398871d0a8e1754290400d801a010c6b28003081e1cc438e806f0bbe14a2037d4e3000500366b080431aca003429e853900de35fa006c003080235846bb80db1aba39746b180fd016235fc25b800c8163010c6b2805d000617546be947500df17646bc4043a9760d3407285ff00764e4417697ef1c9a013404993751d7239ac03780b11c1e010c1758dc7066e24ea058c5ff272239344df8dc7285209e4ad0404381ca0d3400185ff2722393402186011e0a0bb49ba804d0076024c8d980d30e4a1cc4399810f015b0ddc129803b0e4a1cc42fd85fd059a04d40e295592286056c2ae406f81ca17fc1a693911c9a0bb4026803b012646cc07b97ef00ba214c42c882f00de4fb46f6406f9d7200ec056404381ca17fc1a693911c9a0bb49ba8e6b009a00ec04991b301ee5fbc75c805d0086214c42c882f00de37b4056cdc105d652f46e38337022d01be02e93ec8087079c02f81fb04f251a2008c1e700be5412006c05d00c204ac41d88ad0859000e05680110006143428a891b0d0e19dc255836703be010c0068f051d1e02d411e8ea6801b010c056806f001a090411f8e7880df00442fd845b08a20dec776884d00a608648b7400d80de0d9c0c19525001901be0ef83670cee0044001850d0a2a246c34384ab001a060c0a18035015a122403780b10312370422d8e89090a37cc11f84ed008e1992021c677015a077c1b380110006143428a891b0d0e12ac0068183028600d424485fb05de112405a845b048e15d40c4911f090a010c91940b583060044001850d001a3c6405a8189009611342194449815a000c008867f0d1217ec2ff822d189a1584b13822a886700340c181430c82139c70c8dc11bed091e123867f0cee02b40ef86fb296902d60c1801100061434232800d1e323bd42a680b485df091c001867f0cee02b40ef86fb0022143428a800d016252d478242478b02000a0efc0030022077c3c8851e83bf0d9c33b80110006143428a891b0d0e12ac0068183028600d423285fb048e194c8e886570f1615dcbe3822d049e447c44382ef03be01bc0c4957d1d46394c7388ef104f20ccc2268f1c83bf00340c1814303be5494425844d10561122177c1831d3e3934177837a848f0d9c0068183028600d405680110006143423285150cfe19dc2fd86e10dfa1e2cae1865900e208b4124824722de221c219882d0f3e112422680b11d3e55a4726444983060044001850d001a3bc47248e9b031255a2219c367001a060c0a180110006143428a891b09122134460837b09da1134778818903bd0dee1b3800d0306050c00880030a1a145405881de86cf02b4006834d81ca038c7414247801a060c0a180ad0022000c2868515123612242588247109a230427180b11d06038c0ef424780061a1c33f82190bae133210cc82d0cee0044001850d0a2a))) (q (ReplayFast.packedGroup 6 0xfc79983371ea5005e26c86990d9611bc03a8585059a005c10c80d1136a006c03c894b128622ec48886ed0dd2188c15a84c11b3e108cb5b9673056608ac7c842b589b21a6401e803f05760ad415c96b71cd23b546e28e4b06ae0ccc74e42cd83b6007454b8585147e26d43978949128623fc8f6830503b62a943a182cd0b3229b4b93941714b90b360ed803d008224241668523154229742b285630eb21dea397c1db003a2a5c1828aa5136a1d0cbda898a8b0b076c2c28a0a8de700744fa4585803a27d42e68585136a08644d1869707c656641f789ca8d9f0ccc81346738ec247ea32cc3dd2c3500764da81db003a282a03bc4f10b29007603c80770ce60e4c2e689ed003a188c03c807b0cb21b3c4e593550dea1bcc397899122325f8a397c03b007e21ba367c7690d9d007600e872f1395007639c801d13e11ce610c801b00f2182c115861c8e5f1db44f686cf8d3a08644d195990d430f8c77c461d8eda0fbc6c245cd860a280a00ec7690d9e007403d861d0b9a4f7c21f46738ce61fb4b41467383b6282a32ec7c10d620f6232bc6952da1143e18f8376860b1cbca178304890b1d44a0a43058cae25fc10c89af03b601e403b807500f62a0c287803b14ea197450d91830b521214358920f060a266451a82df015613647ac465d8a1e51aa32bc50f043201dc03a807900f6195c4d98969285e1974339946b134d19ce10c942f136218d44d6803b0b3a460c2d486b11eee02ac4c64657a85e195c2f98c950d2a1afc53487a5130a143ca3591832a32289435883bb08e657ac4cf46578a1e25c4a35807900f650bc32e850f043201d44f289cf13ea0c242ce8635230616a484c86b105be26422a0c7a50ce5143e0ed87eb14150bbe35082ee83b7076c397854083b727f43aa865712b2244410c807500f2076c18485410efe1b2401f89f513da1a5431a86eb05be2644287961b237626d44e583bb0ac1195e3bf86c9282e277493d89e48c83125484346338ea244920edc1db285e280a2b0c30f270915060ed8a028a1f086403a807907ae0c24b0d437b843201d401d803f00f21acc135830905510d9e1f2878a83b700ec020837b094e00f4020837b0a4615942a081db0c660d9c4848561144a4e5450d437b8a82169c4e741db8a821d240ed85a70a1e28943208a1a83b71d243a887390a82158401e803b007e010429182cd0aca0decbcd83bb06ce195c51289c503b6446ca30899e8caf4e5432b436780760104253836686f715844a4894311fe44243e68755287a0decb6547cd8ac21aec52a927b14d11e463a086648ac315842a0c21913461b24a0b89dd0a8227923c5c25f15091dfe10c89a28ac327d42b089ce8eef0f949a3476facce2752314c6bb0dd50d36354834c8a3f09c41f590b089431d0495a42198ede280c4f687770a3e010401e94ff0d3a18a403c807700ea01ec10c84a11296250c488910924221dfc3c586bb2e821f544cb83e304ce48523c5c51f091a27d23bfc4a1133629349359741150d1dde28f8041007a53fc91c807900ee01d403d8219094200ec3bf878b242229344e0875d235e5d043a187cf146e2a1cb338a1f25261dda3c5c51f24722554400911b13691dfe352851f247201e403b807500f60864250848d278e188c3bf895912aa200488d89c3137a1aec3a095d9122d1dfe3bf926513865d044dd477f94ea5d0452447778a3e128435d86c114ce1234532476f8a3e1cbe2d4890889cf011c273468d8ec619143c946298a3e128401e804129fe24243ce85990b4e16a4393930514d62964514847325c21aec3608a93152219142dec7490b021fe43c9456d8d761a5c380451f8ada16f439786290d1a2a040fb875104f2147c01d803f13120f847a8472f8e5e147c2b689e5094225c43e689ca8e5f16f43a887210ada09e434683e107e24aea2dec4a10b7a147c319872f13ca166c39189dc8e5f1a345014633807a010427b85750a4d15b603c807b094216f4346851f13ca2644935865d0f961fec50184a1238a166c39186330e5e189c31a8a8714a24d3c2b6472f94ea28d4524862b087a29c2346c03d008216a4291856500f201eca17865d258616f439789ed09421d5439e868d14a216cc9e38a870c4e50d4908468d894201dc03a807900f61a32397c4a100ee01d403c807b14c6299c346c219272919962d992b48b7b147c25087a3007a010433285990b5229a454e8473238a1a8c51d868d14aa13dc2ba843d0b7a149c54787190e7217d436091d70ab25e841f184231296242c48c96af04ae0844ae0468d8eba13c42d992f90e8229f2332ca7d059a295428f84a10cca2a74a178c9514d21aec23992e10b3a2612332c51f059a29542508741087229a22a0c4730b364b8228fc03b0082147c2a08a248a3f147c32bca1b007601042a0451f8076010428f85418b4e129a28fc73d0be612843aa86410aca15d42a08935128650f43bf8a2306f249aca17899314521a843d8911b0b32147c4db4541942a12843d191091186285c1b384f10a821f4c9088811024e0f8c50f830d2151190639e803d0082148c2cc85a9142e28a4391869d0f6228548e1894b09ee28444858527087a16f438c8a1f2ee21562319c03b00823df486e849321e518a63a8874d1391186e13882292b8115b651c926b132912862508a0a8ac701dc03a807900f6) (q (ReplayFast.packedGroup 6 0x9f45c7443d971610f45cd87eb2f5510f65c586350e7a1d5435d8b8f0e9a16a421e8b89115a103c428852b281257fc07388fb1202442449e927b0efa0534179443d8d761d5434a89a5134227f45c684f70aea10f42908b93081e215c428852b2bfe053411e84de88274424b65427d84fa51ac5c4427d84fa1674559427d972218d434a873d134a268413e8b992f4249b46a2894b1292104c48888ff126e2e2cbd58b9b0eaa27f4b8486290efa50f427082371a4109f65c886350d2a1b8439e85a923061ac459f8303140616bc13e85c309b22e2c4ff90fa8b871d342399427081e14842779743156509f62d784730d2a1e942f985650aea4e545c68b9b09e2170c2c78b8b11c61af426c9615212209f44a04a03972211cc5018575171a27f45cd97ab25f62e2c5c985b109b20e7a501c5a90bc927f623986bb13fa49ea4ffcb91172a1dd4329942b17361aec21e946b171a2e3c5c4927b08e627f6ae4895893f703f40b449f598a20b7c5c449f3a82e1d743ad8c6c93e326648d849ef91c6239c447d21b10e50b6618b943284e70354b1e888e84df1b5c6f3843b019e0fdc16c827304de268c01881332c6127b61f2937093d711cc2ce858e93cb092ca1949e382ce4c3a4eec7630c9647da1d0c715074127564ea89dd0b62505c63649dda7be317c4eac5af2eb5273e0a6950a8e1f059c2cf870e939b11ccbd0859b2891272e12196448c9308843248e5a93831e94b90498f931a1032481c47325c1181e30389e312de240c4f5449d8d461272481c59f138122de3a485810fde1d843cb460793de28044fd86070fea52c44c74607ab1a00cc01c942f13e6273434d89eb0c0e240c45b896f26c6278a4e4c6ad0ff24a143288e448c0f1a5430349c78f36584c37f49c583c2078c04449c3926646dc8d749c1806e00e4ac1449d806600e4239859b0939181e01b80390c4a181a4dec5a927890bc62cf87b722fa5c9a175c0df04623c8c1784017802e0baa4ddc01729d926e600b95f2936f005c9384651802e19424dac0172ad526ce00b90e49363005c98b49af802e5bd24d6c0172e39269e00b93369347005c9d0499f802e47d24cec0172b950c6e00b831a9337005c4e34999802e4c024cbc0172511265600b92948717005c1c54993802e47624c8c0172379263600b91e49317005c8d94989802e45224c3c017228500c600b80308113005c04449258d9224924c2c5810ff24d02320c9850c82424424990888c83125c32049859eb63d642488f569307166c56d49818b42167463f497f87520f724b8c74122cd25ae3d5969e8143005c050458983c21622115c6dd0daa08aa4b4c13f0251259e0a0853909720bca4b2c5c523e5258e0b3913690ef00dc43b49618d3258fa437c6bf10dd132e35284ca8faf16c43eb495f8ee24cea4a7c7a123910e9e3ae83a692771cecbb94939806e5e0a49bc6952c4524963ae922292371e94bb14909878e4d12166c4d90599060e02281828c3f1a0c30f48dd8e865ed2462c47d2919131e36f84c68c371cecbab4009827600221f5c3eb0c35230e117956e80f31d8403c48b989e65ea2456c5ab2be9225e35d9752911f0354b9e48858ea24c5218ec75106390d463a883509103050caa348798ea24b4243bc30f2d2521ce3d3911290df1a6ca1648598d7a5c12428c73d280d20c639e940a904b00e4a9847f380a253aa3f6c71f2845126634c84988f9b005c2348253247d1e2eb1e951a807708f4a3c400981f2045a002c4930012205c0578005001e00ea3bfc76f0c2e4a6a3b7c75122d90a5e14b95a08e7304ec07c853d0ac652ca397c3cf07962b2a2c2c585079e0f345a1470f878e49ca379d105015915deb658f6928110cde27b8577066d1a8680784b92021132e12d83c52f2e1eca148c2a10522132a32dc3df07c20eac1a7c751069d19660a5817703ad173618b877326a10e6606b83988b0b4e2455d4563904622b446a800f0859153e094889707cd13063b887730e4e1c6488f844508c21482219c4f70eca374a03fc08100fe196a1cfc7590d7a10ac315860f117212fa1bdc0cf0dbe3c221abc7550eb634d219bc7490a490c1627885b10b3e511a166c46f0d7a12fa15ac14d050f039c2ab423f8eca1d2471c42198d36096416f8286805300a4016816e83b7223c90d8803129e165433187b680f71024aac4041802e013c775403b8072124c22992dc803b19d434282ac802f005c21981db14161eac00e89fd002e08fc3a8807b06721db4020870f0eae1d6401d89f113ba0f8c35085fb25d21b542a7910080830de400e8017047e0eec4fe85cd13da1d0402097c113e901060ed803d141500ee00b823f077600ec4e582191346097c2e689ed242e0e7a01fc5c725d500f63b696808077076c50589e50b9a005c91c89fd0e7608644d18751007a00fc89283d1132209643528971056a0eec3d0803b0082167c3dc894b10e23fa44e789ed0be65dccb28876f13e90ad61f780170eda1d4401e803f224a0f4410c89a313220b7c77c89f480f31fbc3f2401da472005e1828a03002e273c00e89910432268c4da86f310e627b203ac3f50b8e440200ec21900ea01e400e8309060a0dec32c401b9f86435415f9076802f16144ea877f0de6173426c8699136a00f401f80410f421d0c00b87b30f62006c24b9063066e3fca00dc03d0076) (ReplayFast.packedGroup 6 0x2f8c6668d5d08ae343c0a282a10dce411c824849110490a868179037206a3e2436784bd17c9080e2bf86e10406571c10185830f020a841a183928f071acc2554393acf6484c75542a187ba0e4c13591e1049a0a823c0c20306f204d42bf858307761eac2b282db241a1d441e883390eda0fe455093bf2ce6129c6648a311a221bac4918921231e23fc4008b2d0f0235046318c9b18fa321c12f88408f031e043818782959706240c68f38881b0c5c1a7420387f6080a150c6750551080e1018503026a1214150960907b9080e15084e308a21fa434283b907ba0d3c101820504560dba150c57f081a19d415086b3220225fc1d4834f00521084271440d826a358c2718451081a0cf63d5897f0fbe0ea41a7833d2b2254a2206cd6308a2138c2f1857f0b060eec3d587e90d0a1adc36e8acb052a0d3c1ee82db25d6129c664816d24f210341088d110dd6248c490918f10022bfc6a28c7318ca326c648875923192bfe5e88aff17912f965f98be49ad3411c8298f4d20ae3e347ec904f0922064cbd24acb88a2138c09a82a915960f448b6836e95970f7419e82052bde54a456580889ac7140c09a87ab1ac60eac3b693be9acf064c7a14d63826a12141ee4d6183263d3253eca7d105109ee13d8b90958f2b1c5af478f8d761e3a6afc3ef26d9285e50b905e95ff2f645e58bcd15fe2f3a5fac6970d2a32225f9c6e117ea18d45f9498f931e00c2650c14302923282206d2eb009e1db488093df06de268c3418735250210326aecd11209d35467ce909c9a9342bc83283331ff51b3e7e786cf2055350e6a48d511a8535163a1979a9a832e245cc8b8f2f2a2e423a2c7452809348680184951a812e9e5d38d209a233444a0d8c868d6b103c00195350d69350629e953c974f038c5d34d21974e039c06f8f469a3727d45a84373ae3e0dcc5ac44e38e42138a5fdc67d2ee92f8e370865317f62f8c81d4a9381222a4a689c3fb039d344631a916a953b03a40498a9c9a1f40cc37390528fb703a404980d10fb65dfa676c4cf0906110a672c4bd214d2de60718b78999b33347e940d981b22de266cc40f00060a8c14995350d21335e3ec93be81b3039c06c4ccd9f9e1b9c7ec4ca19fba1b9c7f34457a0561b9c81d4409881210fa01bc0370c02115ca3b4c4d813e100c3c34bfb84720904814424580a2091404440058926554c00288170c6e228420d440d888a10325fcc45327b92fde229841897c718f431b862f1a81290e0268a4297c3034c5c9804d01112f0607e94fc974f2e9c06e80e51eb12e9e7a180e120612e964c9913297272e4c5d280e101b63c9a5d2cf4701aa3e2a5c9c0dd01ca035c79445a38b16168a3edc7fb0fba1f6c0e547958ece1e525bccf111dc23e625bbc5c716930fec0e64b47849609441a74b2d982230244998c0a95ff1d04b924af18d2e1cec8d44acb813603d2563c2df172d2ade36c964c956b1cec4e640d981b23e2a555caab16a213645a94aab8dc20b7c4fa84d917152a96029845f011101060d980f5008108260a18208954319e421f840b0a512a76b3680d0952f2d6416f8b90952758f446a4a91827a052c7e24041870a0102547c76d062e0dba546c14527e60472543c6ab24152a169bb93ba950700e496e4a818a72293a53ec83529c129ee20093dc94ef19dc34384a894eb1d441a0873694e341b4118907a90f70904b2b41298472506443d887d106a2154a6d812894df4c9c0184a6da0f242b437390b285670accb054a6ba71a2aea39cc44d096e1ce2274c14109d129a67cf84b9211d299e87484bb096e3ed2532c239047a4162531c45300091b2e35282590f4211dc3658a631232238c4a5917f0e0e4cba531c7110e0a511a19dc33b0aa5298627892c12e4d29763a885fb0ee24eda4c1c9912345253e1ea87c691d3260c56a484188ee1af44a7433d8ea20cf2198c6a52f1905a609f80f90662046a007c5a311d623a44508841082a003c0b44a598e421cd429044d18d0e19fc2684a55828a0cccbd94a518f424c82526c751262519be33786e71385292626c97429123059c1d288911209291e33b87c0948b1d1c2d48581284926b6ae989ac948703b40444a3faf1605ba51dc6bb17c528e651c8f751e6e05f479f4a39947240840c98fca947305e40c08ffc946f013c028836c946b516c0e881cb01d60222371c8e311ce22d4438921b09363fa437188729467014412480888077052401d4a318d7e1af435c8ba6945f06440c58fd6945716cc2da8afa945317cc2a04a259eca3fac0c2904094470a143008b58943f1d9491045418786150250dc1672d9128660b395b68a83096c3538540942f3fc419990a4942b1d4418c83d32b0928461df856094171d9c1c4948291bf25542d984f108ee237a501c59f2f2126869e4915b13411e563a883890f2927fe12f83e50745269639b8521081e000a4d0c31707120d3a298c759231e23fc9a1860f0a621dea4a0c32702d60eca494c259125124f622a8418926f47cc1fb868f10af264c11195c090a34bd44a145c3861e1552295c211125509be114826e89bf1b0435d8bc0887b1dcc3b8911e85d30d1402c427d81c2556a13dc6350d2a1cf42f989a5134210f435e827d17361e8c3aa8b8f08ee5d542da8959272a503448089111232053430186052e1218a422a823704f61374174427d8fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d62496c04f125930ee35c90e085db30443128c3a80373f0c7be801b05d9332604b8cc89a27073caf781070061343e1eb9514948f1c745234cd98d0e19fc2694cd788c211024dcc7ad075626e439b49fb812227ea666c0e529ed3326149913897cb1a3c0f7899291f323e43024b0997ca43b47ba849321b12a866a185a1072528ae5508a2b15fa16dc5854aa1962e2c842d88b0887270e4c5504cc7abda331c2da85b319bd331e67585b71a1132868cf91a70c512fce2fe85fb0d0e19fcba74be597ca3dbc2488f7297cb125424b90d697c7415c81a86e720992f864d1966896f3050c08c4b498d2e438a599cae713e32b6c2d98ad88d6b03d435a41979fc640043738ff881372ccc04d81969337266c71a47db93e244723c0c7810fb63f4a3c0c781030a06247b846eda7fe1bb257fc6950d362d62565cf4120aa3de40b990229543530c66346cf812a1b3a25ec4bd21bd1f0e3a387c285330a6481c4a6794ce3ee48744a6b81b6039c7cf40ad815a414c6b08fd881bf037c0709092910319743a683dc8cbb19741ee47e587ea1f943f3872926a512f625e8fb69083136456b47d9910240c235ad487011100762e3801d27b514a61e183c716c114160c28f5e89c705c40c3901c85271acc1498690890f1acc15540d996f20362228c7470f89108657b84d9160d065e7a3819720790a8628b82a0881b0a6cafb43e9876a0f7a14ccfe502e2406a081c68f099900769ef801c80830104081818f15fd040e7a181972065010683e902d031a3d5200ec01d0082545408185050bae108414c957f012a0404206816e8207175c14c80410206178c24342998bc6175c00e80412a2a2d2209ac3192e59040e2ee81350fd6175c020801d0f560f7c1f0831902060a6454e83ad07d2581c29443e98f5619d434187d907d10a663f5801d07be175cb0441038fd600741ef85d70082577cb04404185320102056cacb1ffe06147bb4041815a010428285d72f0d026e0c7818d1ec101061fd85810bba178c3f580410aca10242eb8be2808317743f585d70afe00743d586e107be01043ec84510d6a0eb4b044041803a160405687510bae1fac2ee813507be0c642f183f502064bac37093cf0afe2a843d585652efe477c9df83030d0a0ed402088410dc20c0c688809a88af138c5f0818d03123cb204dc09b08ad040e00e87eb07be02b418c834f22b61872056c581003a1eac3708be50a22056c8a38125005a040caa685e30afe1fac1f08a6b0eda02b2535c689257e52d4aca83b714d63b2a14cc5dd0bae0a625f2c3fb0bba178c00e87eb07c210242eb85810aca2f8e975884195ca2b8c56b8ad910822b7a5f0cf5b030a3f825bbc6770d0e1292537d465128229ba599d04b2176062c7b84aff83163d6a54ec3a907bd290e16f8aa6942f0c5c8ac48938e760c12420c73b25ad115e66688411ac2115a440cf59030a3f7a115c1e904550a3614e828c9083343c825401d8bba0072412c2d31b510a86056833f054100762eb801d0db659ea3efc25314851f7679d81851f8d1f6e7a381932095151e2a384d08f033ccc0c68ff6803b160400e4769877e0f3460b44e3a066359c7e742f586920aa2156d1472cc20f72101c6770d120ab204dd0511596436c7ff8f77110243ba00ec5d70bc60bd4101801d0a2e5e8c282815b08421eac37084e301361f6c15286d50eda041236ac6770d120aaa082c15b020a4ed4056409ba28e026c72e86cf04d6458c3ee831c8d9f04040b742f58afe178c00e850502b610842718a4305ea0fec93c44e3803a14142718421af0e0162104d5790179007600e86cf0412178c21046cf826a1eacaa28a9d22aa1f64228849f27a51086b3d87df039900761018421003a59ea30fc4952b3d14a622887e8803b178c10182090afe160c3ef801d0496290c0e642098406178c1048487890e59ea271c5e31a25121e04a86850fb21f7c54e81cf020e56fc0b7420984060824210c4212cf5115e82b8f4d209e414c6909048884319d4b5a4209aeb60822204c4570812108479581971fa9115e22b818b030e063c79a44579ec606240c68f2e88430654b088f4888133d14b088fd08413082414cd3d52cf508262f1857f0b06115c1258a4305160a643709141026a080c3d5840906720824b6e953508a21eac24391df2d8908262f1857f0b061f7c0e78be1020e56fc0b78029004e10841058d69065208248008f391ff63fd41b48f80881315fc37091410811115e101801d2cf510361fa81ce8813344420490431fb206447a644099596430c0c58f76872718d43158cc28407175c10143398dc2526c59942a388c21112150c15b2571080e3f5820305421414bc342a18b0604948a383dd02060fd4b304203826a080c15182a108120ce41e881350afe1eac2068cd7072510363a885e308a214a454e8b77012a54a2204c7ab07ba39dc3b691e12c120c7c34193a707d34efc25242a18542080c14982a3026a15fc3d586e1067a1da436a869125ce187a19ec6e10ca50a86101829f081a15fc10182a305260cf409a87ab07ba0a84281851307261f6488e43938526581c66c433d8f565874b39840922b90a8610183dd053e0a8c14d96090afe11142288a9d09c60f741ca81350bc60eec3e5833d012a1fa434184a5017a034c1508d1115fe35246508a1703ba212444983e88543) (ReplayFast.packedGroup 6 0x34043af873b0c562bc43d9894b1292242c48888ff0a62590c30786e92c6e1dec1878233084e039c2b3950a87430f1c34b8f1d078e1a5c67d8cef0bea1d7c278859f02ce29442a681db17ce252c4a1890b23da0e841f193c9042246e467b48cd916a1262176c8cd05da33f43638c3f1a72307e8978f0885db28ec4668c1f184a304417689c2983f1e3c90f875d1e21233651d88cd183e325439d8a03186e33a469983c70d8e39246974c1f8f1e3b9434b875d078e375460f85b721c61c043a08d30983f1d746758e4f19cd233651d88cd18221b0460f8c371842167cbdb4c1f8d82307c4ac8955121646fc604975d252e30d2466ca3b119a31841e38f2318f523363c783c70d2e0d9c6ea875d185216dc8d7870112aa1c1c3a18801281e0fdc63c88cd179d30a66ea8c5a919b10ac4664a3b947631d463989319852341c6168cdd0b3e0f1c4984c298d2e3c9c61491c718393c9e1e38c5918d23c8e2cf8930947728ec64f95cf1932319c34b8f1d85e2320251dca3b1e3a305a732c5492d1e4bc47324f1d8eba325c63286bb0b6e3c463e78f0b92aa46fc6328f0918fd28ee51d8ee598261aec6e2cc1f12aa46fc60492971819307e93d91af183d28ee51d8dc5192a31ec74fc73b140537161e386970d76375462d8ee518f928ee51d83c71b8a0f8c1f28e9f0cd7167c50187090cd53a7e5c78229279137162c08751078e1d745f78c5b235e255440089171a5e0f1c7778e9f0a992fbe3ae859f02ce16cc9944a3b8eba28ec5f78b8f0b021d243b18dc52b521524a41802d081619e4a284f098b62399a77cc6992d353bbe1e38697233e0d9c4aa8801281d3bae27881670b6239a47334ee991fe1cfc34a86352d7a1552773c73b1a76167c950929697df0f1c50883670d2e2fba772c5b721c528ee3ae859f02ce37542d991b514752f1e1e683c7178d3b86b7494452a1d23363af93c9119a500a464c8c92c153b7ea328edd87ea1db44ce831f23d2447492a898c8b5b16b49e24ed9a4d25ba276bd667223e350a76ac31f24aa26743ed87512cc10e861d0962c9d3b13c42d88e9d22fd3b0e0b296609d571ecc4a191ed02ce167c2c985910ce21c548304ea1ac860adcb054e9f8b3239926fac3e51be91ca639487969d3b200cb554e99900625349ab4e8f89f24c62743cf7b1eea1efc7b24e8592aa46fc2cb81652361254e06d89529d074d6c1bb4e8187da0c7c4ce8d110ece495273fc635269939be2cf87432f2139b685f900d0a6a431a448c10127ad19ae0b388910cd65b22734c30f0e7e19b63d3866c9ccf059cb064e658ee215249e38ab704de118c8d2843e9cb713c4b734e3d8cba114242bc3f704ce215cb6b4dc587ee1d9c9e3854904522adc3c68e5104de371439a86791c79373e3928dce9c931d7448b869d12962524380890b11fe39224d8c133136139263138e492edd394e3158af09c9f1a5c39d86bb2f361c044a58949121623fc725444f87ca5b0c4ff4287829a113c1434e4b8c56202c724c5330ef538f602c852694a31d0c5284dd582ce375271cc4372cb938a64ce87da9c2f0c5c1bb4e1584e25b62709c73b09e22732706cfed208a05c480e4e0b8b3a240a702c21f27f538061ea97a2871f0e3c1f04df39be65b7a6ffc59f22e928be0e683590391289682887bf145e28926fad6911be7445c4ff4a2f945e3d2c0c38f369bdf407482284e302ee3fb428890c485770aec15f90689bdb0884a964deb83d226326f3c31f289937763a494651baf2634a204dd58b3e5b22156c2ad05ea0fa26e9c233047a41aa688c74928820c7c6884a778006103c53b4d1193320ee253acd11190a5e1464a42a58daa29d41524dcf8e3a1ccc39889a48f33094c3cc4dcb8e3a1c943cc48cf83d6233a123c247071519163228dcb2b61191636884d32b621914676404b809601147d94dcd86da079cb5c49fb88ce28ca3c4c7890f0a1cda08bc147022d210e4fd88431df9372e23184ce9b9303e44fb487992ae23fc4ac89010c6a21e439a96f89acf192c3b1843725d92b3e29c8d66955b1c9c29043c5959e2cd41e28aac9b8f0204b444dc584520db26e1c751276d370616b88489b7f1cf43be4dbb88e61674ba24b438d7644bc2cb45c38f4e170a1dec6bb2d910e469c683bd16850e3e1c8838e9b7316145728b6107922f62294cdb90a522d341e78c169b732b3455383c515c936de328879284d309a40184a9381ae2a4a6dac477254a5b824a3c5f30d2a251a6d8d29b13590266a8a80bf0132134a6bbcc1302ce31ea24bc003092e12446bb4daf8cfe19dc05186f682c305849064dad8c4e49b210ec21d06d9367e0268053099d0bee113803085f30be417d80889b3b0f7c17ec2fd05fe02226cdc1cf075207226c9c7a30eb64b4c908438f871e0222498d1c10df2250c8f691091261364660983e5172929cead18a72928b25143e04d8b8d2e0d9a6c4c697235615326c3c6972b1e15326c2c73b17e135d67d682b705763e5a6b9c0910f1535b6200844b086114162828fe49ad35454abe81d09acf24742b1883a9ac703f4a4b4d6181ae075a531c0e114c51e2e072878a8167038405947e58b8e1f926afc7a52cd535763549454895f04ec25745478a8e33626a4c76d1abd2a460a18a90845f08bcada4d438da24aaa115c243045526ee02689ba9a83099c92c4d218da6)) (q (ReplayFast.packedGroup 6 0x108c224448d9736097c1e3873b2f36252c488890b0eb21a5c6498ea109190a1e21283a3050e325439d8c6f140631ea143c263078e171435d866b050e0fdc6368c710c562bc416d96ba8cd71aec1e3875d1baa31f47278c78884b098c33583a3084a31d4336873b193919b636b85c51902167c0b384f1139a315c2d3927d0bd6068481144258ee2130c336842518dd19b61e3869706ce10945c6466b87461fea143c3c70d2e0d9c5d989a913562ec45d7940f0e7618ac2cf894b12922bc430d90f11216244447f8231050e202a330c107126d184e2c092cc8a5f1d9c36b964d0b02520c4ee938f071510961e38425172a35dc63d8d9112ba27fa212c3c70d2e1aec1b384248747098c1d18767078e31d463786970d760d9c5c695fd07ee130c6248c6918da16849ab85f50eb6252c2a0890b0a5e2d521d1c3a304c514be06785c504ce570426782112c910e8e3b383c7074657f4261853f0a5e320462b859f09e23a64b73452f878e19ac3b384c307ee57f406783c70b8a31ec4f48c7918961a5c35d85a126ae252c4a1890b22125d04330852f28064f2409982110446184c2118ba48a5f17d41ee8bcf14a213bc29787490b023af475f87368cc3171419189368c87264c8f944c3956e09ba1d1c4c3074614fc1e3825f091a0f9464c8c8119261a5c2cf84f10bea1edc528894b17b6242c1f18567a79208448dc8c8a891b076c246453f8eba1d7c64943a38746130e5ca8b9b0d7610966ea8b8e87470f1c12f842507c6076c63d8d8b1901076e1e3859f09e2059c0ed83a2891b31ec7778c80884b0f1c212836707ca1a745f78c76884b1d9c36b964d078e171464c8c810d2e167c27881670f6e076c4a1940123da0c3c03b8bdb08da500c4d893c884c7098c01e8263084a130c29f8d2b1a0634fc62285b11cce239c90d88e111c6242c0b384f107ee573c2468d590eb239a460283170ace2dfc12d83a50e121d642d88e6711c223fc471890b2bae3554bc08d4c8acf099c17b96ef21620844bcf8d54891b1fe42468a0b1aaa30143af85c31a9914fe60b8c7f18e6487c632944b1ccd130e261853f181a302c2cf8723182a167c3fc848d1416304436097b70b661d745e388048987190c2b384c28c8732042b3c567078e190c7918c588c87059c2cf83c7120a200c4a689711e4631722b3cc6918b60f1c298c543235d10962128c17084a327c298921f18e61d746328f091006256c4f68b988a63487c6858bbd0eba3c2c4f64425884a159c3218c391866309c62195cf0a61190e606859f0c8630748e1869d1855190e2cf8b870e465edc61145678ace190c261c4c318e9193e388870b0e2619b42ca44c38b3e0f1c63384c32e4d190e6408567878e159c791864319be2e8c39d825f07ca1c3a321c59f078e1d742d9872322522ea22b3c3c718b6159c5d783670d3a34122b3cb8f078e16dc3ae89ed0a87255440084dd922e31da212c263084a137429fcc391866309c2cf929710062534ae78971187913762128c0b084a2e1c6e24425884a31d463383c71902167c78484c3900625344b88c8a884b1fe42c09341048e3c9c21285b70eba0f1c261845a848f1fe43b39483071a16f4327858126821d242be85a7256e373c2f281e3036254cc123852489870f1c26183e5171e2e04b9244c388de168435185b7078e1984446896304be2e3a22dcc4b22522e22212c3c70eba316c3968b8a87431d54b4842ed87ca37ca131c2ed04c6305c1d085c72e324f6a1d0c5c718e62804bad8c7f19220994632426385da109460583a104c65c5c8ee42638b8e0f1cbad8c6d0d7231b462c8c7113b6277c131442585da10941d08c130d2e303460a88931811109617683a1084a3254630845b18f512ce881844488b70f1c2cf845b1e1110962e3842507f25d6c25983c70e765e6c4a5890b0d2e0bc425fd6e918f112ce51883c70e765e6c4a5890b0eb21a5c62d8c5f0b3e3aac213c62b21e214cc30744258d2e0f1c63182f118f90e863f791dc85db28ec17683a11a4a34ac6198a5b14be338c68f878f078e098c6948d0d0b3e059c3a485810d2e11dc2a6894b1286240448891ed0b2a13bc38384251976169c290840f280a345a212c4d90dd2189468b42638bea1e8434b873b0c561d5cbcd8af112962524485891111fe590c30786e92c6e1dec118842509ba12cc0a688091232219c12f826304250e861768a3b074233846918c311a3a449c685921f02ce11dc2138d270c5610d44ac895712aa240447f91bf143222e42cb859d0e0e58dc3bd8d15029a4c2ca04442798624844685847702ce25644aa8901237e28642cb859909de1c1c3a485810a42103ca028d1487430bb44984287ae120a1cb1b42ed94760bb41d08d551a062a8c6228d571a7e099621586c30ebe17d427885b108ee3c2447188e11176242c46584c3097e2164499853f0a861b9426d862f2b72246c6af882104ca03121d0c2ed14760e8467f8c41078e109c7738c948a63167c94b845b900625349b4442798820f1c67f8d4f08561b0c3af8a9515321dd469d84f10b3e16c423b92970fae298447188e1100622ec48588cb129a12fc499979f0a8625c422d80db046a050432143a18742309c6088c39252e238c485975d18790e861e383a1084e14c434b82f11dc234f2298c69705e234da213c6970f1e1e8467d8a41147a) (q (ReplayFast.packedGroup 6 0x33045ba8d2f0be65b3a227ce691cb50996a178213192a1d542d4874d096a31846378c7b1dd62f52109c5a90e9a1fd471e41db819a084c16182c703b6102c2d493c52e2a319c2278264881750bc2d4874d0f5244843fa958d08a219d433e840a889f1af422742658d7a34f46948b7d02ce11dc4f78f0883b716a43a6864d058616a43fa826507b22d2ca1d8c670d7a1a2c0ed426597860eec63a8c6719023c24471890b04ca1d64b748eeb12be2ff2132ca9f04ca257c6a942eda5aa58da109c0cd04260bb2205c581283e1fb4292833f02460d14285879b0ec645e44fd85490bdd084e161840b2a32460c33e86750b52291ca3593c5285e1d343d482130b02507c3f68525067e048c1a2850b0f361d8ca109179005203044fd8acb0a932ffc2f2440b8b524f143d487f50427084c62c8c6902ce11dc2da86bb18e22d54b65895912aa22244394213842616dc8d7895912aa242c8df8e6718fa5ba463c83a58a9256a42058a5c84271d7435d82b118b6059c27885b32dda49ec49a895912ae255448588cb237e22242cb88b913a6275c6318b530ce211ec1e183a50e120c4c18a8e65002a317c430862b2c6e3a44959821285db03342d4874d05da193632e951885db033416186bb0b521fd433085af0c9e0f64883943b0c9a0bb46348c590f9e059c23b895912aa22244398b548c9f1d343278c5918e21d5463496cb02ce11dc336464f97860eec35d875d0c9e1f3c4ac8955121646fc733866718f9198606687f5058616a433083d9220e50ec1c8864d18b231a42da90c10b3a3122326c6bb0c9a16dc8d7895912aa242c48891bf1cce31f4b7486930cfa597c63c464d8d76316c0b3864c8cc31d343308c5918e21d54634816708ee16d4baa866d92b2255c4aa890111fe46fc2cb84ef2df231aa330cbc30776193c2db91af12b2255448591bf1cce1984333d6e912be31e2330c5b7235e25548df8e6718f9193e35d8c5b02ce13c42d9927b12aa46fc4448597179619c4988464d98b65b242ce8c4685db1c2c3aa8d09196e15045b742c38b5250bc1618c99172a1d3417684b587760f0cbd18b5c85db31846378d7705d90b0e2d488970c9a5634161943b077656342d48c9d089f319c63a8c810d16059c23b8f09278a238c473888f16c50b0e44b82c3171e2e2c60f8b8c858750ec1dd889704be0f9433387d1123e193c3aa844f0ade28440b3895910ea1984bdd82c316ae316c34d84b52df519869e28bce8c9b16a43a686250cda198464e864d175a2edc5d08bbf09b21d6427885b11dd65d0c5c193c5168119362d48c570d564f1432646ab98ce1a2e63a8c8117b61d64775466d87760f0cbd18b5116a62d7c59f865716b1198644b866117122e2c2378b8f2e922e32330c25f07ca1984327844f02ce1f444358c4b0d325a6cb6d8b688cc30f9412f85a9278a193c3aa844f1422059c5ef8ef917b9193e663912b02ce31f2326cc6716c61364494464b84be0f949c546258b521d343fa8581268238f2131c7050c9d076e66a8b7d1a9628a469e40cd83b6305c13193df0199087e36f87632c9a1b7c6b3821f1389183e0f38e508b434f54253911f2555131e0e781cd026658aa066c26303b60332246c1a3033e51321d3c6d70ec6593413789c5071710dc325965c84df1d8c3268dec819b171406695fd04de0d9c0f184c307ee1b7c0678d9f23e63364ad784cf2d761a2c2418ced223e131cba69603126e021c00c830b22da35021b3c3f7019e57bc0e68661039d087e10f864d2bf503362e2848d0b4e03341d38d43223e2a1a066c38b091a171436b92ab087610dc93e80cd1b3e169c1b3877113461fec2f581ad034e27141108376871712342d385c50b021d2435585e707160e9e5cc8c7f193e059c12f87a724ae449c1f2919d12b2255464b8c73140a3224648890112165aa44448bf5074e18948dc847b08f2278c3848ca1046221dc302438b83c617146cf86d724fa4aac0d681a7086e0e2c6e6448dade2327c6398b9918fe31541f2859d1249076e13193df03b50a1e39d8c6f18da183cbcd41db83b63064131828703b6191463a8367193a315c2d086a30e760f1c3dc894323da396c64041db84c60a1c0ed848c84df17148f98483019e56bc3da8d9f07ee09bc676807b223e19b2246c48d0c8b1fe432286e483b7076c14346458b8a033cad78d9f0ff21624322911505f11b962e28d9f0b1216044e4938f0ca2271a0edc1db04c51aae36885c5118a1aac6cf87f90b1201ac8ff41db8b8a367c1b381db019e0fdc13791f30f6a56bc88f848319da01ec336c9372e9a0214722813309f607440e785e12b150d9e2e28d9f0da21aac6a1847d0b4e2314881920b223e19244e280890b06179a0edc66d03b60f1c5c683670d463122336c5c51b3e1fe43b385890b021d249c78db683b7076c2cf85a11895076e1e381db0d460d9c5cb8723171d191e3238e3883b7076c5cf87231739076e12f83e503b6312a335c96103b910963aa875d185d0a1e1438424891b123460544c38ee2130a246cc0d1d3e3052212cc1918261aec2128c0d0b3e4c146074425928644241d1cc0b24f63032143c4250746098c1438c99091a31d2307c94b12161122246c3c70b8a327439d87592f36252c4a1890b23da1234afe83f7089234dc668859f02ce11cc03b44498d7218acb21860f0422) (ReplayFast.packedGroup 6 0x252c3d988dd1b0912fe48584bf18f91486b748cbe89f74c8c6008c030e765b5225ac3cd079e2d12227c67d0d5a5ee21edc3cd17990e9606683a507b6113c64f921f0f4a0c646398c6509e246bc23b895912aa46fc2cb81652c1e4d945b08b992ed23222227c3db089e167c6338c75252e200c4a693051915113e1ed80cd074a167c25a84fb16a631641e7844e89f7167c23b8f230d8e0f3c9708b54896b167c981960f07c60fc40b284b50b6a37fc8f544b598b224945c543db87b631fa228c581273d0f6e64083db08a1116e9c1936926ae2d9a228cc5b18d214c4212c3cf16ad0f6e1d2976101990e9606683a5084a0f6c64f921f07c231cc63284f1235e11dc4aa91bf23f2165a227d38309e21d742d98850884b03341ed83a504d6327c6398c65243e13c48d784771d090f6e1d2859f07b60f345e58bdb179a470450143db87b60e92205c40f28090f6e2cf83db18ce2f6c74e8c7487b73c8c5e58e6f18b10e961d28c7f07870f345e743a598fe316c6408543235e31a21b3c7491bad0d5e3ae92ee84c72fb41e48b7084271b6416a41678b620e7a066c1db27be01ee03d81db019a084c0b3807b04c6302a0b3cc3902ce2d3c2e285a928d6460c60d86750156167404c8f78851316cc84f4263842603340ed807b02ce113c6038b4d015617142d49183181a19d42d9859d07b5084e03d8c0b00f63064066807b02ce03343fb807b03b617141ab8c13181a36ec603416798161ac48c1840b181a1fdc60c84f10b6610942d493c50f4a304c60a96cb12b2255c480864c80f7076c9ef80cd285e084c63a8213019a076c131890900f652c42278c9916c6059c62b4263819a076c03d821304c65c543fa8c99193a2d8c0b38c572bfa22b4be88b9b081e5a6464541678d36096c0b38e5b0b3a11cc05586e284c701ec3fa84f102ce32743ac85a917864f141dd8bdb061e39a472d8c572bfa2e6c64583a52801084e066942f019a076c03d821305120d9c22783c304c5113e91883d90f8d0f6e04c8f7487870a2403d85c50b661d542d491832a3243e433d83bb0b3a0f6a1b3d4b1051301ec2e283670512098c1abc6af0b5622b4b0b9515099e49f436b911e84c7059c6378c4916aa1aec2ce84730a820f0c131428986ce01ec2d987550eea17143d485a9089e57f435788ad2c2e50ec1ab8288889f16a43a6807b0b66059c2e2844f18a212d45ae859d01564084aef8e86889f16cc278875502ce171435d96cb143625542ce91bf16a2165c1e1846d07b747cc22d436780f60f6c3aa807b02ce16a45e183bb1bea16a43a685c513c22e341b384c3019e5b5c42b85e319da133c27d845f0a410f6e3aa87750b660f6cafe85ab278a0a262d5874d051244a413dc27b17290f6e2d984f10eaa059c2d48bc3278a0eec89483db17aa113c62843db8b6613c40b386bb2d96286c4aa859d237e2e241ed8596842703340ed807b08a2152406681db00f6114410987f50a93325435d8c7102ce1d7450d859d18a62d7cafe83c31bea2e5a228c07b0d62460c3fa8c950d7616a49e284512bfa31c43ae8bd714222e5a228cc7114361674629407b80f611421abc40f083e343c001835688a350bc63d440b8d6244821ebc2df171909ee13d8b9680f701ec634428987765e8c1c8407b8b8a16a403d946b230619d4358809905120a4e33d896485131b84bdd830321363d7c0c0818d203640e40d095ae80f716a43fa829300f60a249e28c7d0eb2320435d8c7d0f4e17146258b570d32096c1eb8b8f09860fdc63c85f50892241c967896487af0f0c34c86bb0c96122c49442898fea0a2464087150e1a13bc2d485c508160f5c06783d92b5e441a149c7f50b5217143d495fd0d5e50ec4569617081e107c00182931a1e0d5e267927d0d0a3132149c00308fa0f6414986d719020d5c205cbcf14222e3a03dc7f50b5201ec9e2828909de1c3438a8c8107af16a45e183bb270a0cd42d4874d0b8a1ea44f48b8f10ae0fdc067813306460d9c0e887370bc6224203dcc7d0eb232042e283d70c1631f43158c4b16ae1a64055840b019e1b7c04c8f7712ca01ec267440b971e5eec1f28ca087af1b846258c7916ae130c36b80ab06065eec04c8f5a85130a2463e8c81179e1d7c2fa87a7061e1cfc38b88111b26242c49a8e4a85130a243ac8c81179e284463c84c3171d0a2669e8bf11a6a1d7450884c31775076e066840b03b60334a178c13019a076c6048c0d0c4a11441448c1903b6302c0ed84250b6a1af43e7895711fe232c4ac890b019a16a4278854918290e8e34d873d0c6a5de44a3428998321af421283a312b2255c4aa890110e2302c8df85b528760eec23b87a50d7a13c49708597030230541eb8b4d170a1a6c16f825905110f5ea1d83d70c9b2f147748c0e8a935ba47328c1088a311dc35e8c0b18324b842ce8c06842716049a0821283b703340ed840b8fd647721dfc6a90fee1f021d2c5c311150b0e2fa8d9284cb1d1c71e41db819a0b0c3d485a9285e076c1328cff1a4a0efc9e28b7b074a353c3618d3b08ee3c24401880f1a8d0efea1782651a4a33fc6008213077e32543ac8eeb1a750996a1785a9058609949e2854928d6291c2058c950eaa318463d85b508a25d522a4d42f0fea32543aa8c6118f65d544aa8c6f237e3c22228c6c712b225548df84511cce28642ce8cb488a3)))) (q (q (ReplayFast.packedGroup 6 0xa1e05482b3019a1fe421b8c9f192e09766398bd907da0c7cb3081650ece267492a91e904ba0f846ee425d98fe3244b7683bd11f616642ce8c552f5a32242078744844f31fcba48c54833300bc22141158186108c26740a98152045415985c5096203340cc82270b3e0a1c3688d9f096612fc1ed86f9128647b422883ed133a0c7c22796611c8a1bbc0b2816b04a60984236868f08fa264c2ca91870e1a0f8414a832104b90a1e06682b3044e167c2a084bf07b61be44a5894912860fb418f890b122223fc884966102d647a41f685c518de31c44f086970ade1d5415e8379060e31b4b21960b056e0a1c5c6430782d647a418f83ed0ee20beca33836f0c2e06cc9a442bd93c21df4b1b862305f631b2113c5c5057a1b446cf84750bf6192432383ed063e47a422789c52cc21bbc13085ed02d6120c4c98161044e2f8215ec3ed063e59846348bcf18f60f0c46e894911fe1d743a1816b07da47a42e28c7d13d2393c63c82fb0c461dec3be856506f217b40cf946683330acc0cc86d1019a04540548c81058e17142278e450dde094c130847d08150986269914f060d066664c8bdb015232042cf84fb1292252c48087a1193a31d43ac84f11dd2322a054c2b30c8a098408a80a906220e8415985410b8a03341f6899d063e59840b28198843f1b5c3b1964d0b8a087a054c261057a0c4415980cd06ae0d9c0548be886cf17141b3435798d21d0c35d8697019a0f0c15985c506ae0f8c054827103be466c36f87f3063e4aec8f983e1052a57444c943a18a5e0aca130c2b30b8a03343228367019a0acc08a82bd0876191464085c504c209ac1d08c011a4a1d0c27891b102ca27343098cd287432f6c066826b0b8a46c40b28c750e86167c21d854d129a211427889cd0a910af615981150a5d09861f083032fa2420208ac4270566171425880cd022a1fec228842908ea0fb44ce831f13e60f34b30816504bb167c2a1859f0e864c8c501894b1286276c6388b8d18da277c624890b22121b141d085f50d4627344e084f309ea098412e82bd002a1844b5788ab0c6210b22a1cbd70e462f3223ac3c308a2150c23a8c688a871d0c5e74475971e31e463e86c508e3392463b445187e2578481f4429819a0acc2e28427022a1fec16383cd1902102e64e8c7518ae1cec27883ed063e3b0c4e643cd8da249fc76b91d32a29045615985c5019a1fe408a836784e2077c1f881e5a3361b7c3f98936822b1fe415980cd03ca0454188cc7b18de39bc5ea41158ff21714163843b1802349454d87431a76167c27886f9128625348f6884507da47a43b383671daa51940b283e1139a01dc08a8cd283cb109c15985c5019a0fb44ce831f2cc205942c880a9033231a208ac46d08a2169c08a87828333167c3b38bcd079a23744a1894d23da21143a4911d09de58142a18c48822b074cb3240a9819a0acc2a083c30f5a1d9c4ce83ed063e45eca999661179e2e3c63c874311ba252c48080a90b321604291840b18ed02a646e894d108a25244f987432d160fb463c89e702ca1d9c18f925523d226743ba86070f42171425883670b021d240f2911d09de587c18880a90a86312a054c8dd1296242c4a186970f420454054847504c2562208ac4710852562415e96ae815323744a58911116a05943fe80151092207c05489610cd6235408a814b152206cc7bf40a991ba2534422894b12161d0c35d819b033202a408a85a1056e0b84495862d0ffd16869048d870c5a18bc9f54591863e59840b28c8118ea10ec2cf854d129a21144a191ed09e258142a4c43b18ae150e22885a703a6066c05385a08a83280c3a1874117a1109e06682b3084e0a443fd44bf8e761d0c5f542918b8a367c36b83ed063e47a422786490c8e59844e2816b05f61bd414883e1230e519434795cd00610a463238771063e1b5c2fd87ad04d657144d38321044e5e7414f829106de0ddc0a986b48967167cbc887230a61109e3fc8436843f077c1f880cf06f6087c1128427039910ee1e68bda886f1b5c3b1964d071617141f6831f22f609bc110878d0c1e26b2213c16d1a2610ec5d242218ee247a4b2e952d05f610dc110816b026628d217dc7712cba54b421d82fa874b469422342b3874a477415983a5019a31fc63987f100f2326c64b85c707ea4bac2788c65192211dc2d896e9120e46fcb1a859685670e942e383f905650bc635e862b2c9d0ace1d280cd07ea12cc25f930323ba171c1fa92eb00f20acc3f8859f0b8e0fd4975807905e22d746308b950b621b2a178c59f14620bc439d84272da90bc634b8c6316be0f3c17844bf874a477406683a50966171c1fa92eb00f212fc159d7170b3e31c462c873b2daa252c4888697171a31b430d82b31abd12fe3f8859f097e150494b8803129a4c8c5ea45418fe2318225fc59f0b8e0fd49758697146212fc39d87b1084f252c4a1890b23da1d64278960902ca164421389d4897f1a5c03c84bf060a14c63a18bd6897f01e463144b398d212fc8ee87f118f60fd4981842518b6171c97580790d7a5eec29884b315e218d43158d2c89670fd498187f10606171c97580791a6a10ac2d383f525d634d4b3d92130d06194c69884b32fc24232298d7bb0d7a109463e873b2f362bc44a5862b10e232fc5b996db177112fe62d91dd0b8e0fd497580790fe20f0c63d8697097e) (ReplayFast.packedGroup 6 0x31bc63d8c6111be46ba12bc7f50fee5eec35d8ac702621d5411187cf12aa12ac3c091bf08da1b9c2cb87072819088e2da85b318b1087e10982d5059e1adc10887cf14ea2564480890b12562f4c5ad8c8d191e39fc6414219af8a164c2cb859d09e23122098c21f0261071e3738653015904ce11080cd01861efc3dd87f50fee47c41f6899d23d24df48d88325095a0c0c34782192a2a5a5c0e381cd17f6016409985af081e3f240188407223a1d4c3b884df0f9e2564480822317aa32148888b5c84472b1ca048a9684331fdc18187bf04ae088c10c813084b319e4252848122ae020489c425784ae09640c681771e79096680c81731eb5095e80a903303023d0a10cc6c90431094e9eb81e484430334061802323e21fdc3fa822084471efc3de84aa84430eec6338bdb18ea32045b18c99193a11dc27885b1044205942cb88e3120239fc645422196c632643d286bd08ee2f6c9be91b12fa2095c1778c8a84035b9462d40238186033410080228433086410fd7bb05be045210ccc6f043e31ea100c3ed0b52561a011c0cd0046030a0f2c37706e234644c440cb93ea2d9204cd1870cfa16a48834023a85e032c01185c5043202641f691e9017e0794100421987aa5462065c0230b8a1fdc3fa91f101320fb48f480bf03ca0c0c098828704a6137c08a82610f4a08845e48c49189e314c1e484f10c56086204cc6af0b5622b4b0b911f2a2a133a011d42f0446032c36b85c50f5a008c13780990986080610081310606094c36482610d92045412e82df05123122100c30318f62d5c62597bb2d45008e36b85fb0f5a0f5413586b126ba4dfc4a786910e3205ac0b69601004645b4241820084471b5c2e287ad0fee0fb418f84c30ee24954b3c822304de0264098828704a61b2408a826104b21b243d287710bf61eb4110869b05be2f2462483c90b6649ec745907f12aa24543dd87bd08da44744cc869084a71e945ed8c5716c63264be883c904a50a1e5e78c8118f62d5c62583c90f465eec05589291ad63d5443787bf09163d6a137c6d70d5e16ac93e914d2a2a4fa2130cc6f043f382c6284201806254b431082012bb9032e36b85c50fea5634a2b8d5d07161d8c10f8099060659341f6831f22f609bc1d380cb0111088616f87a5015635ac7ae82210b660f245e6425d8d7e045416f96a282632e6c5ca8b8d171e36ec5c4411596c62d547058b50819f4f7c05440c381524f7c15940a98566171406680a9022a0fb4981928b018604c412e80cf193e495c6398b6118fe324462a8b990b6613c42fa86a708e609648c489ea819f367c4ce87ad019d088e18181df06f6088c32140c387da4c0c2e28c9f18e6325c63f86bb0b66030c3fd8e0b18aa57f494e8303213d030e63983ed18fe16cc64b86bb26062d84503899d06321d442e287ad0ece45ec9e48389042209848b884372d8e24dc6488959253a2e64bdf887504b2108c16080c3099d09762e285a7127d094e0558d6b044302ac239886e822b02a415985c5019a1eb44ce811504ba08846cf80cf019a0acc2e2899d02620f344f983ed2606094c14341318b8a0fb498182bd0f5a04c41484287972e2e3474f8b8e84a70a1c35283cf0d92096417d859f04a64e0c6248c6d129617d44e042fb850e1b241e78c6918fa31e439d8470857b1b44a8a927f0131088608a83ed0b8a07941f69303050e0f3c110859f2706250c88482bd172a5b1c5c642bd879e167c9c1894322121b2493d8c7118de24ec63542218b8a31a45c78c7b18fa27a43ae86c905be393c5788c790c460882143cb5f16ae3a7c5aa425d819a0acc0548115133a17143d6825d1b3e0a1c067c27103be033c1bd82232b5e269a143c0cd056602a408a828704b90a462e28d9f0c92191c52e89c5057904c62e28d9f07da1dc432486470442271437a80cb01120e1c0989160850f17146cf811507da4c0c4ce8c7516c632746408b9b0d4a096439d859f2696252c4a488ff050e0a4215ed6f70a0217b2148c3cd1926315c2fa86c513810a1e3ac899d0ea217143b882210c461df41bc83070fb508863b891e9133a0fb43a887ad05f608841c3917083cb09c40ef81e484bb17141f6930307da31d464c8b63193a320434b83cf0eb2167c3db894b121609745cd83eb0892324a12ec93b191504561f6899d06321d442e287ad0ece45ec9e4838924aa45c413087f904ba10dc4f98937279208443b3831924aa4c0c26f81150b3e0a1c1e79383100a252c2d9890b18de31b48dc8c6a850f2d54b6481651a21045626f8b8f18f62d5c2128c79022a252c26e411584b20b7c43a890b05820454b5742618ece1d442e28795268214bc12484691b6109761f69303086e31d464c8b631926320429f8697079e167c3db894b1216159a129c59f0b661c8c40283cf16bd089e2cf944908b5086616f86bf0d361cfc3ac94310dd6248c490961f10da0cac10c40a981520acc066825d050e0c7c1f6966102d605944ce85c518e62f645038c7f09e216cc11382910da2113c72286ef0c46094c130846d0d1e264c2cb918711c60f8414a890b06422f942958c90852331fc278875d19361e8c64b96c72dda255c47d8ee91911089e63f8c73133a17143fd829108a20f3492b822718a90a1e0548c9e84bb02a4159825d0c8a325a12ec0cd056602a41438c9f0a5e0972113c473044d)) (q (ReplayFast.packedGroup 6 0x5ce06085e1071e19fc95480a8818302ec1c787250e62101c2ac82890182397419a40c181760e3c3988725080e15741448329029e156429685ed0ff203043ba817f02e60ba42b48dcb11b2474487f81e708c6220c4c384b1042a08b45d3820106ff05340a58e228403000c207820106fe52a2203c38f0bda1fbc3fa80a887d70df473c43e99f4e26da1edc99707c10cd666c90ff0e9503062c0872b018202ec4df94a50b4e373a0ffc67f2c6645dc8cc40c18e560cd406085e11b9d03063958dcf066a1fbc3fa838f0182372c2d3954519b243fc1e340c1866a02ec3f787f5071e1dd4001840f0bf617f43c694710b4e551466c83c7088e11042968a1f051202041ae801705d20ca40608f31011609e41ed83e91c5e38d47548e1d0ad221740ff43e9829638440ba8ebc87b745cc001840f297e00e41108e2f1c6a38b46c680db26bd08868b980030072010c110855710420f3e7868efb2a36368a1e3c7310e4a0f1a1e6ce2f028237621dec049008e377a100c0030072595410080491cd50cd61c787250cfe1cc438e92a90f261e5c12a83bd01de057419a8987078f156405443bd8bda0e3e1c785d107790e3e1e387250e3a1e5c05d8159071e4d048a343ad9af2062c75e438f8e3a0f1c3928797017605643c98255071e0f0c33f86890e6619dc1db834523060f8495e899700424df4184923705f90c268e88308871f160405d83c7075a0f3405885a9071d0f364df85ef0b4e52921c7c71d078e1c943cb879301760f0c33f86890e660edc058834507c2528c00f95db23a102ee001840f0e621e7200fc67f0cee02ec07888fd0536007c91b838e878f1cac2e983c687934d04a514335ab1a0cd4060421d846e08c471d417fa9a208746b2817f1bf90f1e2eb8dce8787170406643bd8e5616046e743ad8e4a1cc4399872b0e3a17542ec89a48757080c29443a98dfa47421d3c2530f910e96b948a0d16b10e865a3973080e301cc0389306872338dc6e88171030a386cb9d8d8287170e2c711813f1bb10e2e09e81491bc109be1ef83e9064a09ba1a7c317090a2a3c51b8deb069d0e1e4c6852486e3374c538419199f2359471381911b650dbe741837085ab113421792f709d50a36378828c82f738340bd82d51fb5081e013820686cf08f411b905a82e738bc70881731af10d5e35996170a3659f2195d1030881025e01292bd012d0c86537816d00610c46229963909d90c1e2d586af2c2d0bee9d683b085df09ac97f406dad822824036417b89c605ec80b42d582ea3f32160cfe52072062484d42bd9aea421483582bf1f3d0ace33e925c8523185c99c4037847600da144c059143d0a1e24982f284df09dc4c7409780de149c38d809684c71eb4b3f42618e321c7c2ae425d89763bf212cc8651129095e14d88fd0f325cc2129c6b10d5e577a111c4bd096e12ec7d84221a49e1e7c2b58049008a3e4a10fc773043d008ea0b802284031164272922f0401071e9c681c6843f04dc9cd9194843b534471341138ed2044a10cc4f72dd659ba109c4590aad080622c8570838f0e445e2419da8ca5cfa0cdc73503c9030e3f280cc8097055c95c40238046033406185c70fd60fd43f386752825008e02580c3004654620cbc445131d058e15183a48267173c06680c307ea1faca9f4115af7631ea089cbc5078e2f62088c4b504c502ae34a88f8813313c45a14023818650bc061804b02c6008c06691f1013204c41dd839528d6460c33e8693032e04ccbe281c70d8e0fb48f491b1017e059410c88e311ce200c423895b022a04442ce80aa82233144b658c52815705943d180ab04023dac6bd8f75033a066c5ea9135036e04440a181130a9e1f72100ca49235a13c4459841318e1071e6308c591b76311a099cc5b179e31ec63e9751026631dcbf286c70e7e23e20cbc0c3019a51ac5238a450fda5ec20b1c5a9018504ce62d84d9189502666338c7516c632042d884f128d6315c524942f1931012e06180cd00960262056d6cb032e31f2025c0c30fea033401182210096078c0f085e3015a0ea41d5819f228e1efc12940ad8f7e47c405691e9275102b62ed81e103c604c451c8059024a00940ef80d107da074203fc07f0b6a16cc66e407f99d216dc683404b8442033406180230f7e1fd43fb91f1026605941d483ab075a0974098804b02c6071c03f95152b42084c4f9821e80ff1efc22b8a250caa06dc10e9629061601fc53a80ac838f030c09887f70fea0c0c22b957d1cee09847f19097031240d20cbd6c72d9631c20b1c6bb07520164a93946713e61f3c4ac8aff14ea2444314404b8046030c066822102621fdc099816504ba1aec1d683a90f7e1eec3fa91f105b6012c28f89f30f9e25644ab8901121623fc0cb825702c6545410f419798c631f46478c7108ee19ba0b1c7bf0fea1fdc0e387808263088c100404b8442008c06187f7019a04cc0b2825d0d760eac1d487bf0f7a1eec3fa91f12f762b1c09882230eaa1f3c4ac89571202242c47f825702c65454abe82591cee371c1378261047a0b6c0cb804b17c600d40a2818928f218ec87b426f84460b6c53682618bae06dc9eb837084af0eac1d480592a4e519c1b8836d0e4e0844b7c96431905058e3fb816504ba5eec11186bb02620b6c12b8a2506f2175c0db81bb02c6129c3c0836d01ea1b9c4fd80ac84bb) (q (ReplayFast.packedGroup 6 0x174c39887250aba1ccc4df83b7019905d6a8a81c8812f1a24009873300de26fc1db806b0bfe025c00b80590b4e024c1948175272257dc496827906ba38dc7898e591cea010c0a5893882eb1a2433b83a528e20a9c06cc5291d9d025e03789bf002607fc8bb801300de26fc00f867f0cee025c37b92db1c6e3b3c0ba8e1a812f004c03789bf03fe025c19485ff272203a4006868900d6007c2fd8653040209e447280d8840319fc33b85a72d4107fe2f686890e660edc00f867f0cee17ec37e83a50ca651c45da82a7078652d41e28eca83cf007c392867f0ff60ff48c54109976a0f12009c06b003e17ec1d485d3040201bc0f3801705d2016404581730692042472e8b9303fe535c17a852d04ae132400983f90ad61fec46888d70dc2492c45783cd0006103c1578241295213b21e6cf051e3e546c6d442f58bf6007ca6b8e5d19b2053c001840f0e4a19fc39885fd0e3a59ec22389b90ff611ac6ce425782e601ac12b82ad003e000c0228da31b2a29fc6c742ad80d6000c01c87ff0aae492c1e74257800600e47878da9008a155a0ffc3490d1219dc15487250e621c744dc94c68213005c39286870d121ccc05281ff26ea04220ffc6890cee005c34380a5029e1ccc0df82ac83cf0ea42e9806f0402079ca9391770bfe17f40f381010062022c00f87250cfe1a2433b81ff0df61fec3f4897f05ea2a720ffc5fd0bf61cc4392855d1cba33642238de9292a549c074800d00d6000c01c86890cee172c1548257298e155c0ff82211c5d079e00f81e7075b0eb48bb41e781d201ac001867f0cee079c1e686fb07d238d47828e192dc636021f4c01f0bf629d21e6c7310e4a1574074800d000600e42fd85fd0b96556412b94951bd21ffc2ab88351c5e37c46b18e1084030ea403789bf0402169c2064201803e08040b9820d0ba6095c1e6801701260f6e66c80bb00d6007c33f8677039a0f6c37d83fb0ff50f6e3988725003e000c01c85fb0ca65f6c87f87f122e615641e38a2b240e38ca1e6c5d30b4e55140e443a9803e17b41d4806f068a0eb41e681b722ed0f3600f83a900de0d141d685ed22ee0f263438689002e070405243ad84a23c0a1a2c3a503cf0d140f343a980de0e3e2d3838e874b007c33f86770bf61bf43298bb5292632521c7c01f0cfe19dc2fd840d0dfa194c5da8c95292608061a28e772945007e2c0801e81831244783401f84024cc4029804f003e0304395897b1bd217546e742018b0202c400f871d0e4a0e3c3958dcf0402178400f4201803e175400f87250e3a1e4c100867f25521a1c00f89b71f4e13340608214871f17843cb437f8006390c3008eca86fb0df412082351cbd0df675382331ce50cd6001840f0bf65ca453942eb80063b3c7928d8314463962141c0030896114c776420d8bfe0a7c1a4820c84ab51c412a401f8b02007a12ac6890cee0aa4001840f074908565158f2083ef000c01c8ebd1c1202fc6b88e431cfa398c22a828300920baa0f3c6890cee3e3c91440bb808638b40738e2080c3000c20792df1d7235c46cc8ed31d69007e38e872500c21e5c6e5801f017603043fa86230e6650cc0f880b10b322b949368adc817702ec0308dcb0e3a1c943cb87f90c321fd400f80c12916079c0308dcb01761c7439287970ff2474430c80b1293e04920f9c003081e389c96f8d71102a3822030c01f017651c40308159018207cc3fa838903cf080c3448733228e079c1db852883e702ec12a8677003e1f0c05d947100c2080c001840f0d0e12a406086890e660edc29492df1d7235c472180bf15de2aa40f98a6283cf080c001840f0d0e19dc25492df1c862bbc55e81f71551018605880610f1a007c05d874b012d02fe713814b1d79025ea388003081e19fc39886890cee528c07880970b4e0a9c05f4061817617bc392871d0f2601841e440d99cb224e473a40618cfe19dc07883a8803f01ac06080030e56007c3fc87ef0176018406c8dcb28e6079c0808e5d1316373c04585d319b243fc2198a2b1e023bcc53d8d7e83cf02ec06c8dcb0b9605cc030801f03ce085423180b100061a1c3f780c10cfe1cc42e9857b099a28ac7808d7f1d4a395411c8a6283cf02ec06c8dcb003e01840f380b084af0fac1be82371c7d079e34486770b960aa43fc94730c32000c207868709521fbc3fa80c10e4a19fc39887330bf617f42e983e1055a04844ca81bf0aba55642668de914562bec5758b1109b23c0206cc0bb003e1fd406c40e992ee0f3206cc345133a0f72030c0bb003e1fbc3fc87f501d202c42e981731b9651cc4df85cb0e4a1c7412b80c100c203620b9c37f0b0e38ba030c7310d0e1c9433f81e72c661564266937d14560f747198ea51d1a0ca403040d99b9601ac0608775000600e49cc8173002e024c66c80d922e643fc406843314563c32074c72b068a549c6e785d3294603a4517406b8006114c22a8efa803f1c9438e87970bde0cd405d95270b52007c0354335a6821c9438e87930cfe19dc37e91d10c321e5c2f780bb228e528c2d4806a861339f470181751c4109561c48552843b0eb47174173843a0faa035c7250e3a1e4c12a8345257a00840ac867707b648741f0937d02e601ac18441738e4a19fc38e8793290a4742060c5810e56373c1c780c10bc208042d4817284031c7439287970f261cc499883e90ab1) (ReplayFast.packedGroup 6 0x19fc2fd86530cee51fc37e87f1058e175ca9786e1017600ec00180390d0e0a0c26688870aea01b42488061118222843cf84150292100474d406d82623c0201dc00d002e17ec2fe8e31008600ec03585eb00da01be2ba974c80db003478b86871e32000c77f84530cfe19dc77884cd080212dc03686e10df613ac16a88bd0c1a492c738924126ea0ac40648da480db003477f84b71e3201b400f8575003a1fea036c0030802007c64a82d50c4e33ca035c00d0bae3c6a01dc003001a3bfc229801f007217eca3f84691d1254bc9838ea3049239c4024803a80c312442764045801a3c6a00bc0b1001b005c2ef8017001a1784998801f00e2014c028804f0bf63c4c6fc95a315023bda00bc5a90cfe0034026868700a6005c26b87310e4a5ebc00f8071009e17ec02285dd1bd2295c5258a4f145a189c41240458cfe0034026868700a6005c26b87310e4a5ebc3f08dab1d6202a44bc4017803e0034038805300a201cc2ff85d30ba236bc00b8bb5008a0cd47928ecf2722062ca5a4045803e003403885d30ba201cc6d78017176a014c02897110669005e998801f00e2014c02785fb14a629e454597e1018d004eb318376801b003428880170cfe00342ee85df003e19dc009947f0dee01140c892da808b177400f947f0bbe19fc33b86f7003e0e4496d4013802e19fc00685dd0bbe19dc9f094430025005e0068511001a177433f8677008a005c2ff93910e660d4400f947f0dee007c0b0806c802f005c0064045801a14442ee801f0cfe1ccc33b8017081a0a6ca3f85ab0dee0e841f040178bba007c2fd867f0cee4f843298bb50e4a14dc16385d10aea3c845f9807e801b16a40064013803e17ec32992da801b0034009804500de067c00b86870d12069c0524045801a17542f087250e62157403780611cba336433f87250fc20112030c00d0bc2004c03780610d121ccc1db80d9010a018600f83ad0689004e33f800d0bc21c942ea87e1002601bc00b809319b2505c022c0a900d5004e00685d50e621c942ae80130cfe17843f086870e661cac33b85fb0bfa1c740378061008a02a40358965099a556494d86f72b7501ae33f87250fc20852030c5a726f50116344867728f60e92009c00d00de17841c7400d80d6166434487330026025c00680610ba601bc02c80f5017e26ec5c98109008a028c91680e92865028e05f89bb002e022c02c801f0cfe1ccc33b85ff022205cca1997930df652d4051411180d602fc4dd8111021101164dd805902220ca439985ff28665e4c02241118d121ccc074c359076214a205fc017003e000c34386890e6617ec0bf83b7014a03a4a6b922d26ea3cc42948eb91ae202fc53140e982fe016400f867f0e6619dc2ff811102e650ccb53979306fa1beca5a80e882231a2439983b702fe51c41ae852903ed03d602c8329002e022c0a7806b003e000c20785fb0bfa1b5410194d728e205cc07a89bb172633640848045014652d499f82fd248211ac8b9837d088e14b4156404582e6000c01c840f043a3a5c1c18d8d1c6a01142af41098006103c75c8d7125be3664acf8ec681eb080c0f8817f03fd03a60018f0514c63602051ce351e0a3c7c3c58da880c317b4006809700de06dc1e4400d812e29dc0098003081e1c9439885fb0bfa03a403085d30aba01bc04280a31cba33642238de9001a2bac57d8b0d0be23ac42088da31b425cac6d3400d80c2174c2fe87310e4a15740378013012e021405185ff020200c404580e9043a042407a922d0bfa17ec39887250aba397466c84471bd2525400682ad03921324afc852881eb17f42fd87310e4a157472e8cd9088e000c207846b1bd203a433f86770df603d4be9873304aa50cc08840f59cba03d42ff85fd020200c4045806b0006103ca38815922be0dcc4c4822d0441042600f85fb0ca61fc405440a381d21a2439983b70a5207ca042c6d5040651c48bb4061812e29dc0098599003e000c33f8677021201bc08f8175245a080403086f7296a09547828d811cae0a142498aa880c3080408f922d1cba007c39980a308c602040428061228e079ca194201823e48b472e801f0e66087417580a3010a451c100943284ab29dc00f8003081e17ec96f837f1d960e4c6624201803e028c23180810392079e12885292bf20c020e4c00d0006103c75c92df1b323ad44b38de482eb047c08087250d121ccc33b85fb0bfe080ca38915302ea080c0f881fe82eb0ef4074800d00d6000c01c821d02ea524c1be880c82eb09e42ff85fd0062022c035801f0bf6194c3708175031738dc0c58d8282eb000c2078eb91ae24b7c9ac411f803e19fc33b85fb0dfa0e943298254821303a404b80130d121ccc0bf83b703e601bc08491770d121ccc1db81f328e20eaa084c01f0cfe1a2433b85fb0dfa0aac3298108812f004c2cc86890e6601bc4df83b7012e174c0ba801700b2024c08f892d06b2131a08fc0170126072402c8733286607c40ff817319b20c240f3811f07b5079e00f85fb0ca643fc3f883c68393005c0498359039905d604b85d300de26fc0098175039245dc07885ff272217ec00f94d70e621c942ae8003081e1a2439985fd04a2578c23581e7088e239466c8377051e55120e4c01300de26fc04b85d302ea16643448677054e07c40e481ff803e17ec56f8ae515ba36b457141c98d12))))) (q (q (q (ReplayFast.packedGroup 6 0x1714b8387490d1a16bc05387b7128644249088b0f16325d1c580410f814e2b6c56c8ad50f222b72053caf916422cac2508b1680f32be45908b2b162e2ac43a0872f256901dea32832080e301e40388c9500ee171c2f680a716362bcc59a94170e762c448969676814f5c64a0b8003192a1cec01180190ea2171c2cc80cd02660fd418c930325d64cb409a87b102ca05b44a5890b2f0e57a476e84ef0a1226641dd834f068607bc10880a71a0e33a4bcf8d32814f4c94113407780f201c464a859902122c6c59a8b370e46043a038c07900ee029c2e38071163e04c4a0b8b1482632ce4063caf708e60fec9ef92eb160e10840b38b3080e3029c03b807900460064a0b80230b8e033409983f506324c0cb4b813502ca31fc0998023019a0fd49818c9b0b8e4bac3a88599018e5e1c1fc807109de142494e8303077658143ec88e309b221c45d596db16d5031e65c8cad199e3b64b9340a780ee16640848b3d0d76505c05f407780f2166403b80a7282e2b6c571873b2daa250c8f680c715d65c9c9ef8ae8818f2b6439d96d51296242c94f80bb93aa43c429980ba814f01dc03c8599014e2c74590873b2daa250c88496cb0b5e5ef2053d41700f201dc2cc80a72f79030657c872315d5029e34b85af0b8a04c4088873b15f24a4c58b407780061a5c03c859900461d4403b81090f56171c06084f70ed659c440e896b24020cfc0b98c7d0e765b544a588b51222316c62584d908de461424d82db014e5eea060c023019a04cc1fa930325d631f439d96d5129622d448580c11946148465740c198b613648d68c3b16e501de01180190b3204242e380c7282e1cecb6a894323da252c488890b00461a5c066813307ea0c6498192eb026a059403b8c4708ee0c142c9859519661c3417840778e765b544a191ed129622d4239849d00ee030209ac3f525d604d2060c73b2daa252c45a80c119b646b45b640c780f2314c08485c70046006403c9417018d029e05382a482e71b6ca88831b037e134a063c023019a04cc1fa831926064bac0638165026b0fcc1d981cd076a5404347826e818f031c63185b118e1030639d96d5129223fc4a589110d2e43c430d8c3b2c1658dc024823109c20302098caf500862cea094c7570c562324bbd411f85da02ee3ab80ba818f4c6c64340c1829a084a03cc0c100f22c6c5798b35018e17b43f78b3701ea043ea0b8b1081eb16cc94987411649031e59a85c50b8e2c0c8e28b3680f3505c03c40c1818e043ca0b85090b32030407a8ae68223470c0218ae8821f031c28480f50213505c05440f58e921eac3b08dfb116e03a6001815925c61e22063c0c701b31fbc064c5c70bd9031e3a4881d00f2166457380c18d762b6c56a890315b101e60548079019902fe58f8af712062c5205dc6b92d9902c61eb8b54814b1d54bb240a3ac1e04d204cc0032881025e35d86c716050216390872880e70f94566407187de3b7a037c5b3013101b6364864a80d704f4094406181720d5a022c28b119d010e2cd91a123fa1c0c239870d2d2a163a002c453000900ee0898ade803f118c3bf4017946e2f82006c23914a9000e087803b001a000c33f8677002e178c00f86f7018201ba01dc017001a178c022401f803e17ec329800d0bc611a46d7400d80760034001840f16ee005c021806100d6529424b406b803e17ec5138a210c4e2872030c04d00a613440068003081e2ddc00f80711e0a36a424882d31425010e01d804d00a61344027800d0e4a1cc40358f171dc6088cbd78a2c807700ec0068a470e3a0efc00f85fb002e175c0368a75003e17ec3298003081e52fc0068b770cfe1a1c4cd8e351e0a010c03984b1099a25b403040738bf617f466b80030922007c2fd8653010901b60068a470bae000c2078b77003e17ec38e83bf0ca619dc3e487310bfa3bfc78b8f1900da124c6be95451b4a151c25d80732f9e0834b814073803e17ec6788cf50c5633ca037c01f00da5b0201dc0170bf617f4037803a80c3000c20794bf1e0a37dc248963a807701cc01d800d0006103c5bb8017003e19fc34386770bf6018471a8e2d1c56124403686f70bae133471984b7194e32943138caa80db007c2fd8393198a5f84665406180e600ec0068003081e2ddc00b867f0d0e1cc433b85fd0e3a010c04b85eb099a15d4b8185830afe02c437087f10df648ac17c82c724820184248806c80c31a1c33f84cd0006103ca5f800d16ee17ec0308f05014a3932030c00300c2230445084150146100477a40b18086007c00180b1092e12444df8f051c1e05dca5a40b18d0e19fc266800d0006103ca5f8b77003e17ec0428f051e020e4c65a8ca90b623302042c01f000617ec04283931dea3c7c2009537117e1052052c6012efa330a051c2c70006103c0518ef32e72489465e40a3803e000c20083112cb2395466384b70c4e0b5204bc04300e600ec00180170bae030433f86770dee000c20794bf001a2ddc00f85fb1e4a3c1c1c98085803e000c2fd849100c2331466588c12fc2228426a8ef480e700ec0068003081e2ddc00b801f007219fc34386770bf651fc32984690dfa02ec37087f12a5e4c1c2eb82c7045a09240398e2d1c66387c229849100c20124460889b0f3e0e2c4b684cd1c56100425b954f0b66328a039c0170bf617f4037801f002e11a49838249045a) (ReplayFast.packedGroup 6 0x464116882f1066261c55288a311b64284845841b0c72497a074d57f03464c0c3674029812a55fc981816e80433f94010901b01f605f4113909b213e177c84990950046051c22c8329023602d441490052496069c7cf8a6b04b900867f2802103423e7c2ea909f212612ec535955509123f942ef819f212a40140a3853505e5008607795552afe0254749909b032a420495180230ea244ec066816f0052008408680e8844f05f42ea909a844b08947d290ad097242aa112c2251f4212dc7d14225897633920efc1df201108863508f84843b008c55d421986aa157210ac7670ff2520a00cc0190bdd084e3b385bc841b2b941e08aba8187030c100420b8af20072101c1bf0bd1080610080a883e306fc2f3410f8be618d448940cb8f52043a03dc7bf0bba0062020c07b0e9a16a402087c501960f4c01140cb80f615d4066407b8b521d3402087c10cea1f8c03d40a588ee01ba04dc0a5162e1d6459d404180821fac03dd42f0b0215d42b2807a80ff0fb4ac3407b95c22b8c5738b33272a2b72020c7eb0bc61d34a1785a90aea01fc011807b04024f141e983a72baa0c0c08a804080ff1fac2d48575040201fc3f585e30bae50bc2d48575004601ec9e28a4d07a6561c33a867b0d5e094c04d84092baa06e4269851506060104be885b316122aac065407f8fd61d342d4857500fe07c41d3802307a601ea0f8c7eb0b5215d4100407f8fd6178c2eb942f0b5216042ba81f100fe08060118a1500f507c62b290510a2a129c5848cb7196a32ec9ca8cb080ff1fac2f185d7285e16a42ba802300f64f1452683d32b0e0fc433a867b03720c0c2698041016201fcbe8413388b211342299095211e422c21e8096819f169c09996f328d6033c5594133a82e04cc3f8942f171e2e6c5c881f1173104ce0998b992b1a09ea099c1330ce62e3c5cd8b9103e307c45c641338f5e1fec0998ab283e307c455941ff80462aca0fbd417019907ce3ab8e4e83e31d0450141ed84da09a20f3c0db0972158a0efc5390a6a42aa0e6c5d1037d01e635680788393171449b41bf8b5200620cec4c315bd000e001828c8323000c131404b8006012a0bfc003257105d600186f282e7000c6e1416d80060a820b3c0031991041600181048223000c4c1410f80061732081c003275d03d6001954081d3000c4d940d9800650da064c003134d031e00193fc8183000c28540bf80060c7205dc00306a5029e00185508133000c3c3409780064efa042c0030a8901e6001914e8077000c39b40198b4e000c01d87ab0032146c283851900f216fc3b5817506c6480203cc03b0322166403c80c90ba61fc40428b1f162a2ce40638b34810b2b6456d8ae315aa1cec3f8929f2f4244b44a5890b27be02ec581407981b200ea038c7cf24221d74587403ba82e00ec0c8859915ce0304572403ba82e0644572819115ce00ec2f687f916662b5456d8043013100ee00180190322146401d85070b5e174c038857d0ece4d0493b87970b7a1cdc1ee81ed071a119c087852905fa564a038c5af15ce103c2cc85c5012d00ee00180190a32141c0c8859900f201c401d85ed270203a404280bf0d92029a042c08501d3000c0df8a2b0ff61b448d887db087a040a01dc0030a32141c2cc85af0ba64e0401d8ae4814f4df4559403b837e0294053803b12aa1f4c3e783e30d922acc1388d210769029e05280a7007625548fe4097812e2bb458d8b0b15fa05ccba04097812e03a4331869725c22c42074d1c302222c0a04cc0f5162101e600c85190a0e06442cc816500f20264a0b80e9010a2b92074cb17167a2be45908e131675029e58d8c95166a1c8c588403b900246fc01d80a70e764a9a03cc0190a3606442cc85af0ba617142e081bd00e205fc0b3840f02ca07240b6819d00f209ac35694f12912082c12586fe80f301e40748b1f162a5d1c58340e98b0a03a20bfc1bd02ce05fa0e4c1bf012e029405f87cf22ea25645768b1b119a2bf203cc0791679059e1dd8166837f2c5c59e8af916424a7c59d416795ca2b9c56d8ad515b2059c57141978cfa1a1437b41918212006428380230317171cbc3417fa60618cc442819d23dd05d697585c9043105ce8c0849882cf1cec33241358b8202a2038c0030032146428394408033006403887f101910066a0b801882632b6c8e28ad6803304245728071003217b43fc81090b322b9c060cae315b61c8c56c4085818228ac042813081832ccc0528ae30e76029c88792a71286442490887cf0cd21b2455991f32bca0dec0ef81651326164c1128b1880331704084801915c9021639d8085086a255440092a7014f030457640198b3201c408485d3003216bc2e28ae72e0e04c439d8085014e1ec2098caf5163a471458240e9ae0e1edc4a191ed221200ec21a8084814f464c21a408595fa2bec94f8ae880772bd458e9219162500663a4857d003213dc3b294ff250603a411f401980321d2434685af00762cf49438af7163e2ca45988b1515a613c4239869f0d82163c47188032dfe203c55c8d21155d00ee00c87490d1a16bcb83810f15ba14a4ae787411a424d0401d8ab30eb601cc99a4019800615f43a4801909ee1d94a7f943f2505006657285c5014e0eec00c858504d60bec39a8085064e4af43ce40198e921a3418b801905f619f4342868f04ea09dc91b8196814f)) (q (ReplayFast.packedGroup 6 0x60c2298417052213b431b90a081330084043903902d2424c91a8849249603942f58005200a3bf40af408780ca42542ba8065212a176484f9093000a4014010909b033e406c2c580871fca05f407d81a71f3e29ac04884bb1db62352043c0212136019484a85d9213e0014802819f2036162c84981551d264f6c0d380571f3e29ac1008091097623540ba910510420d841b5813306e225f43cf4065804200148028065033e021c84f809327b608045994093800a04dc8024087800a40140d58065804215942f74021804242542ba8021212a177c2e89093000a40142888fe500ca3e7c0d9829920720394173901a80cb40e484f8005200a019480d81b527b62ccc041c0cd0152513c0114065828605c46b94021800a40140278e930aca06fc2ea9093213e11640328533033e423c80d80210a3a01640d383170a36142402b8f9f14d6422c01d810309763bf401c836b20f620841b895a480430014802819f2036424c22c909f1fca051c07d80831ebe069c7cf8a6b09763bf4410882d00420462041c035000a40140cf901b213e424c0a880df02f2078c0d380571f3e12ec77e83691042422c3cf822d154901960029005009e15940df819f20360014802804f0aca06fc84984590baa427c0d38f9f14d612ec04888d51042493c0328fe5028e15aa032c005200a013c2b281bf2126116474981a71f3e406c2ea909f0976024453588d51042493c28e80590a1215ac18b814d00760d8483d4005a126019484a845901063e7c0028207037e014c8478539116227da032c065000a14441034083809a019400282070a2206fa032c0052072039409e8fe500ca141419740659fca019484a8005040e020c2d395448107001410385d1213e40e4072813d1f3e12ec0418dc103ad020e00282070ba2020c2969039024e061c8408d9b0199020e002903901ca04f448e88351e2901967f2800520720394103856508b217b4032901b037606fc7cf805302dd01967f280f901ca05c4a7b4005a126026480d80fd000a17542ef909f212a14d49d840058132426c03290950bca020c7f28005212611641134005a12611640a0901b0a5a14e484780871ebe037c0c0808f092a02bc409881b2496231c11f84e509da422c2588bf9000a0ffcad390a0810f14e4847901b01de06bc7cf8a6b010e1224248809e810f14e4847853b0a5a11640a08157008e254c25886792116021c4c390a1006e41640498241046a41ec835834722d9024e0238141006e00e422c95b900d2203446088a70ef213b4418841a810f021c116843f07fe2a0a032c0831fca055c84d8099203603f484985d9213e162c0ca8f5f01de04348478461136a04ac032852d0326024caa24193a136406c2c58f9f14d616ec42187cb0401024e230915701261454104412b81de424c25884bb1f3e024caa2951522aa06b41338e0522de4a44abc406581fa16e447888f3107222bc411812b00ca017477e84e51f3e1224aa2410d81fa113425b853d0b7223c44798839115e079c0958f9f00ba5594aa240838132406c84d817d027603f48498119105220bc9258819032642542f2845924c214b429c908f047e422c248827d1ebe03bc0d78a6b0106043211fd4f50cf23e7c53584b11df9064e09d8099203603f40be8119106623bc84985d9213e4ee42d1853d09121244847809f813e422a04cd093047e422c0d08f9f14d6092404c81931fca069484f85e50e72423c2ba86788327092411f819321150266124823f211602647f281938a2a49d204cc2492136424c0d08f9f047e422c749813b01f2064c7af9555093e128c0d284d3099e1794342845f080615d404c4249847e422c84985d50bbe146c84f90951fca090e29a84591b91064e0c993672ae508fe11f81a5213d08fe849823f08a606847cf8a6b0976550a11fc489092655547af4227858a406a103d03900d640e40b4909301ca25420dcc84903b1065606f8181011e125489880ae80d7406c004c1b9032a01ac0b4909b040e06dc0de81bb200a424c7cf813d246a212c921882b0d0200247af8fe50a2a1b3ca93833b261a0ec45fd972c840f074c2f541b983a617ba0cac32900d605a40ca9085037240141ae81b320d63e7c16781d5857e2aca0dcc06b0aa606e20cac06b0652154c7f2816906b24014542832900d60d648028553032906e67f2816929bd0656a708fe480d701ac83d814902d2074c0dc81b5037a3e7c802909f01ae358442485e90aea0fec16b8177896228aa035c1d300d606dc2f5406b82d205dc55d907b029240149bc8fe522c20db4a018771032a0d2482c941900d621fc13c884d03aa4594069957d1ebd065684082d92dfa090c4e596ad0a5234843298a75214105de0b4832902ee4204a8b8db915ca57140c7c3c1159905de194816902ee3f940c781b7213e04dc9ed8b32831f05a4a6f900482ef05a4a2f8059212a4014440941723ba0db4a338ad916662b9c1088adf0a725efa0b4c1d30582426c0bb901b031e4204a93907b00460d245328329031a3d7c0b48f9f01ae41ec0a48e4682d35fcca8a80230366416413c832900d640120afc1c11f3d020e849808302a2057c0ab815d027203bc0b4416fa11e29a45674169a12a3f9422c8a6b20f640140b7905914fa12bc0b48329210244fc14f820682df03e41ba83332b2d043609d80f909ce) (q (ReplayFast.packedGroup 6 0x3a541ae8e61042e218442a805906520d1c0894015821e378c09f8e95027636f409c8d5b002a39841af8174802b04fc74a805b00aa018c09c85f90bee17d42f9821710c2218c4338855104220f402e8d9701d606bc0d08ec51c0e03f400a812f0116023c29e8d6f1d664ea44da8279049a08bc720405d90aa04fc74a813b1b7a018c2fc85f300ba02440468e071ade5ccc89e8329022707f4720405d80ba016c02a85f90bee548400a8ead01fa068c703410f80ba018c2fc85f5033e06a40d38e071d5a365c048810f1cc2085c1409520821f04e46ad835d06d63a540a281751b7902fe5a3830a815f1d9427b8337017e0162055c11315c101b60558ae700da04c457240ab95ae02ac10585c70e921d8445b87ef0bca066497d9333035a0d645338a1f015d02ae2e3884115ae01b4055848915ca2b8c4748c3a815702aca1c8ade81572b341048ae30cae2b72036c06d02a21faca8c406d84422b8c0a8822115ae21042d482230f461d34bd1846f0d7a1a6456e806d154e1cf431a810f04fe02aa111c2012a3105463a685a902570eec1108ad708de2104571806d02a2088c3f5812b128a2b7c1cf8ad884470eec2e3806c82a3210456b8221077601b456d85af0b622b643f5894480db2b9c03685b515b501b65718ae70eaa11bc34c843502a2256403689112e12188c31593c715bd01b60898ab31c0201b456642218b521d1c3fa84890b02031c2f781570e8e1f14110934104c908861e99147033508261fc8ab2840f06642f74203960e5e7c59842018fd62b9a03bc94100ed06f60de8a2a83e32b5c2158ade83db103c888419ba85e03dc8f383ed064a0f4c011874d1dba2b9a07bd1e726fa066c07b802307aa044c3a680d91d02063c3b88aa70d362b6c56c8ae315be5b1c8d3960a833703dc0b3c02315c103de1e991e6818f14943f68522816713c42d982c280e702cc2e08072816701cc2d785ab137a56342448167018e008c04d86bb0f9e255cb9a80b3159a1aec3e78955237e25643d180f715862afc5628ac108ee1cf4b5484f1073a165a07bc97312de2b6c0f68adc81672b2458e8b2716262b4427885c280e701cc02081c880e750ec4de802307aa0eec4de958d0912059c063807307c602cc3ea856f163a16d458240b387c6080c1fb8ab280e751ac4de958d0912031c2f1807314561dcc493813703c2078c0cd40738bc61eec1ea85ab137a56342448167018e1b840598073156607840f893c7067243dc07b90f52b1a4f1c24487af06724004a6f85a5202623ac0cf882d2b5a40920f8c3d500e62acc9f2821f12be194a07bc4890dc21ebc3d48059009604943b884c101ee169432988eb067220e487390f52786404a059c4890dc209e43d787a92196433c86680b31fde012c3b8865306724342059c1470b4a23ac476882d103256b408c80b3203e03dcb158f6c82cf2b9c2d68022818f07c423e87a9018e1ac4ac689bd060e02e4a1d83bb07aa059c36b820100462acc03982030ade4754597420392aa2224566848f157508064de81f580462b9a0f8c1f1137a2f220f8c32900462b520f6c73d0c6a1a543aa895912ae240448888ff0b86502430297090c5250f46df84f108aa07d415a41e78e321c840f241db870a081416c41d58ba617842ee81c8814f1d4443c403d807a029a0e6c03d0399072e01e8202803300f400c41c9807a07c203dc03d00f506fe01e81ec837b00f40e44199807a06fa03bc03d00ed065601e8386832700f46db418f807a38a20c3c03d131d044601e8110830700f44e44179807a557a0b8c03d0f9905be01e8650814300f40504169807a26ba064c03d0191057e01e9512826b00f46ed4109807a264a044c03d1321014e01e898c806300f40184051807a0222027c2ef27d101361fc975b0fd64f7c5188c6518be2e2c026941703b5013601194172bd2590462d801d07762d4c2cf82df1b12394c311874b18c500f6028803d0fd6013a01ec03d282e278201ec04d00a60424267803d13b1013e4ba802300a201340298109099e505c0ed83d32a3100f6507803d235e256445d804d00a6013c08485b7044225d4011875100a2133ca0b81db026a0f4c7dd95bd0a720b344e84135808201464ba8023282e0144054410992ea04d40118109078606f4ac385d3289d04d6a0b8975004604241e185c70402174c9b741098b8e04d201ec9f9007a057c3d7810912e9057ea178a0682a31aec376405180a2013c3b683fb1c2d04ce1118fbe82571fac97d411b947e072a089ca431565037e0898ae50226063c06f410d8ede00ea06fc113157502be15193d90f25029e2ea81cc813f12ec7d4409988e601ba049c0a723b5021e1a080c080d71c645564065827a4c22010c4630522185c0cc40098232046c1948022800b0014802802100ca002403590950296053481c907b06b24214049835d034e47748358f9f059e08040ea406b80ca01ac81c814920f6001480281431fca3a4c07a406b8012406c032805d0042426c00290050bb2424c84f858b034e3e7c2dd84bb1dfa1f2c41388990b7214b41008ada801300148028021033e002481c40658042021c81c806b0042021c81c816900ca425484d8005200a424c2f580e5246a152c424884b109e492c44f88af013212c40e181c1210a3e7c53494f32a9a19e415882bf005e0ffc845906b0922) (ReplayFast.packedGroup 6 0x4802000c0151b7a00040038ec08003000475d800d0a1a3aba003c0071bc603e40088e251d6e0394a7c401580023aec00685151d5d004600f8001804e389475b800d1d5e01246de851b004e389475b80491b7a055c22c80071bc600547608055000203f470397330652004400b856a802311640068eaf000e378c023801511a2234c46b88a9248622bc0088eb308be016c0af8aa51ade034c07980eb092a481473d8d9709da0b94b43405b91b2216c46d80071bc6011c00a85f90be608b403481fd01ce39041258e7a80ab3adc22c80071bc627dc0138e25000e378c00bc535002d01260068eaf000e378c023803501f2016c76280550a5a14e40248eb31b2e19e406d84b100ba02440d28e0680bb17e42fb92b080ab001c6f1845900a9016e00382431bc5015648e883f002a5572024c00d1d5e001c6f1852d0a7253d475940279d6e074c2b281c908b2003475780071bc6009c29685391d66171433c4027800e378c00a812c802317dc2fa85390861003675b800d0bee17cc5fb400d80c60034712889d106a229442d80071bc60044069805d0091004602a8dbd0072229c0138ebb000e378c02380151ab601a40088e7b047a08c411b8e951cc239043b7835f020900460038de3008e0054453803900d208b40138ebb00aa36f40ad800d1c4a227441a88a91d6e00446cb80ed136a3acc1ad8ec5037601260328e068023009c75d80551b7a056c0068e251142205c44e88a900720124759801101e235bc04695530a22063476040498bee17d40244055913a20d400394e11bc5012625c842e804f003471288a71066001c6f18565004e36f407c8b7903120152013c5f5000e378c44e88a900be3acc01c88a7001a38940138e07106a492c45288f510b6011c00a804900fa056474a805b1d9201740348239046608f47208e611cf607a414882b10592365c4b4800b0189017e29c8d6c80bb17e42f9805f01c6037473d8d6f2afa0a5c13c81fb1c81012644e800d004e381c44f88d3081e01246b7805d012a15940038de3002a2964ac580532a5215ac13a853505f63b1202ec565033101260068e250aca227c4258015009201560cc8ec0809303740c681d6804f20d40038de3002a4c22006c0630019004645388a5000e378c02380150bea11844da822d00d2039c73d8245049639840088e40801b003400fc0551d75003600680179d8a176c766400d913e234c0038de3002a14d42b54007802a0034730801702a60d64756801f1d5e009c6de8007045a08d41188ec91cf604d407980ed01e238946cb8d6f030a0afc1394007804e36f401a800d1cc201240038ebb002a17e42fa821710ce3adc22c880901ca036c71281a71b2d009e00f8eaf002e0d841aa8d5b0181007e00b83591d5a054c0068e61000e3aec2fc85f70bea17cc22a801f046a08c47648e7b0832229444e88671152086c15f8d970fbe118c75984310a66070476240179d2a003473082330bf217d410b88611056001c75d8869121e016c764805d1b7a285c42a80871c8252240178027002a17cc0118b230232005c07d8066810f17e42f9833303f901760038ebb1d2a17e42fa800d1cc208cc10b8869121e016c7648d5b01fe053c00f8eaf024a119c16c8087049e1d9cab0401f8bf217d40068e61042e218444f80071d7617dc2f9893c801b001c75d8d5b0bee17d42f9835d06ca0dac74a800d01823abc22a8419114a227444f88f51152212c02d8ec900ba1dbc01d84f70a12007c7608eb3086214cc76281ab036e07047128e071b2e035c32c405d86ba00340a780ff05b20492006c35d1d2a001c75d8dbd142e003443e890d00b63b24b8082d11c81016e2fa85f30ef2090422e863e801b36f474a85f310562154006916d1c8101562f18ecc800f01546de8d5b0bf217d402d8e25000e144c286850302063b0474a8a170312017454683331c82022c10b808f1cc25c04764408b8312217c0dc4067836a381a003c0071d5d01766ad823304723984720836506d60432003c05d00b6389400a85f70be6008c00380670832227c42592351d6d001e02e802300b6389402a8dbd006a00542fb85f300c6106444f88a710664f8c5bc8e07000e06cc40380d71b2d018e2298eb680bb016c71280551b7a00546ad85f90bee17d42f983290ea2285c1ae81031cc214047608189023a20a4417885f1146085c033841880b701546de80151ab6016c3a88a17062e0d741b08103033e3adc73080970a02069c703804900ba3abc7608d9701f605f422980db29a5016e02a8dbd002a356c2fc85f301163b240b88e7b021e229c02d8eaf0a26140c03181031c820d9c74a833303fa5d7c8a2410f80aa043c6de408b811601546de808f1d5e016c453810f9066043c0cf8e06821f005407d811902fa177c760408f9ab617e42fa85130a06040c74a8241042e39841b2836b0075022e02a8dbd002a2184415889f00b63abc2868ec1033e381c07d95aa80c711940b89489041e093c01781eb02f2121ca10405d846208d473d81711d91016e2fb85f317ee3ada02ac05b00aa3a540aa8d5b0466017202dc05902aa356c2fc85f500b6217c10b805d9cc20dac0ba405b80aa0ca474a80152ff501566ad80f4802b356c00a8e250286052c0a4813d1b7a3aec74a80f51bc5005603185f90bea17cc00a8ebb028e05040a68dbd1bc6)))) (q (q (ReplayFast.packedGroup 6 0x1fbc10e802325d657a41dd8adf15c22b94571862b0eae1d0c2628d4480430084804900b0a66401a00bc5c707f201641f785c700ba073c0e483ef26061fac2e383190ea21eacb3d876d2bd2005c342805f0cb60d740f78edc80bf1db41a1822b247901763f887eb07de1fbc02c85c703aa179c9819515060605943d5876d2cf6062ca0b801727aa13bc281801d192a017422b929d022a2ad468d405d860602ac3208af280b30c641f783b90d0a01d2022c10b008a2c1c2cd8ae880af02ac4c08d1a8023004408d404595da01b458d403b80760acc1f69162807701141038511008a081c2f591e70632015c17d83190f5a1d4404281010d1e09dc13a8e15032e00c404084f900b200ec30a85c50889011618c804507da0eca022c31906a20174022916280bb0c648ac87510f5a081c05d805d0a0217aa02ec3af05f5016e15d8f95056e3e6a02cc1210a2a061a02bc25113c900b62d4802c80670f740194055859e0af4559404b8096520a029c735043101465768af915d20294579404f8672523c64a404b80960574027816f0425013e0f1804b8ff2081a00cc7f90b320d3400c8215009616043a487f901e605743b38192809708542c087490b321fe42be8247009e01443c280c7130a012a028c7f90dfd013e2c08599151101264748ae48033160400c40478eaa029cb6540398eba13c497a89430f6e197c33192e0806f1d4474786b30ea24bf401b826d037e04840ca40378d664bf415382ab040a02dc05c805302d100d60578a1e80670834004402dadfa0f4c01680cb019900b63a78ad5005a5bf43a8812b278a1f043548293005500b63a887c10d522b82015c30301560012014c7672682005c4d04027a0e2420c15c8faa804b02c46374021824e077a00fc0a10695005e0ad8174802b11fca084011864600ac083836e801f1aec1d1400d91ee3ba2003c5bf000d002e2348a3280130024005900d001a29f47f64009801640340068fed01f204ec004400da17a0044006800b201a005480e801701a603cc07580ef000a3ea47b3800f217e050422c801f096212e485c8679216e008441b883b2486208c0e294d905ba53ca010c015203a003c85f800b201a0504984401f801613a48064017802e003e00685df0bb243148638015203a162c005900d01fa004428a90b708a61244061800e802f007c85f84590016403400a901d007a005a00fd0bf08b2002c8068141002a40740068157008e431400f8f670066060424a80e12aa2205c40d924f0f3e231c11684ed00a215ac2b985390c7a42e423190c8803f00342f281570016007c3a887490362079a00fc011001a179485f8459002a40740ab8ed1003e04940bf802d004a01ac05e841f001640342e282c5087e560200fc011001a1794862800b201a42fc0a08015203a011c194801f019a17140d78ad91f5214e406d90b9234a19e4ad390b72192124401b905d068e428cb5282411781007e0518319009e0eda00ac00d034a005486290c702020034b9981a3034249d47d48515216e114c30f80291ecd0056005900d001a144485f81410a3642dc2ea81a10b4e431c7368fa92aaa00847b34011801a002c806852d002242dc2ba90bf02820054b99875125ca007c7b390bd01c217540d08287013e431a010c0d509760a1a00fc0e92e65005600890b70aea42fc22a800b201a407400a8017816a431a00ac011216e15d485f84550029004628a80110a361792008d0bf00220056296800d0016403416281a52039004622c90bc801b00340e690bd218a17bc28a90b7092215d42bf904500220034005900d027a00541ff84012172171421f401588a6105444f884b03b9003600f81ca8017005c0108015208a003400881d900163fb400fc5110bd5002e425882b1092492c010801f002a4114a7b93e30016407446a81b31f5100860108015001a37bc0da93db0105008600a800d0aea072a00fc00d218e007c0d98fa9097642f200fc01f1fda407407d801502f6411466690bc803f005c28b85110f8a0034863857527b602a40bb4017802a00340e54015826e067c00a800d218e069c0d48017203a3fb407d90bf028e3ea485e80db09763bf4410882d003e008c08c401f86524cac0668116802f06a485a81a71f52067c00690c71da203fc9ed91e7002e4314a31850902e60dac83782bf019a06f45594017a3ce40742c580cd15b5005600690c70bbe42f48628575033e40740d380c31f5227c42dd400d8356411400b8ed1002a06dc1ac901d216a007c0e08fa9001a050c07a8fec801b0e6415f800c803f411400a81b7203a0d6485a801f002e42fc0a581d71092492c0e08fa90122548400640158382009c85c8015217e411485181490b82007c00b8fa9038606dc85a901d03ae0e6442682b1057e21fc83783810042432200ad0452146052401390b90b82007c00b81b7002a40740eb8849109a492c0e080571f52024477e84b10546070c85a952120de42f430b887b2191009e01381b7203a00d47f680fb208a007c00b94f6806b06dc80e8155002e3b440e08fa9006a0d840ba4035a08a428c0a48a93097242f2013d045003e005c85f814b036e070480e81d71f52212492595232179007e06b81c11f51005e00b8059036e070c99583c2802f06dc0bd4015806a00e47f68515216d004607290bc801b0d7483740078ed6) (q (ReplayFast.packedGroup 6 0x2b9c3e7895510023514017401380060014108826b236205ac0b2918707765d8401183ed282e0874ae882290026005400d86b700b6007c010807115cd00864ac8955121620046a2804e803f31c401d8b49162d006e1358111267a06ecaa2806f0016006a00ac041059601b408880511891004e0b5919b0dbe042414e8190800b5d84a0b801c80075d84a0b801d23d209ac8d8816b063e07bc018976100460fb48c387ad072a0054002804d00c6019401c80132e76012c068801f006e000c044840516122b5200fd07521a60afc7e0401380c601bc8aa8020800b002c83a90d320ce004c00282b70091004e005802300361dc4009923c80370ce419e90fc802b0c7c13581ef2ec2008c1f691b123d2505c8c38279036e06ec287836d0e321dc468c80150016017c02a973b0672006a00ad7611a32549c73b816b006209ac3d6804d00ca111401e801502c2065200ac2a9002a02f2007c023001e014c011802d159a000400f82890066075419b401f80462b9c0168047159a000410e8ae3026e5afc9ce8ab32c5e346400f402d804617040004027804e00b2028c6e100a1006600c802c80571b84015406fad6200b2035c079005901a6123802c8007000c0164067830600b2032c0c90059018eb77802c80c3267c016405f8dc24b1a02ec7f90059016e369802c80b31b4401640578d9a00b2026c6ad0059012e17f802c80830bdc016403f8e7614c201cd30303fd00de2f0807a802b13e400a402d95c20096029804080230f2c10e400f8aea0002005c6e10021000656c8053159a00bc57380011566002c1988aa68017014c2968b3315b600045598acd005e014c573875d13da25544448777100246fc4ac890112ae09e4364825f12de25cc3d384f124322b5456e85f30d3a1d049828919123624bc2cc847b08f22b5c18a83130ffa5eb4429840f0c06182411d81f88003014c573875d005e14b456687a715b62ccc278800b15c25b1c34b804312ae255456a880121d62aec0008add0be61d0448b9305125e0eec2cc83970736029c6da81db15c62b5c2c092af2f5a1d2c091806102690006029800b15b62b9c57096c712aa200444489590d7614b4599802f159a00b401f8aa7007200042c684ca8017014c2968b3315b62b9c0178acd001600b4553825b0d4a003c571872321c6003436395fd15ad003e029852d16662b6c573802f048e009456a876324322b7c00788e280170bdc13386d300a614b45998adb15ce00bc0058039001a57f4b978ad707ee188c85889c315bd002e017805315ce2b6c17b82670da613c42968b330eba2b341dd804d267e2b743a0929325f22b542cc803701725cbc2c1800b1f5d001e0038ae6804b1fe42c0804a80130094022800880a7001c8ee4041a82e0102024c8c304b20f9a006c00d009100ce0068032809f0034101404d801a0832023c00d01bd01160068db8808300340544011801a004201fc00d07bd00ee0068b14805f0034572402d801a14a2013d3032c1e0f440d1803a804b00341f0400f8bea1b044e0400d801a460c3589519001e0f6400685a9008249d40cd400f805a0036007800703ea009c06c800f001a008c56c400d801e011c3fb81d5004e03dc0b280250d765cd400787f524f62564480809900de11dc10e800d18a62d7c63188ad03da321a006c0250f4613c435d927b12ae1d74006800f00462b72013c027001e008c5664027804e003c01281d5000e1fd401f81f5005e0114023c02315b501163aa8023043a505c56a830f0e7e158456c806d156602cc0ce403f87762f0c0e3402f80462b8a013c00f004a075400386af00e60f648834017abfa033a007c02f004a009c0ea807f000e26f43fa8ae315b62a9ca0b801715b202b44ac890112222b7434d80470aee27f400787bd081e59d456a402f83aa01fc0fb4027a82e075403f80cd040100963fb8ae103ee1fdc0b381d500fd00760118b32802f033459940118ff6001e0038011019a1fac5728007002203341fd87ef0fe200fc9ef8ad903e22b8c56f897312de2b342e380170eda5dfc55980250d2e5ba4094801d0e76241c17182e109b64b5c08f880121d6273a008c76d2efe171c90983fb007e4f7c00387ab026e00442f181e30ab6087c130805301260dbc04e973f03a1004609b801123c500963f885c727be005cb3d86830eda5dfc90983fb0fde00fc00381d5192a5c6c6468b9518261cec01180cd0bea062c09b91cb09fe13f4628811b0656178c2ad401d8e761a5c2e3967b0d6e0fec31586e9124624848c788ff1002590c596963721d608441bc8a8f0439001e1f7803f0b8e001c1bc8d490eda18743f5941707f258240cf89cb2bd21eac01283d100465c6c00e81c8804b0de432d816d0391008602d8026802f2b5c0268c60800f0fbc00b87ef03c2078c010819f000e1db418f81e4800f005c01081a1033e059400381e30fe21fac9ef83ef0bb64bac0ea87ef26060c6405f8d6900b21db48f0836f282e4f5401784470ca60094055804f0089009632993df00ae32540128a750089016636e91968043005c2ed9608800f005c2ed9609002e1fc49ef83ef0bb64bac2f181d5033e0684b998751000e058c01095272bd1009694e8025022a384c68d4045a13235440224057809a04cc02b8aa11aa10086010822519ba013457d4017802e0fbc2e387f10fd6) (ReplayFast.packedGroup 4 0x1e0298ae6800b505c00083ed001e002c1dd802f282e0004029800515b22b9c009802b0012594c0b28adb2dda250c0034013a82e2b64000805315ce1d74007800b077600bc9818abb0e862ccc2b6400fa82e0c7c000400ba82e0004002930d257600aa003c91715b900160ea800b000a505c00083190ea20e243b383ed1bce16040c781b7091a179a002c0051576001c0178d4512864424a0b8adb2d8e2b62002c005000e004c0174005801e00140ea85c10069004e0098ad90eba003c022826b0d761e8c1dd80530f5a2aec00e8adb0f9e010c278895712aa2b548df86b3229a2b7456b855508ee0c349b0401395762b643ae80530e861aec56f801d15b61f3c0598959065a2404b2d8adc800b003c001800b0011000e029826b236205948c383bb2ec2008c1f6941700060a540028ab321622b9c0178ae315be00fc56c8adb005e09ac8c383bb07da10e40f98ad500c2018a002d7610046026c009800515b1004ebb0801c800b2b9c364801f0cc600bc01f870080075d840119417013609ac8d88165230e0eec1f6821d0006084400280130072006c56c80210d7e0052010c06b08da2b9c00fc6c90f9e25548df801e8037026c35b801b00b2015c56c8ae70f9e25644aa890b237e2004027803f0f66198c00fd45915b5006e35b809b002b))) (q (ReplayFast.packedGroup 2 0x2aec3a180192f22001a001d4170002000c553400980161a94a0b8001000e0fb45718ad915b61c8c2cc800d00120eec8c38077083a2fea005c005282e000400c806900ba09e43d6800b15b22b6c56a921907da200c56e8029129a00444b8400ba82e27c40034009800e1f2ca0b8b332d66438c00b86c715ad) (q (ReplayFast.packedGroup 1 0x64553802715761d0c006800f00162bb4b698afc801f505c0038b0b1892471457d400d80ba17142c4806680170014a0b80010012000c02e8aa7004e) (ReplayFast.packedGroup 0 0x25005e505c0008007000a0024001805d00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36325 : (runProg 6 (evenMask 217) (s36325,get4 s36325 0) p36325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h109 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36325 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7170,(R u1 Z5 1)⟩,⟨Z891,(R (R Z4461 u32 32) u96 96),Z891,Z891⟩,⟨(R u1 Z1663 1),Z5414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6242,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z170 68),Z3585,(R Z7651 u64 64),(R u68 Z170 68)⟩,⟨Z1087,(R Z4686 u114 114),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6466,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3780,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),(R Z4854 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2163 106),Z5751,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2911 u104 104),(R Z6662 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z661,(R (R Z4028 u78 78) u114 114),Z661,Z661⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5202 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6022,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3077 u64 64),Z6899,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z7392,(R u65 Z25 65)⟩,⟨(R u91 Z952 91),Z4496,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1761 u114 114),Z5538,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3635,(R Z7687 u64 64),(R u65 Z218 65)⟩,⟨Z1120,Z4726,Z1120,Z1120⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R u53 Z2760 53),Z6514,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3827,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4882 u78 78) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2183 106),Z5811,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2934 121),(R Z6706 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4201 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1470,Z5257,Z1470,Z1470⟩,⟨Z2368,(R Z6078 u104 104),Z2368,Z2368⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6985,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3441,Z7450,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z4551,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2691,Z6361,Z2691,Z2691⟩⟩,⟨⟨(R Z280 u78 78),Z3691,Z7763,(R Z280 u78 78)⟩,⟨Z1152,(R Z4790 u78 78),Z1152,Z1152⟩,⟨Z2000,(R Z5683 u109 109),Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6553,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,Z5072,Z1322,Z1322⟩,⟨Z2212,(R Z5854 u114 114),Z2212,Z2212⟩,⟨(R u57 Z2951 57),(R Z6778 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4294,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1507,Z5303,Z1507,Z1507⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6138,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3205,(R Z7035 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3500,(R Z7538 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),Z4620,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1853 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6409,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3737,(R (R Z7822 u64 64) u104 104),(R u4 Z347 4)⟩,⟨Z1189,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1189,Z1189⟩,⟨Z2046,Z5723,Z2046,Z2046⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z592 68),(R Z3950 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1377 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨(R u121 Z3026 121),(R Z6842 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z4436 u32 32) u96 96),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5368,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2496 112),Z6190,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3258,Z7114,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7243,(R u1 Z11 1)⟩,⟨(R Z913 u114 114),(R (R Z4465 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1698 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6254,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3591,Z7663,(R u68 Z174 68)⟩,⟨Z1100,Z4695,Z1100,Z1100⟩,⟨Z1924,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6478,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3787,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R Z4858 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2169 106),(R Z5793 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2918 57),(R (R Z6672 u64 64) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z665,(R Z4042 u78 78),Z665,Z665⟩,⟨(R u91 Z1424 91),(R (R Z5235 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2287 112),Z6034,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3093,Z6934,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z7409,(R u65 Z30 65)⟩,⟨(R u91 Z961 91),Z4506,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1779,(R Z5551 u109 109),Z1779,Z1779⟩,⟨Z2670,Z6318,Z2670,Z2670⟩⟩,⟨⟨Z243,Z3642,Z7713,Z243⟩,⟨Z1125,(R Z4756 u78 78),Z1125,Z1125⟩,⟨(R Z1973 u104 104),Z5659,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2781 117),(R Z6530 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3832,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1288,(R (R Z4892 u78 78) u114 114),Z1288,Z1288⟩,⟨(R u106 Z2187 106),Z5815,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2938 121),(R Z6725 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4217,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1476,Z5265,Z1476,Z1476⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6094,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,Z7472,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4598 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R (R Z5589 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2699,Z6374,Z2699,Z2699⟩⟩,⟨⟨(R Z306 u15 15),Z3716,(R Z7768 u64 64),(R Z306 u15 15)⟩,⟨Z1161,(R Z4796 u78 78),Z1161,Z1161⟩,⟨Z2021,(R Z5696 u114 114),Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z6561,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3876,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1331,Z5086,Z1331,Z1331⟩,⟨Z2221,(R Z5860 u114 114),Z2221,Z2221⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6789,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4306,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1517,(R (R Z5340 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2444,Z6150,Z2444,Z2444⟩,⟨Z3209,Z7056,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,Z7575,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z4638 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z6425 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3742,(R Z7831 u64 64),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4838 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2054 u48 48),(R Z5728 u109 109),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2880 u64 64),(R Z6626 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z3982 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1386 91),(R Z5140 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5978,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z3036 121),Z6848,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5382 u109 109),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u112 Z2503 112),Z6202,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3263,Z7133,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z7280 u104 104),(R u1 Z15 1)⟩,⟨Z917,Z4470,Z917,Z917⟩,⟨Z1718,(R (R Z5516 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2635,Z6274,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z186 1),Z3596,(R Z7674 u104 104),(R u1 Z186 1)⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨Z1935,(R (R Z5645 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u117 Z2752 117),(R Z6490 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,Z3800,Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z4872 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2175 106),(R Z5803 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2926 57),Z6684,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,(R (R Z4138 u32 32) u96 96),Z669,Z669⟩,⟨Z1436,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1436,Z1436⟩,⟨Z2318,Z6050,Z2318,Z2318⟩,⟨Z3098,(R Z6965 u104 104),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R Z7428 u104 104),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4524 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2674,Z6334,Z2674,Z2674⟩⟩,⟨⟨Z251,Z3651,Z7724,Z251⟩,⟨Z1129,(R Z4767 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5674 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6538,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3839,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1300,(R Z4896 u78 78),Z1300,Z1300⟩,⟨Z2191,(R (R Z5825 u109 109) u114 114),Z2191,Z2191⟩,⟨(R u121 Z2942 121),Z6740,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4238,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1495,Z5280,Z1495,Z1495⟩,⟨Z2412,Z6106,Z2412,Z2412⟩,⟨(R Z3179 u64 64),Z7018,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3475,Z7483,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4606,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,Z6384,Z2710,Z2710⟩⟩,⟨⟨Z330,Z3725,Z7794,Z330⟩,⟨Z1177,(R Z4823 u78 78),Z1177,Z1177⟩,⟨(R Z2026 u104 104),Z5701,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2835 117),(R Z6568 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3880,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,(R (R Z5115 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6796,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4424 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1531,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1531,Z1531⟩,⟨(R u112 Z2481 112),(R Z6166 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3233 u64 64),Z7072,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3531,Z7602,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4674 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),(R (R Z5622 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2735 53),Z6434,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3753,(R (R Z7841 u64 64) u104 104),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z4844 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5738 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2894,Z6638,Z2894,Z2894⟩⟩,⟨⟨Z653,(R (R (R Z3998 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨(R u91 Z1390 91),Z5163,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2267 u48 48),Z5990,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6870 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z864,(R (R Z4450 u32 32) u96 96),Z864,Z864⟩,⟨(R u79 Z1593 79),(R Z5394 u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2507,Z6214,Z2507,Z2507⟩,⟨(R u112 Z3298 112),Z7143,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7339,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z4489 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1736 u42 42),(R (R Z5520 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3613,Z7683,(R u65 Z208 65)⟩,⟨Z1115,Z4719,Z1115,Z1115⟩,⟨Z1945,(R (R Z5649 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2756 53),Z6502,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3808,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1268 121),(R (R Z4878 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2179 106),Z5807,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2930 121),Z6694,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z675,(R Z4166 u114 114),Z675,Z675⟩,⟨Z1450,(R (R Z5245 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨Z3102,(R Z6976 u104 104),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,(R Z7433 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4538,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z5565 u109 109),Z1802,Z1802⟩,⟨Z2681,(R Z6348 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z270,Z3683,(R Z7753 u64 64),Z270⟩,⟨Z1135,(R Z4782 u78 78),Z1135,Z1135⟩,⟨Z1984,Z5678,Z1984,Z1984⟩,⟨(R u53 Z2807 53),(R Z6546 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z3860,Z546,Z546⟩,⟨Z1315,(R Z4901 u78 78),Z1315,Z1315⟩,⟨Z2198,(R Z5833 u109 109),Z2198,Z2198⟩,⟨Z2946,Z6746,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z745 79),Z4272,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1499,(R Z5287 u109 109),Z1499,Z1499⟩,⟨(R (R Z2423 u15 15) u48 48),Z6122,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3183,(R (R Z7026 u64 64) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3493,(R Z7511 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),Z4614,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u114 114),(R Z6398 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3730,Z7812,(R u4 Z340 4)⟩,⟨Z1181,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1181,Z1181⟩,⟨Z2033,(R Z5719 u114 114),Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z6590,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3884,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1373 91),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,Z5872,Z2236,Z2236⟩,⟨(R u57 Z3002 57),(R Z6823 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R (R Z4428 u32 32) u96 96),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2487 112),Z6174,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3242,Z7080,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3550,Z7640,(R u68 Z166 68)⟩,⟨Z1076,(R Z4680 u114 114),Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),Z6450,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3763,(R Z7850 u64 64),(R u1 Z389 1)⟩,⟨Z1215,(R Z4848 u78 78),Z1215,Z1215⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5743,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2907,(R Z6652 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z657,(R Z4008 u78 78),Z657,Z657⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨(R u112 Z2274 112),Z6010,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3072,(R Z6880 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z885,(R (R Z4456 u32 32) u96 96),Z885,Z885⟩,⟨(R u91 Z1597 91),Z5408,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6230 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3307 112),(R Z7160 u104 104),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,Z7200,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4462 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1689 65),Z5416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6246,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z171 68),Z3586,Z7657,(R u68 Z171 68)⟩,⟨Z1088,(R Z4690 u114 114),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z6470 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u96 96),(R Z4855 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2164 106),Z5752,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2914 57),(R Z6664 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z662,(R Z4032 u78 78),Z662,Z662⟩,⟨(R Z1420 u32 32),Z5207,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6026 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3078 u64 64),(R Z6900 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R Z7394 u64 64),(R u65 Z26 65)⟩,⟨(R u91 Z954 91),Z4498,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1765,Z5539,Z1765,Z1765⟩,⟨Z2666,Z6306,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z3637,(R Z7696 u64 64),(R u65 Z219 65)⟩,⟨Z1122,Z4729,Z1122,Z1122⟩,⟨Z1969,(R Z5655 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z6518,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3828,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4889 u78 78) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2184 106),Z5812,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2935 121),(R Z6708 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4202 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1471,Z5259,Z1471,Z1471⟩,⟨(R (R Z2370 u42 42) u48 48),Z6082,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6986 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3446,Z7451,Z88⟩,⟨(R u68 Z999 68),Z4552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨Z2692,Z6362,Z2692,Z2692⟩⟩,⟨⟨Z281,Z3692,Z7764,Z281⟩,⟨Z1153,(R (R Z4791 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2003,(R Z5693 u114 114),Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6554,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3873,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,(R (R Z5075 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2215,(R Z5855 u114 114),Z2215,Z2215⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4298,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1508,Z5305,Z1508,Z1508⟩,⟨(R u112 Z2435 112),Z6142,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3206,(R Z7036 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3501,(R Z7540 u104 104),(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),(R (R Z4626 u109 109) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6410,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3738,Z7824,(R u4 Z351 4)⟩,⟨Z1192,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1192,Z1192⟩,⟨(R Z2051 u48 48),Z5724,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2869,Z6614,Z2869,Z2869⟩⟩,⟨⟨Z595,Z3954,Z595,Z595⟩,⟨(R u91 Z1379 91),(R (R Z5126 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨(R u121 Z3027 121),Z6844,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1553,Z5369,Z1553,Z1553⟩,⟨(R u112 Z2499 112),Z6193,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3259,Z7115,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7245,(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R (R Z4466 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5512 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6262,Z2613,Z2613⟩⟩,⟨⟨Z175,Z3593,(R Z7666 u64 64),Z175⟩,⟨Z1103,Z4696,Z1103,Z1103⟩,⟨Z1926,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1926,Z1926⟩,⟨(R u117 Z2749 117),Z6481,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R (R Z4868 u78 78) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2171 106),(R Z5794 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2920 57),Z6674,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z666,(R Z4046 u78 78),Z666,Z666⟩,⟨(R u91 Z1429 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2299,Z6038,Z2299,Z2299⟩,⟨Z3095,(R Z6940 u104 104),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7423,(R u65 Z31 65)⟩,⟨Z966,Z4518,Z966,Z966⟩,⟨Z1782,(R Z5553 u114 114),Z1782,Z1782⟩,⟨Z2671,Z6322,Z2671,Z2671⟩⟩,⟨⟨Z248,Z3644,Z7715,Z248⟩,⟨Z1126,(R Z4757 u78 78),Z1126,Z1126⟩,⟨(R Z1974 u104 104),Z5660,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2782 117),(R Z6532 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3833,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1290,(R (R Z4893 u78 78) u114 114),Z1290,Z1290⟩,⟨(R u106 Z2188 106),Z5816,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2939 121),Z6733,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4219,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1479,Z5266,Z1479,Z1479⟩,⟨(R u112 Z2388 112),(R Z6098 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7006,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,(R Z7475 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4600 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R Z6377 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z316 79),Z3719,(R Z7784 u104 104),(R u79 Z316 79)⟩,⟨Z1162,(R Z4798 u78 78),Z1162,Z1162⟩,⟨Z2022,Z5698,Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z6562,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3877,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,Z5087,Z1336,Z1336⟩,⟨Z2222,(R Z5861 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z6790,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4370 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1518,(R (R Z5341 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u79 Z2445 79),Z6154,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3211,Z7065,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3527,(R Z7577 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R Z4642 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1865 u104 104),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2729 53),(R Z6426 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3745,(R Z7834 u104 104),(R u68 Z365 68)⟩,⟨(R Z1204 u32 32),(R Z4840 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2055 u48 48),(R Z5729 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2881 u64 64),(R Z6628 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z3984 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5981,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3037 121),Z6852,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z5387,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R Z2504 u104 104) 112),Z6206,(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨(R u112 Z3293 112),Z7134,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7290,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),Z4472,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1724,(R (R Z5517 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2639,Z6278,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3606,(R (R Z7677 u64 64) u104 104),(R u65 Z202 65)⟩,⟨Z1110,Z4714,Z1110,Z1110⟩,⟨Z1937,(R (R Z5646 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2753,(R Z6492 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z446,Z3801,Z446,Z446⟩,⟨(R u57 Z1253 57),(R Z4873 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2176 106),(R Z5804 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R Z6686 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z670,Z4142,Z670,Z670⟩,⟨(R Z1446 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2319,Z6054,Z2319,Z2319⟩,⟨Z3099,Z6966,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3420,Z7430,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4529 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z5558,Z1790,Z1790⟩,⟨Z2675,Z6338,Z2675,Z2675⟩⟩,⟨⟨Z254,Z3671,Z7730,Z254⟩,⟨Z1130,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1130,Z1130⟩,⟨Z1978,Z5675,Z1978,Z1978⟩,⟨(R u117 Z2789 117),Z6541,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3854,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1302,(R Z4898 u78 78),Z1302,Z1302⟩,⟨Z2194,(R Z5828 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2943 121),(R Z6742 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4242,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1496,Z5282,Z1496,Z1496⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,⟨(R Z3180 u64 64),Z7019,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,Z7484,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4608,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R (R Z5595 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u114 114),Z6386,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z334,Z3726,(R Z7795 u64 64),Z334⟩,⟨Z1178,(R Z4824 u78 78),Z1178,Z1178⟩,⟨(R Z2027 u104 104),Z5704,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2836 117),Z6570,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3881,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1368 91),(R (R Z5116 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2232,Z5867,Z2232,Z2232⟩,⟨Z2999,(R Z6800 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z758,(R (R Z4425 u32 32) u96 96),Z758,Z758⟩,⟨Z1533,(R (R Z5347 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u112 Z2483 112),(R Z6168 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R Z3234 u64 64),(R Z7076 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,(R Z7604 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4676 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R (R Z5623 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3754,(R (R Z7842 u64 64) u104 104),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R Z4845 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),(R Z5739 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2896,Z6642,Z2896,Z2896⟩⟩,⟨⟨Z654,(R (R (R Z3999 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨(R u91 Z1391 91),(R Z5167 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5998,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6871 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z877,(R (R Z4453 u32 32) u96 96),Z877,Z877⟩,⟨Z1594,(R Z5403 u114 114),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6218,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3301,(R Z7146 u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R Z7342 u64 64),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R Z4490 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1738 u42 42),Z5531,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,(R Z6290 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z212 65),Z3620,(R Z7684 u64 64),(R u65 Z212 65)⟩,⟨Z1116,Z4720,Z1116,Z1116⟩,⟨Z1948,(R (R Z5650 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u53 Z2757 53),Z6506,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3809,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1270 121),(R (R Z4879 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2180 106),Z5808,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2931 121),(R Z6698 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z676,Z4170,Z676,Z676⟩,⟨Z1453,(R (R Z5246 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2356,Z6070,Z2356,Z2356⟩,⟨Z3103,Z6979,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3427,Z7442,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4542,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,(R Z5575 u114 114),Z1803,Z1803⟩,⟨Z2683,Z6350,Z2683,Z2683⟩⟩,⟨⟨(R Z275 u78 78),Z3684,(R Z7755 u104 104),(R Z275 u78 78)⟩,⟨Z1137,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1137,Z1137⟩,⟨Z1986,Z5679,Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z6549,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3861,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R Z4902 u78 78),Z1317,Z1317⟩,⟨Z2199,(R Z5834 u109 109),Z2199,Z2199⟩,⟨(R u57 Z2947 57),Z6760,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4278,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1500,(R Z5289 u109 109),Z1500,Z1500⟩,⟨(R (R Z2425 u15 15) u48 48),Z6126,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3197,Z7028,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,Z7512,(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),Z4617,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2717,(R Z6400 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3732,Z7813,(R u4 Z341 4)⟩,⟨Z1182,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1182,Z1182⟩,⟨Z2036,Z5720,Z2036,Z2036⟩,⟨(R u117 Z2846 117),Z6602,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3885,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1374 91),(R (R Z5122 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2237,Z5914,Z2237,Z2237⟩,⟨(R u57 Z3010 57),Z6825,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z4433 u32 32) u96 96),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R Z1548 u96 96),(R (R Z5351 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2490 112),Z6176,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3243,(R Z7081 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3581,(R Z7642 u64 64),(R u68 Z167 68)⟩,⟨Z1077,(R Z4681 u114 114),Z1077,Z1077⟩,⟨(R u53 Z1891 53),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z6453,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3775,(R Z7851 u64 64),(R u1 Z392 1)⟩,⟨Z1218,(R Z4850 u78 78),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5746,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2908 u104 104),(R Z6654 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z658,(R Z4016 u78 78),Z658,Z658⟩,⟨(R (R Z1415 u27 27) u32 32),Z5189,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2276,Z6013,Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R Z6882 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z887,(R (R Z4457 u32 32) u96 96),Z887,Z887⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5409,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6232 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3312 u96 96),(R Z7161 u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R Z7237 u64 64),(R u1 Z8 1)⟩,⟨Z901,(R (R Z4463 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5417,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6250,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z172 68),Z3587,(R Z7659 u64 64),(R u68 Z172 68)⟩,⟨Z1093,(R Z4692 u114 114),Z1093,Z1093⟩,⟨(R u117 Z1913 117),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6474,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3784,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,(R Z4856 u78 78),Z1231,Z1231⟩,⟨(R u106 Z2166 106),(R (R Z5790 u109 109) u114 114),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2916 57),(R Z6666 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z663,(R Z4038 u78 78),Z663,Z663⟩,⟨(R u91 Z1422 91),(R (R Z5222 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2282 106),(R Z6028 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,Z6914,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,Z7395,(R u65 Z28 65)⟩,⟨Z956,Z4502,Z956,Z956⟩,⟨Z1771,Z5540,Z1771,Z1771⟩,⟨Z2667,Z6309,Z2667,Z2667⟩⟩,⟨⟨Z225,Z3639,Z7703,Z225⟩,⟨Z1123,Z4730,Z1123,Z1123⟩,⟨(R Z1971 u104 104),(R Z5657 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2762 53),Z6522,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3829,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4890 u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2185 106),Z5813,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2936 121),(R Z6710 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4203 u32 32) u96 96),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1472,(R Z5260 u109 109),Z1472,Z1472⟩,⟨(R (R Z2374 u42 42) u48 48),Z6086,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6989,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3456,(R Z7452 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4590 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z5586,Z1816,Z1816⟩,⟨Z2697,Z6364,Z2697,Z2697⟩⟩,⟨⟨(R Z302 u15 15),Z3694,(R Z7765 u64 64),(R Z302 u15 15)⟩,⟨Z1158,(R (R Z4793 u78 78) u114 114),Z1158,Z1158⟩,⟨Z2014,(R Z5694 u114 114),Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z6557,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3874,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,Z5079,Z1326,Z1326⟩,⟨Z2216,(R Z5856 u114 114),Z2216,Z2216⟩,⟨(R u57 Z2955 57),Z6783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4302,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1509,(R (R Z5327 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6145 u104 104),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3207,Z7048,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3503,(R Z7555 u104 104),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4630 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3739,Z7827,(R u4 Z352 4)⟩,⟨Z1195,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1195,Z1195⟩,⟨(R Z2052 u48 48),(R (R Z5726 u109 109) u114 114),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2871,Z6618,Z2871,Z2871⟩⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,⟨(R u91 Z1381 91),Z5134,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z5970,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z6845,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z811,(R (R (R Z4438 u32 32) u96 96) u109 109),Z811,Z811⟩,⟨Z1568,Z5370,Z1568,Z1568⟩,⟨(R u112 (R Z2501 u104 104) 112),Z6194,(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3260,(R Z7117 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,(R Z7256 u64 64),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z4467 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1706,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1706,Z1706⟩,⟨Z2623,Z6266,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z176 1),Z3594,Z7671,(R u1 Z176 1)⟩,⟨Z1104,Z4697,Z1104,Z1104⟩,⟨Z1929,(R (R Z5643 u32 32) u96 96),Z1929,Z1929⟩,⟨(R u117 Z2750 117),Z6482,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3794,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z4870 u78 78) u114 114),Z1235,Z1235⟩,⟨(R u106 Z2173 106),(R Z5795 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2921 57),Z6678,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z667,Z4122,Z667,Z667⟩,⟨(R u91 Z1430 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2304,Z6042,Z2304,Z2304⟩,⟨Z3096,Z6944,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7424,(R u65 Z32 65)⟩,⟨Z970,Z4520,Z970,Z970⟩,⟨Z1787,Z5555,Z1787,Z1787⟩,⟨Z2672,(R Z6326 u104 104),Z2672,Z2672⟩⟩,⟨⟨Z249,Z3645,(R Z7720 u104 104),Z249⟩,⟨Z1127,(R Z4764 u78 78),Z1127,Z1127⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u117 Z2783 117),Z6533,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3835,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1293,(R Z4894 u78 78),Z1293,Z1293⟩,⟨Z2189,(R (R Z5823 u109 109) u114 114),Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6736,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4222 u109 109),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1481,Z5267,Z1481,Z1481⟩,⟨(R u106 Z2391 106),(R Z6100 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,(R Z7476 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4602,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R Z6378 u104 104),Z2701,Z2701⟩⟩,⟨⟨(R u79 Z322 79),Z3721,Z7788,(R u79 Z322 79)⟩,⟨Z1163,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨(R Z2024 u104 104),Z5699,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2833 117),(R Z6565 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3878,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,(R (R Z5102 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2224,(R Z5862 u114 114),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6791,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4421 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1519,(R (R Z5343 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u79 Z2446 79),Z6158,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3231,(R Z7067 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,(R Z7587 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4646 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5620 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6430,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3746,(R Z7837 u104 104),(R u68 Z366 68)⟩,⟨Z1205,(R (R Z4841 u78 78) u109 109),Z1205,Z1205⟩,⟨(R Z2056 u48 48),(R Z5730 u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2883 u64 64),(R Z6630 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z3987 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1388 91),Z5160,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5986,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6853,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5388,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 (R Z2505 u104 104) 112),(R Z6210 u104 104),(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3295,(R Z7136 u64 64),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7295,(R u1 Z18 1)⟩,⟨Z940,Z4478,Z940,Z940⟩,⟨(R Z1734 u42 42),(R (R Z5518 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2647,Z6282,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z206 65),Z3610,(R Z7681 u64 64),(R u65 Z206 65)⟩,⟨Z1113,Z4717,Z1113,Z1113⟩,⟨Z1939,(R (R Z5647 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z6493,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z452,Z3803,Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z4874 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2177 106),(R Z5805 u114 114),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R Z6688 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,⟨Z1447,(R (R Z5243 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2320,Z6058,Z2320,Z2320⟩,⟨Z3100,Z6968,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4530 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R Z5560 u109 109) u114 114),Z1796,Z1796⟩,⟨Z2677,Z6342,Z2677,Z2677⟩⟩,⟨⟨Z258,Z3675,(R Z7740 u64 64),Z258⟩,⟨Z1132,(R Z4773 u78 78),Z1132,Z1132⟩,⟨Z1981,Z5676,Z1981,Z1981⟩,⟨(R Z2805 u114 114),Z6542,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u79 Z532 79),Z3858,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1304,(R Z4899 u78 78),Z1304,Z1304⟩,⟨Z2196,(R Z5829 u109 109),Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z6744,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4262 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1497,Z5283,Z1497,Z1497⟩,⟨Z2415,Z6114,Z2415,Z2415⟩,⟨(R Z3181 u64 64),(R Z7021 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,(R Z7485 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z4610,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u114 114),Z6390,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3727,(R Z7796 u64 64),(R u4 Z335 4)⟩,⟨Z1179,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1179,Z1179⟩,⟨(R Z2028 u104 104),Z5706,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2843 117),(R Z6577 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3882,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1370 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z6819,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4426 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1535,(R (R Z5348 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u112 Z2484 112),Z6170,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3235 u64 64),Z7078,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z7631 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4678 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1881 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2737 117),(R Z6446 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3756,Z7846,(R Z384 u104 104)⟩,⟨Z1209,(R Z4846 u78 78),Z1209,Z1209⟩,⟨(R u57 Z2102 57),(R Z5740 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,Z6646,Z2903,Z2903⟩⟩,⟨⟨Z655,(R (R (R Z4000 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨(R u91 Z1392 91),(R Z5168 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6002,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3052,Z6878,Z3052,Z3052⟩⟩,⟨⟨Z879,(R (R Z4454 u32 32) u96 96),Z879,Z879⟩,⟨(R u79 Z1595 79),(R Z5404 u114 114),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6222,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u112 Z3302 112),Z7150,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7361 u64 64),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R Z4492 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1743 106),Z5533,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,Z6294,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3632,Z7685,(R u65 Z213 65)⟩,⟨Z1117,Z4722,Z1117,Z1117⟩,⟨Z1949,(R (R Z5651 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R Z6509 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3823,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1271 121),(R (R Z4880 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2181 106),Z5809,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2932 121),(R Z6700 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z677,Z4175,Z677,Z677⟩,⟨Z1464,(R Z5250 u109 109),Z1464,Z1464⟩,⟨Z2357,Z6074,Z2357,Z2357⟩,⟨Z3104,Z6980,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3428,(R Z7447 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4549,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R Z5576 u114 114),Z1808,Z1808⟩,⟨Z2684,Z6354,Z2684,Z2684⟩⟩,⟨⟨(R Z276 u78 78),Z3689,(R (R Z7758 u64 64) u104 104),(R Z276 u78 78)⟩,⟨Z1140,(R Z4787 u78 78),Z1140,Z1140⟩,⟨Z1995,(R (R Z5681 u109 109) u114 114),Z1995,Z1995⟩,⟨(R u53 Z2809 53),Z6550,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3862,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,(R Z4903 u78 78),Z1319,Z1319⟩,⟨Z2207,(R Z5836 u109 109),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6767,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4290 u114 114),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1505,(R Z5290 u109 109),Z1505,Z1505⟩,⟨(R u112 Z2432 112),Z6129,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3199,(R Z7030 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3496,(R Z7530 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),Z4618,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1838 4),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u114 114),Z6402,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3733,(R Z7817 u64 64),(R u4 Z345 4)⟩,⟨Z1183,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),Z1183,Z1183⟩,⟨Z2040,Z5721,Z2040,Z2040⟩,⟨(R u117 Z2847 117),(R Z6606 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3886,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1375 91),(R (R Z5123 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨(R u57 Z3011 57),Z6826,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4434 u32 32) u96 96),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5355 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2492 112),Z6178,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3244,Z7107,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3582,Z7648,(R u68 Z168 68)⟩,⟨Z1079,(R Z4682 u114 114),Z1079,Z1079⟩,⟨(R u117 Z1900 117),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6454,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3776,(R Z7852 u64 64),(R u1 Z398 1)⟩,⟨Z1221,(R (R Z4851 u78 78) u109 109),Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z5748,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u104 104),(R Z6656 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z659,(R (R Z4017 u78 78) u109 109),Z659,Z659⟩,⟨(R (R Z1416 u27 27) u32 32),Z5191,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2278,Z6014,Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R Z6883 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z888,(R (R Z4458 u32 32) u96 96),Z888,Z888⟩,⟨(R u79 Z1599 79),Z5411,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6234,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,Z7167,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7241,(R u1 Z9 1)⟩,⟨Z911,(R (R Z4464 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1694 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2583,Z6253,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z173 68),Z3589,(R Z7661 u104 104),(R u68 Z173 68)⟩,⟨Z1098,Z4694,Z1098,Z1098⟩,⟨(R Z1919 u109 109),(R (R (R Z5640 u32 32) u96 96) u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2747 117),Z6476,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3786,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R Z4857 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2167 106),(R Z5792 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2917 57),(R (R Z6670 u64 64) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z664,(R Z4039 u78 78),Z664,Z664⟩,⟨(R u91 Z1423 91),Z5224,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2284 106),Z6030,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,(R Z6916 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,Z7399,(R u65 Z29 65)⟩,⟨(R u91 Z958 91),Z4504,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1773,Z5541,Z1773,Z1773⟩,⟨Z2668,Z6310,Z2668,Z2668⟩⟩,⟨⟨Z228,Z3641,(R Z7712 u104 104),Z228⟩,⟨Z1124,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R Z1972 u104 104),Z5658,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2763 53),Z6526,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨(R u121 Z1280 121),(R (R Z4891 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2186 106),Z5814,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2937 121),Z6716,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4206,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1473,Z5263,Z1473,Z1473⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6090,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3458,Z7466,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4592 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,(R (R Z5587 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2698,Z6370,Z2698,Z2698⟩⟩,⟨⟨(R Z303 u15 15),Z3696,(R Z7767 u64 64),(R Z303 u15 15)⟩,⟨Z1160,(R Z4794 u78 78),Z1160,Z1160⟩,⟨Z2016,(R Z5695 u114 114),Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z6558,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3875,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,(R Z5082 u114 114),Z1328,Z1328⟩,⟨Z2220,(R Z5859 u114 114),Z2220,Z2220⟩,⟨(R u121 Z2973 121),(R Z6787 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4303,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1510,Z5329,Z1510,Z1510⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6146 u104 104),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3208,Z7049,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z7565 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R Z4634 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6422,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3741,Z7830,(R u4 Z353 4)⟩,⟨Z1198,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1198,Z1198⟩,⟨Z2053,(R Z5727 u109 109),Z2053,Z2053⟩,⟨Z2878,Z6622,Z2878,Z2878⟩⟩,⟨⟨Z609,Z3971,Z609,Z609⟩,⟨(R u91 Z1384 91),Z5135,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2252,Z5974,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6847 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5372,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u112 (R Z2502 u104 104) 112),Z6196,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3261,Z7126,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7275,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R (R Z4468 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1712,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1712,Z1712⟩,⟨Z2634,(R Z6270 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z180 1),Z3595,(R Z7672 u64 64),(R u1 Z180 1)⟩,⟨Z1105,Z4698,Z1105,Z1105⟩,⟨Z1933,(R (R Z5644 u32 32) u96 96),Z1933,Z1933⟩,⟨(R u117 Z2751 117),Z6486,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z3799,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),(R Z5802 u114 114),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2922 57),Z6682,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z668,(R (R Z4137 u32 32) u96 96),Z668,Z668⟩,⟨Z1435,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1435,Z1435⟩,⟨Z2316,Z6046,Z2316,Z2316⟩,⟨Z3097,(R Z6958 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z7427,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4522 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z5556,Z1788,Z1788⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨Z250,Z3647,(R Z7721 u104 104),Z250⟩,⟨Z1128,(R Z4766 u78 78),Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R Z5672 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2787 117),Z6537,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3837,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1299,(R Z4895 u78 78),Z1299,Z1299⟩,⟨Z2190,(R (R Z5824 u109 109) u114 114),Z2190,Z2190⟩,⟨(R u121 Z2941 121),Z6738,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4230 u114 114),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1487,(R Z5277 u109 109),Z1487,Z1487⟩,⟨Z2401,Z6102,Z2401,Z2401⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,(R Z7477 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2709,Z6382,Z2709,Z2709⟩⟩,⟨⟨(R u79 Z327 79),Z3722,Z7791,(R u79 Z327 79)⟩,⟨Z1176,(R Z4822 u78 78),Z1176,Z1176⟩,⟨(R Z2025 u104 104),Z5700,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2834 117),(R Z6566 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3879,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,Z5114,Z1338,Z1338⟩,⟨Z2226,Z5865,Z2226,Z2226⟩,⟨(R u121 Z2979 121),(R Z6792 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4422 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1520,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1520,Z1520⟩,⟨(R u79 Z2447 79),Z6162,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3530,(R Z7596 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z4648 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R (R Z5621 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2734 53),Z6432,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3749,(R Z7838 u104 104),(R u68 Z371 68)⟩,⟨(R Z1206 u32 32),(R (R Z4843 u78 78) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,(R Z5731 u109 109),Z2083,Z2083⟩,⟨Z2892,Z6634,Z2892,Z2892⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1389 91),Z5162,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2266 u42 42),Z5989,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3039 121),Z6860,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z859,(R (R Z4449 u32 32) u96 96),Z859,Z859⟩,⟨(R u91 Z1592 91),(R Z5393 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6212 u104 104),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨(R u112 Z3296 112),Z7142,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7306 u64 64),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4482 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1735,(R (R Z5519 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2649,Z6284,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3611,Z7682,(R u65 Z207 65)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1942,(R (R Z5648 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u53 Z2755 53),Z6494,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z461,Z3806,Z461,Z461⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4875 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2178 106),(R Z5806 u114 114),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6690,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,Z4154,Z672,Z672⟩,⟨Z1448,(R (R Z5244 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2321,Z6061,Z2321,Z2321⟩,⟨Z3101,(R Z6970 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,Z7432,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4534,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1797,(R Z5562 u109 109),Z1797,Z1797⟩,⟨Z2679,(R Z6346 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z264,Z3677,(R Z7747 u64 64),Z264⟩,⟨Z1134,(R Z4780 u78 78),Z1134,Z1134⟩,⟨Z1982,Z5677,Z1982,Z1982⟩,⟨Z2806,(R Z6545 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3859,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1305,(R Z4900 u78 78),Z1305,Z1305⟩,⟨Z2197,(R Z5831 u109 109),Z2197,Z2197⟩,⟨(R u121 Z2945 121),Z6745,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4266,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨Z2418,Z6118,Z2418,Z2418⟩,⟨(R Z3182 u64 64),(R Z7023 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,Z7486,(R u4 Z146 4)⟩,⟨Z1023,Z4612,Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u114 114),Z6394,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R Z7805 u104 104),(R u4 Z339 4)⟩,⟨Z1180,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1180,Z1180⟩,⟨Z2029,(R Z5717 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2844 117),Z6586,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3883,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1372 91),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,Z5871,Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6821,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4427 u32 32) u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1544,(R (R Z5349 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u112 Z2486 112),Z6172,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3237,Z7079,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,(R Z7632 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4679 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z6448 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z3757,Z7849,Z387⟩,⟨Z1212,(R Z4847 u78 78),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5742 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2906 u104 104),(R Z6650 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z656,(R Z4005 u78 78),Z656,Z656⟩,⟨(R u91 Z1393 91),(R Z5179 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2271 106),(R Z6006 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3066,Z6879,Z3066,Z3066⟩⟩,⟨⟨Z882,(R (R Z4455 u32 32) u96 96),Z882,Z882⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5405 u114 114),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6226,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3304 112),(R Z7159 u104 104),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7367,(R u65 Z24 65)⟩,⟨Z950,Z4494,Z950,Z950⟩,⟨(R u106 Z1749 106),(R Z5534 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6298,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3633,(R Z7686 u64 64),(R u65 Z214 65)⟩,⟨Z1119,Z4725,Z1119,Z1119⟩,⟨Z1957,(R (R Z5652 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2759 53),(R Z6510 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3826,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4881 u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2182 106),Z5810,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2933 121),Z6702,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4178,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1469,Z5255,Z1469,Z1469⟩,⟨Z2358,(R Z6077 u104 104),Z2358,Z2358⟩,⟨Z3105,(R Z6981 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3430,Z7449,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z4550,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,Z5582,Z1813,Z1813⟩,⟨Z2690,Z6358,Z2690,Z2690⟩⟩,⟨⟨(R Z279 u78 78),Z3690,(R Z7762 u64 64),(R Z279 u78 78)⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨Z1998,(R Z5682 u109 109),Z1998,Z1998⟩,⟨(R u53 Z2810 53),Z6552,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,(R (R Z5060 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2210,(R Z5837 u109 109),Z2210,Z2210⟩,⟨(R u57 Z2950 57),Z6776,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4291 u114 114),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1506,(R Z5291 u109 109),Z1506,Z1506⟩,⟨(R u112 Z2433 112),Z6130,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3200,Z7031,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,Z7537,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4619,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6406,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3735,(R Z7819 u104 104),(R u4 Z346 4)⟩,⟨Z1186,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1186,Z1186⟩,⟨Z2042,Z5722,Z2042,Z2042⟩,⟨(R u117 Z2848 117),Z6610,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3930,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1376 91),(R (R Z5124 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2239,Z5958,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z6828 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4435 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5365 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2493 112),Z6182,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3246,(R Z7112 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3583,Z7649,(R u68 Z169 68)⟩,⟨Z1081,(R Z4683 u114 114),Z1081,Z1081⟩,⟨(R u117 Z1903 117),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6462,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R (R Z4853 u78 78) u114 114),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u104 104),(R Z6658 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z660,(R (R Z4026 u78 78) u114 114),Z660,Z660⟩,⟨(R Z1418 u27 27),Z5192,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6018,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3075 u64 64),Z6896,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z890,(R (R Z4459 u32 32) u96 96),Z890,Z890⟩,⟨Z1659,Z5412,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z7168,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36325 ok36325)
