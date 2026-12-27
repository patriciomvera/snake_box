import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s24551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658423336) (lf 57349) (lf 57349)) (node (lf 1026915284316102818) (lf 136347495333916) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15369674949) (lf 855780691794182192) (lf 15369674949) (lf 15369674949)) (node (lf 16040714415) (lf 846773494217146416) (lf 16040714415) (lf 16040714415))) (node (node (lf 110510650499205) (lf 1008922877850550356) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124898317) (lf 9150512888952648220702) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 855771899526365196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326211)) (node (node (lf 26939175837705) (lf 819734305474789392) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842846736) (lf 9150404810258172526636) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120901705) (lf 6494019607249497178132) (lf 8120901705) (lf 8120901705)) (lf 3359035)) (node (node (lf 88520954929289) (lf 83571339853848) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916399583387) (lf 1008922871206674484) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 936853186835775550) (lf 7315693637) (lf 7315693637)) (lf 3506553))) (node (node (node (lf 1597587) (lf 107214061076526) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 109959619084316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 720657313366704136) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 936852083834486844) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 756683904920027152) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 783718697629237288) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843409) (lf 7010555458514021908492) (lf 1843409) (lf 1843409)) (lf 3178773)) (node (node (lf 114909770817677) (lf 819738698689249304) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 954857687458938924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 680011) (lf 7674701299961603538964) (lf 680011) (lf 680011)) (lf 3375433)) (node (node (lf 12550660251) (lf 9150539907251877609496) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 6936777502612443775012) (lf 7449927719) (lf 7449927719)) (lf 89619861766160))) (node (node (node (lf 11074117765) (lf 123156241842228) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 756691607272882206) (lf 11879653543) (lf 11879653543)) (node (lf 7969930299079227113608) (lf 8560036922513145774088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121147497)) (node (node (lf 11611021453) (lf 9150296708473952649232) (lf 11611021453) (lf 11611021453)) (node (lf 61027123601455) (lf 819747499614322728) (lf 61027123601455) (lf 61027123601455)) (node (lf 102762974708232082422267924) (lf 747685508603494414) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3440927)) (node (node (lf 15944596496389) (lf 6346436649659320827928) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 7379535394676855488558) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 765703206855852070) (lf 794719) (lf 794719)) (lf 3490135)) (node (node (lf 105014166282383) (lf 774711497837576220) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 8265096221399022469198) (lf 12819325087) (lf 12819325087)) (node (lf 15638257833) (lf 8560081975002093977638) (lf 15638257833) (lf 15638257833)) (lf 878304192119652376))) (node (node (node (lf 13356032135) (lf 900827140340645946) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 819741997224329246) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13960249484) (lf 8781505937789120135176) (lf 13960249484) (lf 13960249484)) (lf 16846250171)) (node (node (lf 96217938911371) (lf 9150359758868735950864) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 7600842279266732589100) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827033) (lf 846754802519474190) (lf 1827033) (lf 1827033)) (lf 3359023)) (node (node (lf 3691192343) (lf 9150359763266782461976) (lf 3691192343) (lf 3691192343)) (node (lf 12282290327) (lf 1008906378532012084) (lf 12282290327) (lf 12282290327)) (node (lf 1925349) (lf 882802294725836848) (lf 1925349) (lf 1925349)) (lf 3178861)) (node (node (lf 1008894837821472912) (lf 1008900880973791260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1450145) (lf 122606553661476) (lf 1450145) (lf 1450145)) (node (lf 200118431989860) (lf 801734199408476202) (lf 200118431989860) (lf 200118431989860)) (lf 113262784528412)))) (node (node (node (node (lf 1138821) (lf 107213659029544) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 954863182198259740) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 855787288863948860) (lf 1630279) (lf 1630279)) (node (lf 15973810384) (lf 7674701315354766327856) (lf 15973810384) (lf 15973810384))) (node (node (lf 110511187435657) (lf 123158389571680) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 9150593953745941037086) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 6272631652368769122316) (lf 53331750412305) (lf 53331750412305)) (lf 3547567)) (node (node (lf 10035389090457605750792) (lf 837748703984304144) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879702697) (lf 8264979109117012951084) (lf 11879702697) (lf 11879702697)) (node (lf 14564368585) (lf 7010555462912068419604) (lf 14564368585) (lf 14564368585)) (lf 3522875)) (node (node (lf 10805780617) (lf 9150404799263056248856) (lf 10805780617) (lf 10805780617)) (node (lf 7010609527555859234970) (lf 123153758814260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 130852622024812) (lf 16443580645) (lf 16443580645)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 927848737299611694) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1008922871206674460) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 765699906710355976) (lf 57729796874309) (lf 57729796874309)) (lf 16712114405)) (node (node (lf 11476885643) (lf 819734300642738192) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 8264925063722461151272) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399313) (lf 801717706734059532) (lf 14027399313) (lf 14027399313)) (lf 3408153)) (node (node (lf 7674638247921714299016) (lf 954846689523630104) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089973376620322978) (lf 819750793317351470) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007643) (lf 747687708834709540) (lf 1007643) (lf 1007643)) (lf 3440975)) (node (node (lf 10478164980977407000588) (lf 1116976278928293912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576082975) (lf 7822320309438543102010) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257831) (lf 7674692301558441803812) (lf 15638257831) (lf 15638257831)) (lf 878304191582781456))) (node (node (node (lf 13221798021) (lf 136350381572148) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 6862963501421172195358) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443753096) (lf 7010555456314998652936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16712130793)) (node (node (lf 43431850270731) (lf 7379454313390888255504) (lf 43431850270731) (lf 43431850270731)) (node (lf 34637770743823) (lf 9150422822457658785832) (lf 34637770743823) (lf 34637770743823)) (node (lf 1098997070630109332) (lf 855771899660582926) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178789)) (node (node (lf 46732801187861) (lf 6862945483724127797272) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 9150422825756193669166) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843423) (lf 1071947981517602854) (lf 1843423) (lf 1843423)) (lf 3539291)) (node (node (lf 8191075032088930599054) (lf 837761893560287260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 1117009264277127252) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241449) (lf 9002812839971183280166) (lf 15638241449) (lf 15638241449)) (lf 1116982327987077144))) (node (node (node (lf 22541666230281) (lf 1008913531397734458) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 1116979577059967006) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 61028331806735) (lf 8781587002582412951560) (lf 61028331806735) (lf 61028331806735)) (lf 2048188)) (node (node (lf 113811198828687) (lf 8264925050528321617936) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 783720901618548780) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728663) (lf 738678309751390228) (lf 1728663) (lf 1728663)) (lf 3244337)) (node (node (lf 10671546515) (lf 6862972505321892069400) (lf 10671546515) (lf 10671546515)) (node (lf 1499289) (lf 927843783054671924) (lf 1499289) (lf 1499289)) (node (lf 1990887) (lf 1071953479075741744) (lf 1990887) (lf 1990887)) (lf 3342701)) (node (node (lf 417827) (lf 819750793317302300) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 104464342736958) (lf 1614019) (lf 1614019)) (node (lf 200118431940652) (lf 846770195682263082) (lf 200118431940652) (lf 200118431940652)) (lf 123158389325852)))) (node (node (node (node (lf 1138823) (lf 878304193461829676) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 900822184887795740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 122608163848252) (lf 15503794375) (lf 15503794375)) (node (lf 130857454665904) (lf 7010609522600271380530) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 7379454313395251101828) (lf 6346364587667236257808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 774711498374479912) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712335) (lf 6936723446222775697420) (lf 1712335) (lf 1712335)) (lf 3326217)) (node (node (lf 114908697059469) (lf 9150539902853831098384) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450157) (lf 8265042159511796252716) (lf 1450157) (lf 1450157)) (node (lf 16711950553) (lf 9002803822876323872788) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 1269787) (lf 8264979098121896673304) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8264979114614571089974) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 6494019616045590200356) (lf 16443547813) (lf 16443547813)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 1116999921649516590) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 123153758814236) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 936836692550746120) (lf 57729796874249) (lf 57729796874249)) (lf 8523817079)) (node (node (lf 15944059559941) (lf 1008885487810871312) (lf 15944059559941) (lf 15944059559941)) (node (lf 846773498580074636) (lf 837761893560385576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728707) (lf 8560136003903971360780) (lf 1728707) (lf 1728707)) (lf 3522841)) (node (node (lf 3422724115) (lf 6346391613663047041048) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 1008901980485484590) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728667) (lf 846766900637040676) (lf 1728667) (lf 1728667)) (lf 3375445)) (node (node (lf 1302559) (lf 819741997224149020) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 9150539925943575281722) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 9002857874867945439268) (lf 16577781927) (lf 16577781927)) (lf 107212584484888))) (node (node (node (lf 4764803079) (lf 13087260724) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 9150359766565317345310) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 7674647250169005228040) (lf 1663115) (lf 1663115)) (lf 1121531563521933528)) (node (node (lf 43433863553039) (lf 756683910691487760) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 7822347321140702724136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 974937) (lf 6936741461720796839950) (lf 974937) (lf 974937)) (lf 3326245)) (node (node (lf 83572884127876) (lf 6420241640352802766872) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437260579116744491030) (lf 9150539919346505515054) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12986944728738600517712) (lf 855777398426681386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 8191210140077751713934) (lf 92367432777756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 1004392886252634124) (lf 1564861) (lf 1564861)) (node (lf 9150634525732254580904) (lf 8560136018197622521894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 107213658325020))) (node (node (node (lf 79790579942186610048679940) (lf 1008916280780783688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 7822239229252087496734) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 720657313635139596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523735103)) (node (node (lf 7600842271574581174406) (lf 837748699420852240) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 954857684640104492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 846764700808478740) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 1253401) (lf 783709906502271000) (lf 1253401) (lf 1253401)) (node (lf 2039961) (lf 102263037575220) (lf 2039961) (lf 2039961)) (node (lf 1990851) (lf 1098976176351641650) (lf 1990851) (lf 1990851)) (lf 3342703)) (node (node (lf 1466531) (lf 1116988373152940060) (lf 1466531) (lf 1466531)) (node (lf 11953868501719538221060) (lf 950362886474530852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584176538450182190) (lf 6936777509209513541680) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 819744752982736926)))) (node (node (node (node (lf 1204363) (lf 1116999921515298860) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1116994970222805020) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 6936606350433440595976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662515) (lf 8781505966376422457404) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 7822104113566684741648) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 7822194198753371848744) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206735) (lf 7231889365801174908940) (lf 15101206735) (lf 15101206735)) (lf 3244301)) (node (node (lf 88520417976457) (lf 756688302966538264) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653521) (lf 9150512896649229615148) (lf 11879653521) (lf 11879653521)) (node (lf 778333) (lf 7010609506107596963860) (lf 778333) (lf 778333)) (lf 3293509)) (node (node (lf 2080595979) (lf 9150485864056349065240) (lf 2080595979) (lf 2080595979)) (node (lf 33538661785629) (lf 900819989488533558) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274567) (lf 6936768495413189017636) (lf 7047274567) (lf 7047274567)) (lf 878285499884830736))) (node (node (node (lf 10000343173) (lf 109964249595956) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 756691602306826270) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 8560027915313891016712) (lf 128107668971721) (lf 128107668971721)) (lf 16712130743)) (node (node (lf 95117487743115) (lf 711647909451644944) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 92367432876072) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 855760902262603788) (lf 64327135043605) (lf 64327135043605)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 7822131139562495524888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 7822239238048180518958) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021966727823514) (lf 1044925284241702948) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3539285)) (node (node (lf 10551960982613777367054) (lf 954849988058529820) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11732696719070832476190) (lf 1116994970625966138) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66527500509225) (lf 6936741474914936373286) (lf 66527500509225) (lf 66527500509225)) (lf 89620398637080))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 6862972508620426952734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13960298692) (lf 8560136001704948105224) (lf 13960298692) (lf 13960298692)) (lf 2056435)) (node (node (lf 87420906365067) (lf 6862963493724590800912) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 783720896652492844) (lf 97318524477583) (lf 97318524477583)) (node (lf 581655) (lf 6936777490517815869454) (lf 581655) (lf 581655)) (lf 3260711)) (node (node (lf 116558232961156) (lf 7379472332187444281368) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503480342) (lf 1116988373556199470) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843877) (lf 1098971778305130538) (lf 843877) (lf 843877)) (lf 3162467)) (node (node (lf 15100813471) (lf 837764092583575580) (lf 15100813471) (lf 15100813471)) (node (lf 1564833) (lf 855762000096509966) (lf 1564833) (lf 1564833)) (node (lf 16846282987) (lf 7010555475006696325162) (lf 16846282987) (lf 16846282987)) (lf 100066497314844))) (node (node (node (lf 110511187370119) (lf 1008919579315667022) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 7822257243650597011486) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 738678309214519308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3187075)) (node (node (lf 26939175854093) (lf 79173293342736) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 6863008545114027376684) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385241) (lf 1071944682177413140) (lf 5973385241) (lf 5973385241)) (lf 3408183)) (node (node (lf 10330573011789929414664) (lf 927825091356950552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 109959619084340) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315726437) (lf 1044938478381236284) (lf 7315726437) (lf 7315726437)) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 109955995041820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 950362886608748582) (lf 14295834821) (lf 14295834821)) (node (lf 16040943823) (lf 7010609521500759752752) (lf 16040943823) (lf 16040943823)) (lf 1008913529518686238))))) (node (node (node (node (node (lf 90119) (lf 927848736896958504) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 8456142876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 855780692599488560) (lf 14295801989) (lf 14295801989)) (node (lf 1076488969238724782) (lf 8781496952580097933360) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 110511187370117) (lf 1117009268907638868) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723179) (lf 8265096195010743402526) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 882793497290637324) (lf 1712209) (lf 1712209)) (lf 3350935)) (node (node (lf 44533509398541) (lf 7822257235954015617040) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227708629008) (lf 819749698637578284) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973286937) (lf 7010528441314304147476) (lf 5973286937) (lf 5973286937)) (lf 3391803)) (node (node (lf 10805780631) (lf 6863008534118911098904) (lf 10805780631) (lf 10805780631)) (node (lf 138001394393259) (lf 1117009263874179124) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 1044939577892864062) (lf 7315693605) (lf 7315693605)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 878301994572759086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1008919572671741980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 6936642379230459625480) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528305913909) (lf 1044938474891575356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476770955) (lf 774698303697944592) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 6715398561528040243240) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712273) (lf 7231916387398939181068) (lf 1712273) (lf 1712273)) (lf 3195157)) (node (node (lf 114910844559501) (lf 837753097467166744) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031319405306755432466) (lf 9150593961442522431532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 679963) (lf 8781505944386189901844) (lf 679963) (lf 679963)) (lf 3424585)) (node (node (lf 837756402512576650) (lf 954846692342661144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 9150593966940080570422) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463)) (lf 107212047810576))) (node (node (node (lf 13221601413) (lf 123151745310772) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 6420241643651337650206) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 6936741458422261956616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121131113)) (node (node (lf 11610988677) (lf 711647914417700880) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060943) (lf 7600896320263237877800) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771141) (lf 765699907113009166) (lf 134704738771141) (lf 134704738771141)) (lf 3473695)) (node (node (lf 29139004497941) (lf 6420223625954293252120) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 7600896323561772761134) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778319) (lf 792724804620124198) (lf 778319) (lf 778319)) (lf 3539287)) (node (node (lf 87421577519247) (lf 783718697226534940) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292335) (lf 954876379156611150) (lf 12819292335) (lf 12819292335)) (node (lf 128108608430249) (lf 8781442903887011250214) (lf 128108608430249) (lf 128108608430249)) (lf 927848735823216664))) (node (node (node (lf 1122313) (lf 927848738104918074) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 837756396002246686) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (lf 16846332093)) (node (node (lf 113810124955787) (lf 774698309201002512) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 7822203208151649861676) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777863) (lf 8781496933888400261134) (lf 1777863) (lf 1777863)) (lf 3457327)) (node (node (lf 3691175955) (lf 774702707247513624) (lf 3691175955) (lf 3691175955)) (node (lf 16577388711) (lf 1116992771199516724) (lf 16577388711) (lf 16577388711)) (node (lf 1990885) (lf 936845490254381104) (lf 1990885) (lf 1990885)) (lf 3195245)) (node (node (lf 303139) (lf 1116987273641295900) (lf 303139) (lf 303139)) (node (lf 104466222547104) (lf 96767761342512) (lf 104466222547104) (lf 104466222547104)) (node (lf 1639370194860933164) (lf 7010609518202224869418) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 116559171977244)))) (node (node (node (node (lf 1204357) (lf 94568939159596) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1008906378532012060) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 103361341448252) (lf 5302198343) (lf 5302198343)) (node (lf 15973810352) (lf 855780693471903792) (lf 15973810352) (lf 15973810352))) (node (node (lf 110512261177481) (lf 136352529105016) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 1008893186406088734) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 6493992581253686394892) (lf 53331750363153) (lf 53331750363153)) (lf 3178761)) (node (node (lf 79724190736521) (lf 7822320286348798918672) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 9150422824656682041388) (lf 11879702673) (lf 11879702673)) (node (lf 16711885013) (lf 7231916391796985692180) (lf 16711885013) (lf 16711885013)) (lf 3162431)) (node (node (lf 14563942553) (lf 819738703521300504) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 136347898544180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 6494001601647080685604) (lf 15638241477) (lf 15638241477)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 1008901984982138926) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1117009263874179100) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 792721504474628104) (lf 44535120437257) (lf 44535120437257)) (lf 16712114389)) (node (node (lf 13624500363) (lf 837748699420655632) (lf 13624500363) (lf 13624500363)) (node (lf 846773498580123812) (lf 9150368779262130241576) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206673) (lf 7010609501709550452748) (lf 15101206673) (lf 15101206673)) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 1008889885857382424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1089971177395601554) (lf 837765192095268910) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608356753915930) (lf 765702107344224292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457359)) (node (node (lf 10478164998020038606868) (lf 756691601501437980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216705583) (lf 8265042167208377647162) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577847527) (lf 8560136017098110894116) (lf 16577847527) (lf 16577847527)) (lf 1008913528579162128))) (node (node (node (lf 7231862348606289805445) (lf 136347495456820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289445) (lf 7379472335485979164702) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 7674638242969750470664) (lf 1663051) (lf 1663051)) (lf 16712114409)) (node (node (lf 43431850270727) (lf 7822176171160722800656) (lf 43431850270727) (lf 43431850270727)) (node (lf 61027123585063) (lf 837761898123837480) (lf 61027123585063) (lf 61027123585063)) (node (lf 1098995421161226388) (lf 1071944681774759950) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195173)) (node (node (lf 83418980840616371454885892) (lf 7822176175558769311768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 837765196658720814) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 792727003643379754) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 954855485616750620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911243935) (lf 1117015861346893920) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474212521) (lf 7010609516003201613862) (lf 128108474212521) (lf 128108474212521)) (lf 1116999920173121560))) (node (node (node (lf 40133852274697) (lf 1116994973108994106) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 86869874737182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 9002947931467330224136) (lf 61028197556295) (lf 61028197556295)) (lf 16779215036)) (node (node (lf 6420178585566483398790) (lf 9150368766067990708240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 819749693805723692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1630359) (lf 765699907515662356) (lf 1630359) (lf 1630359)) (lf 3326257)) (node (node (lf 10671546503) (lf 7822203197156533583896) (lf 10671546503) (lf 10671546503)) (node (lf 2039991) (lf 954865381221548084) (lf 2039991) (lf 2039991)) (node (lf 1892547) (lf 846774597218435122) (lf 1892547) (lf 1892547)) (lf 3162479)) (node (node (lf 1351843) (lf 837765192095219740) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 104464342835262) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 855777394937020458) (lf 1957999) (lf 1957999)) (lf 136350381572124)))) (node (node (node (node (lf 1204359) (lf 927848737165393964) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 927843783054671900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 1071972722408276028) (lf 13490512007) (lf 13490512007)) (node (lf 15570960560) (lf 9002857882564526833714) (lf 15570960560) (lf 15570960560))) (node (node (lf 7379454317793297612932) (lf 684626311687372816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 6715389554328785485864) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573321) (lf 6494019602851450667020) (lf 123709085573321) (lf 123709085573321)) (lf 3457291)) (node (node (lf 88520417992841) (lf 954842294296150032) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879686289) (lf 9150485875051465343020) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 6936777493816350752788) (lf 15101272217) (lf 15101272217)) (lf 3178821)) (node (node (lf 2080612379) (lf 9150422813661565763608) (lf 2080612379) (lf 2080612379)) (node (lf 33539064504365) (lf 9150422830154240180278) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369543845) (lf 6936741473815424745508) (lf 15369543845) (lf 15369543845)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 95668451393582) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 136347898544156) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 6125057697579801018376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8121147447)) (node (node (lf 24740957921293) (lf 1116971880478375952) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 954855485616848936) (lf 1433647) (lf 1433647)) (node (lf 1990867) (lf 846753703007846412) (lf 1990867) (lf 1990867)) (lf 3375389)) (node (node (lf 10403094675) (lf 711652307498156056) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 1116988373152989230) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056395) (lf 855774099891798052) (lf 2056395) (lf 2056395)) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 837756396002066460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 954865384040333370) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 855774096402137124) (lf 15503777959) (lf 15503777959)) (lf 878288798956634136))) (node (node (node (lf 2617368583) (lf 837769597188259894) (lf 2617368583) (lf 2617368583)) (node (lf 11879653513) (lf 774706005782396958) (lf 11879653513) (lf 11879653513)) (node (lf 13893197963) (lf 7010609499510527197192) (lf 13893197963) (lf 13893197963)) (lf 2056315)) (node (node (lf 25840603750411) (lf 6420241635954756255760) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 9150512894450206359592) (lf 97318524510375) (lf 97318524510375)) (node (lf 729111) (lf 7010528438015769264142) (lf 729111) (lf 729111)) (lf 3162407)) (node (node (lf 954846693886673028) (lf 774702702281457688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 954858786970566702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709958062288) (lf 882798996190953514) (lf 123709958062288) (lf 123709958062288)) (lf 3473761)) (node (node (lf 10805829785) (lf 783720896249823260) (lf 10805829785) (lf 10805829785)) (node (lf 12819341489) (lf 1004406080392364044) (lf 12819341489) (lf 12819341489)) (node (lf 1925227) (lf 846767996659007526) (lf 1925227) (lf 1925227)) (lf 107214061027356))) (node (node (node (lf 79791760605864921497911300) (lf 1117002671837872200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 8264961087021922041886) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 6272559594774731063308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 115457101795695841518534718)) (node (node (lf 7600842271574514024582) (lf 954842291477315600) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 1008900880973856812) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510288981) (lf 855771900063236116) (lf 6510288981) (lf 6510288981)) (lf 3506485)) (node (node (lf 1261021641035644936) (lf 819738698689445912) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136351657033880) (lf 954873077803057204) (lf 136351657033880) (lf 136351657033880)) (node (lf 1597603) (lf 855787294031331388) (lf 1597603) (lf 1597603)) (lf 3482023)) (node (node (lf 1351717) (lf 95665967710236) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1004406082002976804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503516619794991923246) (lf 7231925414389403238448) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 878301993499017246)))) (node (node (node (node (lf 1335435) (lf 94568939765804) (lf 1335435) (lf 1335435)) (node (lf 127005338427527) (lf 102263037575196) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 8560172059089269456956) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 9150269686876188377104) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 8264916056523206393896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448465) (lf 765688909715030028) (lf 14027448465) (lf 14027448465)) (lf 3326221)) (node (node (lf 97316510998665) (lf 774702701744455704) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450129) (lf 927836089694666796) (lf 1450129) (lf 1450129)) (node (lf 761931) (lf 7231970434992514236436) (lf 761931) (lf 761931)) (lf 3342661)) (node (node (lf 3959676955) (lf 900803496814116888) (lf 3959676955) (lf 3959676955)) (node (lf 1548475) (lf 7822347328837284118582) (lf 1548475) (lf 1548475)) (node (lf 7047274535) (lf 7010555471708161441828) (lf 7047274535) (lf 7047274535)) (lf 107212047613968))) (node (node (node (lf 11074084997) (lf 113262784528436) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 6715371534432717832222) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 6494001586253917896712) (lf 128107132035209) (lf 128107132035209)) (lf 16577880247)) (node (node (lf 9731940491) (lf 6715326490739862650896) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994343) (lf 6863008542915004121128) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632900) (lf 1098955282677858316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522845)) (node (node (lf 1220629) (lf 8264852997332330070040) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 8264961095818015064110) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321749) (lf 90170691780644) (lf 6510321749) (lf 6510321749)) (lf 3359063)) (node (node (lf 86441664369572064459407374) (lf 1008893184392282140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11732696719070564040734) (lf 8265096218100487585864) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13282128667113555558440) (lf 7010528451209908797478) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212584681496))) (node (node (node (lf 11208302727) (lf 1116999922186387510) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8264925058224903012382) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 846751503984590856) (lf 114362766885004) (lf 114362766885004)) (lf 2056427)) (node (node (lf 87420906365063) (lf 7379472327789397770256) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 6715398563727063498796) (lf 131403519221927) (lf 131403519221927)) (node (lf 974871) (lf 7010609502809062080526) (lf 974871) (lf 974871)) (lf 3309863)) (node (node (lf 116558434312324) (lf 7600833261072361553944) (lf 116558434312324) (lf 116558434312324)) (node (lf 12282388647) (lf 837769590141796404) (lf 12282388647) (lf 12282388647)) (node (lf 876647) (lf 801737501433020464) (lf 876647) (lf 876647)) (lf 3211625)) (node (node (lf 10805780625) (lf 900814488306286620) (lf 10805780625) (lf 10805780625)) (node (lf 12819243169) (lf 116009215361044) (lf 12819243169) (lf 12819243169)) (node (lf 16040943787) (lf 7231916403891613597738) (lf 16040943787) (lf 16040943787)) (lf 107214597963804))) (node (node (node (lf 110512261111943) (lf 1117005970372755534) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538124898341) (lf 8264979101420431556638) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 765699906978791436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3252619)) (node (node (lf 44531361898509) (lf 6863008529720864587792) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369121227842879528) (lf 7379517379178834346028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510288969) (lf 6567779561946705330196) (lf 6510288969) (lf 6510288969)) (lf 3424567)) (node (node (lf 1261056275853262856) (lf 954846689523826712) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550665754) (lf 1008919572671742004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 103364831313980) (lf 7047258181) (lf 7047258181)) (lf 3424633)) (node (node (lf 88255274414891845003001860) (lf 113254932578332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 1004406082137194534) (lf 15369576645) (lf 15369576645)) (node (lf 16040943791) (lf 7231970450385677025328) (lf 16040943791) (lf 16040943791)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870334661230632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 837769590141796380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377182341) (lf 122607358541872) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927441) (lf 9002857881465015205936) (lf 16040927441) (lf 16040927441))) (node (node (lf 110512261111941) (lf 116559172321364) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 9150539910550412492830) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 1044923083876270092) (lf 53331750412361) (lf 53331750412361)) (lf 3482023)) (node (node (lf 44533509398537) (lf 8264979093723850162192) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 7600896322462261133356) (lf 11879702701) (lf 11879702701)) (node (lf 8120901657) (lf 765693307761541140) (lf 8120901657) (lf 8120901657)) (lf 3440955)) (node (node (lf 10268893321) (lf 7822239225953552613400) (lf 10268893321) (lf 10268893321)) (node (lf 105015911211163) (lf 116556688949300) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852564517) (lf 104464342941758) (lf 7852564517) (lf 7852564517)) (lf 3187075))) (node (node (node (lf 1089541) (lf 837765199141748782) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1117005965339246620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712114419) (lf 8781695117560772362300) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624254603) (lf 783705503086903312) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 6862972514117985091624) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206729) (lf 792710507479302156) (lf 15101206729) (lf 15101206729)) (lf 3277077)) (node (node (lf 114909770817673) (lf 900803493189877784) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 1008900882987483180) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007691) (lf 9002866873271107174420) (lf 1007691) (lf 1007691)) (lf 3457353)) (node (node (lf 33537050976269) (lf 9150593950447406153752) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 1008906380545622070) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798375) (lf 7010609514903689986084) (lf 16577798375) (lf 16577798375)) (lf 878301992559493136))) (node (node (node (lf 11074183301) (lf 123158389325876) (lf 11074183301) (lf 11074183301)) (node (lf 15637749927) (lf 774706000816341022) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 7674611221371986198536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13872496543863466164312)) (node (node (lf 774698310208405636) (lf 6346436645261274316816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 7822257249148155150376) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109380) (lf 792721504877281294) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3490079)) (node (node (lf 46731190542357) (lf 756688303771942936) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950764785700) (lf 7822257252446690033710) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1040479) (lf 846768000148668454) (lf 1040479) (lf 1040479)) (lf 3359067)) (node (node (lf 105014032031887) (lf 92362466721820) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 9150593983432754987092) (lf 12819292319) (lf 12819292319)) (node (lf 16712016101) (lf 6936777503711955402790) (lf 16712016101) (lf 16712016101)) (lf 954870333587488792))) (node (node (node (lf 13745036271623) (lf 954870335869190202) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361732267) (lf 954849988058710046) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523139655) (lf 8560226073697495678984) (lf 44535523139655) (lf 44535523139655)) (lf 2048244)) (node (node (lf 96217938911367) (lf 6862972500923845558288) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 8264925065921484406828) (lf 131404458746027) (lf 131404458746027)) (node (lf 2023641) (lf 7674701296663068655630) (lf 2023641) (lf 2023641)) (lf 3178801)) (node (node (lf 3691241495) (lf 783709901536215064) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 100064014286900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 1044931881311469616) (lf 1876163) (lf 1876163)) (lf 3244397)) (node (node (lf 319523) (lf 94566456066076) (lf 319523) (lf 319523)) (node (lf 565315) (lf 96767761440816) (lf 565315) (lf 565315)) (node (lf 1639370194860933164) (lf 7231970447087142141994) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 116561319460892)))) (node (node (node (node (lf 1335429) (lf 107213926858796) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 1116992771199516700) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 116011094081596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857454665904) (lf 882802291236175920) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 6198790635083801870468) (lf 684626310076760080) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 1116979577463177246) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448521) (lf 6936714439023520940044) (lf 14027448521) (lf 14027448521)) (lf 3227913)) (node (node (lf 88520417992845) (lf 9150485859658302554128) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450159) (lf 837764097147093036) (lf 1450159) (lf 1450159)) (node (lf 14564368537) (lf 7674638249566820237332) (lf 14564368537) (lf 14564368537)) (lf 3277119)) (node (node (lf 14563877001) (lf 7600896311467144855576) (lf 14563877001) (lf 14563877001)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 6936723459416915230756) (lf 15638241445) (lf 15638241445)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 1008913530592428078) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 116556688949276) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 846764700003172360) (lf 48933166948361) (lf 48933166948361)) (lf 16443547861)) (node (node (lf 1155085) (lf 900799095143366672) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 783718702595293224) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 696403) (lf 7231970430594467725324) (lf 696403) (lf 696403)) (lf 3473689)) (node (node (lf 7674638256168252850312) (lf 1116976278524887064) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089973376418857106) (lf 900815587817979950) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2056415) (lf 792723705108496420) (lf 2056415) (lf 2056415)) (lf 3490127)) (node (node (lf 10478164998020038606860) (lf 774706000279355420) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823216705567) (lf 9150485882748046737466) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040911047) (lf 846766897147379748) (lf 16040911047) (lf 16040911047)) (lf 1116999919636250640))) (node (node (node (lf 1006706695) (lf 136352529055796) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 7822194193255813709854) (lf 11342749833) (lf 11342749833)) (node (lf 7181295691) (lf 8560081958509419560968) (lf 7181295691) (lf 7181295691)) (lf 16712114393)) (node (node (lf 25840603766799) (lf 8264898028930557345808) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 7600959370658021179432) (lf 61026049777679) (lf 61026049777679)) (node (lf 778329) (lf 6936714440123032567822) (lf 778329) (lf 778329)) (lf 3227941)) (node (node (lf 117108257235091) (lf 9150341748868272947224) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 9150512897748741242926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826975) (lf 801734202898137130) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 8191210140627843104910) (lf 1008898681950502940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015642808479) (lf 846751502306869256) (lf 105015642808479) (lf 105015642808479)) (node (lf 16712016073) (lf 7231970444888118886438) (lf 16712016073) (lf 16712016073)) (lf 107212585287704))) (node (node (node (lf 40134926016521) (lf 1116999922454822970) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 6863008537417445982238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197523471) (lf 6936615359831718608908) (lf 61028197523471) (lf 61028197523471)) (lf 1999036)) (node (node (lf 7600842263877932630150) (lf 783705508455759888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 837764092583641132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2023575) (lf 792721505279934484) (lf 2023575) (lf 2023575)) (lf 3162419)) (node (node (lf 12282224791) (lf 8264925054926368129048) (lf 12282224791) (lf 12282224791)) (node (lf 1384601) (lf 1008908577555300404) (lf 1384601) (lf 1384601)) (node (lf 1990891) (lf 855781796473192498) (lf 1990891) (lf 1990891)) (lf 3244399)) (node (node (lf 1368227) (lf 927837185984806940) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 14966587500) (lf 1663171) (lf 1663171)) (node (lf 69826438324303) (lf 882798992701292586) (lf 69826438324303) (lf 69826438324303)) (lf 136352529055772)))) (node (node (node (node (lf 1335431) (lf 1008900885470511148) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 954865381221548060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 1071979319478042684) (lf 15503843527) (lf 15503843527)) (node (lf 1990771) (lf 7674701321951836094524) (lf 1990771) (lf 1990771))) (node (node (lf 7379454317793767399558) (lf 6715299469142098378768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 6862963506918730334248) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 6936741460621285212172) (lf 14027448521) (lf 14027448521)) (lf 3178765)) (node (node (lf 114908697059465) (lf 1116971880881782800) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879653521) (lf 900814491930394668) (lf 11879653521) (lf 11879653521)) (node (lf 16711885001) (lf 7010564470111323176980) (lf 16711885001) (lf 16711885001)) (lf 3195205)) (node (node (lf 3959660571) (lf 837753102030815256) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 837769594705231926) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 107214597963828) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 6346436652957855711262) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 6493992579054663139336) (lf 128107132035271) (lf 128107132035271)) (lf 8523800631)) (node (node (lf 9887652990688889487364) (lf 79173293146128) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 1008898681950601256) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728659) (lf 8781496932788888633356) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 12013707411) (lf 6715326495137909162008) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 95665967759406) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 882795697656070180) (lf 1663131) (lf 1663131)) (lf 3424597)) (node (node (lf 10551960982613777399830) (lf 900806791724777500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216607263) (lf 9150593969139103825978) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266164902) (lf 1071946878650515492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 783715955561054232))) (node (node (node (lf 4765048839) (lf 878304194132918326) (lf 4765048839) (lf 4765048839)) (node (lf 15637815465) (lf 783713200071098398) (lf 15637815465) (lf 15637815465)) (node (lf 14027415693) (lf 7231970428395444469768) (lf 14027415693) (lf 14027415693)) (lf 8523833459)) (node (node (lf 25840603750407) (lf 774698304234946576) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510351) (lf 927833890671411240) (lf 97318524510351) (lf 97318524510351)) (node (lf 680007) (lf 6936768483318561112078) (lf 680007) (lf 680007)) (lf 3211559)) (node (node (lf 116558434312338) (lf 6715389545532692463640) (lf 116558434312338) (lf 116558434312338)) (node (lf 11437512784544503578646) (lf 9150593962542034059310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709958062240) (lf 1044928582776586282) (lf 123709958062240) (lf 123709958062240)) (lf 3490145)) (node (node (lf 10805829777) (lf 94561490010140) (lf 10805829777) (lf 10805829777)) (node (lf 12819341473) (lf 855760900584882188) (lf 12819341473) (lf 12819341473)) (node (lf 7449976939) (lf 8781496947082539794470) (lf 7449976939) (lf 7449976939)) (lf 10939170844))) (node (node (node (lf 79791760605869319544422404) (lf 109964250038344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 9150404802561591132190) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967695) (lf 6493920523659648335884) (lf 131405666967695) (lf 131405666967695)) (lf 8523817057)) (node (node (lf 1187857) (lf 1008885487811067920) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 1116987273641361452) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973385289) (lf 1044923084413141012) (lf 5973385289) (lf 5973385289)) (lf 3522869)) (node (node (lf 10330573011789929414664) (lf 837753097467363352) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 1008916274136809524) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 882808891795603516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 29140078370853) (lf 100059182432284) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 122606553235492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503584176538449985582) (lf 801737497943359536) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 927848736225869854)))) (node (node (node (node (lf 1597579) (lf 107213927465004) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1008916274136809500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 6936615357632695353352) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846315699) (lf 882808888305942588) (lf 16846315699) (lf 16846315699))) (node (node (lf 80396297311661228071944203) (lf 684626316653428752) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318390292621) (lf 9150359772062875484200) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712329) (lf 9002776796880513089548) (lf 1712329) (lf 1712329)) (lf 3440913)) (node (node (lf 114908697043081) (lf 783709901133414424) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 1007709) (lf 846758101054357524) (lf 1007709) (lf 1007709)) (lf 3162439)) (node (node (lf 10671579283) (lf 9150512885654113337368) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 8265096208204882935862) (lf 12685107373) (lf 12685107373)) (node (lf 7986864231) (lf 8560081973902582349860) (lf 7986864231) (lf 7986864231)) (lf 878288798419763216))) (node (node (node (lf 13221568645) (lf 116561319460916) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 6862945487022662680606) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 6936723444023752441864) (lf 128107668906121) (lf 128107668906121)) (lf 1117028513516142774)) (node (node (lf 95117487743109) (lf 6862900443329807499280) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 7822239234749645635624) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 6936642382528994508814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3359007)) (node (node (lf 15944596496403) (lf 9150296712871999160344) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299813) (lf 9150404811357684154414) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321693) (lf 1071946882005975076) (lf 6510321693) (lf 6510321693)) (lf 3424599)) (node (node (lf 88521357615247) (lf 1116979577059786780) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325111) (lf 9150539933640156676168) (lf 12819325111) (lf 12819325111)) (node (lf 16712016103) (lf 6936768496512700645414) (lf 16712016103) (lf 16712016103)) (lf 878301993096364056))) (node (node (node (lf 11208351879) (lf 107214598553654) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 9150368773764572102686) (lf 32438747504683) (lf 32438747504683)) (node (lf 13960298636) (lf 8781496930589865377800) (lf 13960298636) (lf 13960298636)) (lf 2056379)) (node (node (lf 96217938927759) (lf 7822194185559232315408) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 6862972516317008347180) (lf 105015105904807) (lf 105015105904807)) (node (lf 103367511432038938879508502) (lf 7231970431693979353102) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326247)) (node (node (lf 1237015) (lf 7822194189957278826520) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 927841584031383604) (lf 12282388631) (lf 12282388631)) (node (lf 106994141370981130044981282) (lf 846773497706807344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 15100813465) (lf 927836086473162780) (lf 15100813465) (lf 15100813465)) (node (lf 1548465) (lf 122606285127700) (lf 1548465) (lf 1548465)) (node (lf 16846250155) (lf 792727000153718826) (lf 16846250155) (lf 16846250155)) (lf 102265520603164))) (node (node (node (lf 84122371432581) (lf 113262784921678) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 9150422816960100646942) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 792721504743063564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3260675)) (node (node (lf 26939175854089) (lf 7822239221555506102288) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 7822239236948668891180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967257) (lf 6936714443421567451156) (lf 8120967257) (lf 8120967257)) (lf 3506487)) (node (node (lf 1261056275853246472) (lf 1008889885857579032) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550600218) (lf 1117005965339246644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1098981673909780540) (lf 7047258149) (lf 7047258149)) (lf 3449251)) (node (node (lf 95119098552453) (lf 116553870114844) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490495621) (lf 950362887279837232) (lf 13490495621) (lf 13490495621)) (node (lf 16040911055) (lf 7674692308155511570480) (lf 16040911055) (lf 16040911055)) (lf 107212987940894))))) (node (node (node (node (node (lf 1106053) (lf 1008913530189774888) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 900819985864507420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 855781791305809970) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638077617) (lf 7231979457584931782704) (lf 15638077617) (lf 15638077617))) (node (node (lf 92919001391241) (lf 1117015865977405536) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350181) (lf 954849990877544478) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 87970326347788) (lf 44535523123217) (lf 44535523123217)) (lf 3514795)) (node (node (lf 10035389073414974177288) (lf 9150422809263519252496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879702701) (lf 7822257251347178405932) (lf 11879702701) (lf 11879702701)) (node (lf 15101272277) (lf 6936768486617095995412) (lf 15101272277) (lf 15101272277)) (lf 3506491)) (node (node (lf 10268876937) (lf 8264961083723387158552) (lf 10268876937) (lf 10268876937)) (node (lf 138001528610987) (lf 1117015860944044084) (lf 138001528610987) (lf 138001528610987)) (node (lf 6778560549) (lf 1071961175657136190) (lf 6778560549) (lf 6778560549)) (lf 3219847))) (node (node (node (lf 872488965) (lf 878304193596047406) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 113258154016796) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 738678308946083848) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662549) (lf 1071960072790048828) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 79168327090192) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 7379481348182792060968) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 9002803818478277361676) (lf 123709085524113) (lf 123709085524113)) (lf 3375385)) (node (node (lf 6493974569610265067656) (lf 927825091356753944) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 837769598262853778) (lf 1116987274044571692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 614427) (lf 9003083046053221351444) (lf 614427) (lf 614427)) (lf 3359055)) (node (node (lf 10478020865789331144716) (lf 1008889887871205400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 1116992771602710582) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257863) (lf 7231970443788607258660) (lf 15638257863) (lf 15638257863)) (lf 837759150552727568))) (node (node (node (lf 13221666949) (lf 136347495333923) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 6715389548831227346974) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 6936768480020026228744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712130805)) (node (node (lf 1171471) (lf 6862945479326081286160) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 8264979106917989695528) (lf 61026049810471) (lf 61026049810471)) (node (lf 972894631594852500) (lf 846764700405825550) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522847)) (node (node (lf 46732801155093) (lf 6715371531134182948888) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785684) (lf 8264979110216524578862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778271) (lf 855775199403425830) (lf 778271) (lf 778271)) (lf 3391835)) (node (node (lf 105014031999119) (lf 819747494782369820) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 1008922873220038740) (lf 12819226783) (lf 12819226783)) (node (lf 15638241481) (lf 7010564480006927826982) (lf 15638241481) (lf 15638241481)) (lf 1008913529116033048))) (node (node (node (lf 13745036271621) (lf 1008908582051905594) (lf 13745036271621) (lf 13745036271621)) (node (lf 6862972516324592599178) (lf 1008893184392462366) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139599) (lf 936823496532164616) (lf 44535523139599) (lf 44535523139599)) (lf 16779215036)) (node (node (lf 113810124955783) (lf 7822203192758487072784) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971407) (lf 9150368781461153497132) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777815) (lf 8781505941087655018510) (lf 1777815) (lf 1777815)) (lf 3211569)) (node (node (lf 10671562903) (lf 6715398552731947221016) (lf 10671562903) (lf 10671562903)) (node (lf 1499305) (lf 900822184887795764) (lf 1499305) (lf 1499305)) (node (lf 1925351) (lf 96767761547312) (lf 1925351) (lf 1925351)) (lf 3309933)) (node (node (lf 352291) (lf 95661001654300) (lf 352291) (lf 352291)) (node (lf 581699) (lf 122607358967856) (lf 581699) (lf 581699)) (node (lf 1639370194860933164) (lf 8560136020396645777450) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 123156241842204)))) (node (node (node (node (lf 1597573) (lf 837764099630121004) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 100064014286876) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893181639) (lf 103361341546556) (lf 13893181639) (lf 13893181639)) (node (lf 15973613744) (lf 1098975073887158320) (lf 15973613744) (lf 15973613744))) (node (node (lf 7379382255801213173892) (lf 5829855753602429288464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 6420241649148895789096) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101206735) (lf 738667311950757900) (lf 15101206735) (lf 15101206735)) (lf 3293449)) (node (node (lf 97316511015053) (lf 8265096187314162008080) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686313) (lf 7822320301741961707564) (lf 11879686313) (lf 11879686313)) (node (lf 15101272265) (lf 792714905525813268) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 7822257240352062128152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227824150619963546) (lf 7822257256844736544822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 8560036937906308562980) (lf 16443547845) (lf 16443547845)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 1116988376039227438) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1117015860944044060) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 855771899257929736) (lf 57729259970569) (lf 57729259970569)) (lf 1117027414004498644)) (node (node (lf 15944059559947) (lf 954842291477118992) (lf 15944059559947) (lf 15944059559947)) (node (lf 846771849111306380) (lf 819747494782468136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745107) (lf 7674692288364302270476) (lf 1745107) (lf 1745107)) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 83571339657240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (node (lf 2056403) (lf 801730904363253796) (lf 2056403) (lf 2056403)) (lf 3539279)) (node (node (lf 10478164998020038557708) (lf 86864908501020) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638307647519) (lf 8265096210403906191418) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 8781496945983028166692) (lf 16040911015) (lf 16040911015)) (lf 107212048416784))) (node (node (node (lf 2617319431) (lf 10939777076) (lf 2617319431) (lf 2617319431)) (node (lf 15637749925) (lf 8264916051025648255006) (lf 15637749925) (lf 15637749925)) (node (lf 1695947) (lf 6936777487219280986120) (lf 1695947) (lf 1695947)) (lf 16712016089)) (node (node (lf 43432789811215) (lf 9150341744470226436112) (lf 43432789811215) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 7822320299542938452008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 729159) (lf 6936723447322287325198) (lf 729159) (lf 729159)) (lf 3309861)) (node (node (lf 117108257235077) (lf 756688308737998872) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161703) (lf 8265096203806836424750) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843297) (lf 846770199171924010) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 8191210140627843072142) (lf 1116985074618007580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 860289795624386718) (lf 855758701561626632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638012073) (lf 7674692302657953431590) (lf 15638012073) (lf 15638012073)) (lf 107212987154460))) (node (node (node (lf 40134926082057) (lf 107214866989114) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 7379517371482252951582) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100948774286038799349235726) (lf 7010402336126691033100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523833455)) (node (node (lf 7600842271574581174410) (lf 819734300642934800) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715651726) (lf 900814488306352172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002143725928598) (lf 801728704534691860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3309875)) (node (node (lf 6715326495144419672198) (lf 9150368770466037219352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2039977) (lf 1116994970222805044) (lf 2039977) (lf 2039977)) (node (lf 1925315) (lf 97867273175090) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 1400995) (lf 1008901980485435420) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1004399484933111844) (lf 1613893) (lf 1613893)) (node (lf 69826438094895) (lf 1098971775352274986) (lf 69826438094895) (lf 69826438094895)) (lf 13087260700)))) (node (node (node (node (lf 1597575) (lf 1116987276527599660) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1008908577555300380) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165191) (lf 720652915320127496) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 855787290541670460) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379454317793767399556) (lf 6862873421732043227152) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 7379472340983537303592) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858284177) (lf 7010528436916257636364) (lf 114912858284177) (lf 114912858284177)) (lf 3195149)) (node (node (lf 114909770817679) (lf 711652306021744664) (lf 114909770817679) (lf 114909770817679)) (node (lf 1450153) (lf 7822347323339725979692) (lf 1450153) (lf 1450153)) (node (lf 14564270233) (lf 9002812830075578630164) (lf 14564270233) (lf 14564270233)) (lf 3227973)) (node (node (lf 2080595987) (lf 7822320290746845429784) (lf 2080595987) (lf 2080595987)) (node (lf 33539064438813) (lf 9150485880549023481910) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 765702103854563364) (lf 7449944167) (lf 7449944167)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 102265520603188) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 6420223629252828135454) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 6936714436824497684488) (lf 128106595131529) (lf 128106595131529)) (lf 16712130791)) (node (node (lf 9887652997285959254020) (lf 6346391609265000529936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189349391) (lf 1116985074618105896) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 7674701295563557027852) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 12013723795) (lf 6862900447727854010392) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 6863008546213539004462) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056347) (lf 936838893184614436) (lf 2056347) (lf 2056347)) (lf 3490133)) (node (node (lf 10551960982613777399822) (lf 927828389891653660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11732696719070832541742) (lf 1008908579568877626) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1908841) (lf 6494019617145101828134) (lf 1908841) (lf 1908841)) (lf 878297595049787416))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 6715398556030482104350) (lf 15637749897) (lf 15637749897)) (node (lf 14027366541) (lf 7674692286165279014920) (lf 14027366541) (lf 14027366541)) (lf 8523833403)) (node (node (lf 43433863667727) (lf 6715389541134645952528) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221931) (lf 8265096200508301541416) (lf 131403519221931) (lf 131403519221931)) (node (lf 679959) (lf 7010555459613533536270) (lf 679959) (lf 679959)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 6862963498122637312024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 1008901982499110958) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709957996704) (lf 93469226663978) (lf 123709957996704) (lf 123709957996704)) (lf 3514795)) (node (node (lf 123705863954577) (lf 819749693805658140) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564849) (lf 122604942622732) (lf 1564849) (lf 1564849)) (node (lf 7315742763) (lf 6936768498711723900970) (lf 7315742763) (lf 7315742763)) (lf 13086654492))) (node (node (node (lf 84122371432583) (lf 954876383787122766) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 819742002056183838) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717199) (lf 666609717912698892) (lf 131405532717199) (lf 131405532717199)) (lf 3162371)) (node (node (lf 9346855575561) (lf 1116971880478572560) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 94566456131628) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120901717) (lf 87970863218708) (lf 8120901717) (lf 8120901717)) (lf 3359031)) (node (node (lf 1261056275853262868) (lf 900803493190074392) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 33539064487979) (lf 1117002666804314164) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 936852087324147772) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 88253503491431971867082756) (lf 102258474123292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 950356289538883622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538181550126) (lf 9002812845468741419056) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954870333990141982)))) (node (node (node (node (lf 1335443) (lf 95668450787374) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1117002666804314140) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 7674485120582419595272) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056519836713138) (lf 8781532987974186729532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 711647907975233552) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 774711503340535848) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 6936768482219049484300) (lf 14027399313) (lf 14027399313)) (lf 3457297)) (node (node (lf 97317584773261) (lf 83566373601304) (lf 97317584773261) (lf 97317584773261)) (node (lf 32439284441139) (lf 9150539918246993887276) (lf 32439284441139) (lf 32439284441139)) (node (lf 761883) (lf 9002857866071852417044) (lf 761883) (lf 761883)) (lf 3342663)) (node (node (lf 10671579275) (lf 8265096191712208519192) (lf 10671579275) (lf 10671579275)) (node (lf 1548461) (lf 9150539923744552026166) (lf 1548461) (lf 1548461)) (node (lf 7449927751) (lf 792723701618835492) (lf 7449927751) (lf 7449927751)) (lf 878294295977984016))) (node (node (node (lf 10000375941) (lf 123151745187875) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 9150341752166807830558) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 7674593206973476683784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2039929)) (node (node (lf 9731940485) (lf 7822131135164449013776) (lf 9731940485) (lf 9731940485)) (node (lf 61026184060967) (lf 9150404808059149271080) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 7010429358823966933006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3408159)) (node (node (lf 29139004465171) (lf 711652312464211992) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325524299797) (lf 819750798149206062) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241820701) (lf 1098968479770247204) (lf 6241820701) (lf 6241820701)) (lf 3473751)) (node (node (lf 88521357582479) (lf 86869874556956) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 954873080621727816) (lf 12819325103) (lf 12819325103)) (node (lf 15638257865) (lf 7010555472807673069606) (lf 15638257865) (lf 15638257865)) (lf 837759151089598488))) (node (node (node (lf 11208417415) (lf 900822190994817082) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 783713205037154334) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13557596300) (lf 7674701293364533772296) (lf 13557596300) (lf 13557596300)) (lf 16846315707)) (node (node (lf 113810124972175) (lf 8264916043329066860560) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 7379481350381815316524) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777875) (lf 8560136005003482988558) (lf 1777875) (lf 1777875)) (lf 3162411)) (node (node (lf 2080579607) (lf 8264916047727113371672) (lf 2080579607) (lf 2080579607)) (node (lf 12819292327) (lf 954863182198259764) (lf 12819292327) (lf 12819292327)) (node (lf 1892581) (lf 855780696961564720) (lf 1892581) (lf 1892581)) (lf 3342697)) (node (node (lf 15100813457) (lf 954857684640038940) (lf 15100813457) (lf 15100813457)) (node (lf 1548449) (lf 116009483894820) (lf 1548449) (lf 1548449)) (node (lf 15772246187) (lf 9002803834970951778346) (lf 15772246187) (lf 15772246187)) (lf 107214866432028))) (node (node (node (lf 92918464454789) (lf 1008922875703066708) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 837756400565698590) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 846764700271607820) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3293443)) (node (node (lf 44533509398543) (lf 9150404794865009737744) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369121227842879504) (lf 8264961094718503436332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510288921) (lf 9002749779680795328532) (lf 6510288921) (lf 6510288921)) (lf 3522871)) (node (node (lf 10268893333) (lf 1116976278525083672) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 113258154016820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852630117) (lf 882809991307231294) (lf 7852630117) (lf 7852630117)) (lf 3473785)) (node (node (lf 774711505958748292) (lf 123151745187868) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111478853765) (lf 1004406082808283184) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911023) (lf 8560136023695180660784) (lf 16040911023) (lf 16040911023)) (lf 774711505823563816))))))
set_option maxRecDepth 524288 in
private def p24551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5140bb4ecb9d8a2a6c764c5490aa93b1e3198e309d83270435a8a9d15263b047628a9b0a26141c4a08a9902c214fc0a28e8b0c462a42762c6b5153a3b0e33a8a9e895712ac2ab4ec1953e1534760855515353b0635a867515393afe18f838a9d7b171474a85749d730e6c75c4ea980d605d274ac65b0cc908062c682009c6715347194e5989f6122c2a84e33878238ca363c7110d8d1ad635a89c09c231b041aa86fb8efa1bea39ac7510d571df435546b586d62a4c5488a9f0e6a1ffc35a8a9b0a9239640ec83df07b228d433383b30cba196454a8329063e0e5470846b586e22504754836b1526058439a853d09fe05dc35487890d6a3a543364ebb8a92144475b4eb98cba199a75bc4a10aa53ad626e86a70f1a1cea759c3330f1a1bdc1aa4eb182c20e947574e879d0e1af2757c4ff0a82066c756c09703693aae1e88cf09d530dc4548814312813a9e06f847a9d4b12bc26444c587f21312751c4af09891d563ab8754826b04d41934ea183563a7e73e86a89d3b064c0af8e7b0369025e71e8176812b025400380969d0b12b47424e878f1a1d32741c54d078a05b40e5473593823a1c1b889410e6a2a540ca86210c562a6454884ad029213e425f83951d053a1e29f8e869d37067c06c81c89d1713e42568e8a8dff1c4437f478b8f1a1e2a74cc5cd0c253a5e07b81a88e6b1cd4749c65d0cd13a3e1e4816d1c651cd639a8e878c562a6239ac3910c423a3c39a8a9b1d0e28d40ec8e589d0f2704749853f095a064c74184bf09f225040ee8e588e6b270429f84ad0c4213cc39a8e87097d1cd64e0853f0e6a1df435b8e931d2b0e440d5819507362a52749c14506e22502747c9c10a7e12b41c886210a9a152451a8a9b032613cc7478e849d231df439a4e8f9d0e2702746c7890f1d3a2e25f81771d131ccc3c486a89d0f05245484e85897e3a0e39a877d0d6e06aa740c6250c5215d2362c7570d8939fe72781aa9cfb1e2435a4e7b835639e635e878d0d6539de27f85509ceb067c0e541f9806a07e22d9c3f9098d16c62d985b109dd319e0f685b318cd39ce3c0876d8eae1aba151c1ef01460a8c13646d78dae19c43ba876d0be139c62c18c689837306c36542618b5e176c13082248d9b156c2f243f787ca0fda2f3c6cd0eea1d942f34e6383e2186419547198e961c6272ec6d30d9138e6310866c9c5716942ba44138826008a635c3e509720fd2634c5d50bc5319e03082228d2f1e1c34b4c658f1a1dda33bc67700091d6616f805d04d6159c11242c185820bea04dc7590135318e2ee853898971dd43b246ed8082081e0f582068cf307ac715409b8cf2026a358c7850dd91a2634486b0984b14cc22e409b813630943364c4598361d8a612cc5108c207fe0f58041055207fa60fc05d0441306e3c386e68137026c10a82a10b2207ac6128204842b164405bc1eb0401026e2c881eb0402164405b81eb01360ab402082048137311463385d7183e079c1548c511836318c04d85810429307e62280b71896397415b8c6500ba307a632cc45016e312c0f582b31cba0ae411085af18d1085610a825e8ed317a4341c6830ed11b4e3c286d28cf307ac138867903fd31460f580490b26081261fc041184b0124230467b8cf61b5a3acc0b7049e184a36fc2fb0d331b4c3c286e48cf3010460d80b718960a4463342158dbe19e43b08e38816f02dc10a469585a609a22bbc30d062e2a3a152c3e90092164c203429b8f0a1b7a130c01104d502de0f582a5054e0a6c6338c571836311405b826118c6164c12482048abb1dd438b4261854e306c0178c670b020f941528c570536311405b809b0bae079c13881eb049208142b1859118d6179c3b087650cf219ec36f871704c20fdc1ba8377097231447318c24816f026c2eb81e704e207ac0058025009201146318c2507ca16040d280b70d2a1a6433c867b0dbe1c5c13083f706ea0ddc25c8c5118d60b5e30c832c842b09240f58e6d18c639c41008045184a010460d8025001600241f281eb0ac2158c2bb858d0b2231946338c6b09720fdc38987170cf219ec36987590eca085462285d7050a179a10ac26b05660b5c16a82d318d2307c61f85d50b2e014c0f2855d042a185c1a5832b18a139c61248e6f83d607fa736c1eb0092164c1014e6b814e099a734c7651ccf1dd43664e658bbe02ac1364e63826a0cb2078c78d0d7903be077801101e11c9647b897f00d62dda343c04f0b360842342c77f0f021a1434387250d5e10cc26c81789cc31dfc72fc7730e49397661f8c4b056a311261cc231045230e272dc5491cb314442aa4e478a96391a330c5dd04d5197e330865f0ae9395e71b81d10893067c01144438892138c2214e558f121cca729c53f097a06a439a877d0d6d394629e81a90aa2393e35a87890e9d358669a82491ac1393663c824918f91cb6343872c9c97152c207844f091a11ea724c65d04c60e741c74e47881e11fa722c44f08b1390e6238c3d0576314a720c5db04dd38fe0bd8e3d8d7a1e343534e3b8d8a1d5c3ca438b832a0e541bd4381870202a41364389871614dc1c44e398bae178a71bc169033a074271ac2e9044938ce0d081ca9c630c7c1aa4519909a21242ba44cd895a133428c84be9c5f072c0ce81509c5b05940da40a58142029429c4e2b808a081a714c1e303f136d62c085871b69) (q (ReplayFast.packedGroup 6 0x1aac27f81769d7b05a40114ea7889e11e274ece2918360c0a744c52708dd3a167338e289ceb143c2a94e599d1205d272bc5070aa51a8633b86a09ca7176c1364e518092391e2c982069c6b14f42a84e2f9d4e154261cc4bd0e721a244e0478d8a22154a3c4c16113811e1e35589c08f0b103c21f477d807200f4263477b8b7a3af23bac5431e111dce29f8e848ee3151c74e46858a061a123b7c54d1cad1dae2568e528ec71504728475f8a9a38ba3acc6351c8d1d5e2a08e5883f3161c0fc474b83de1d623a4c58107ed09860f782608e2308bc61c468784661a1a34ac1ed0d2906de2a381b6864707b471a432183d20c8212fc1e9064508460f2821083cf079c12f43f387ca0fca1fac3e507e90fc61f283f0898312b4260446f8a8611ba25fc4ad097d12ee25684ba8377151c0dd41b38a8e06ca0dcc547037119ce2a2867288e7150c23944718a8611c20fdc1e303f507de0f181f68e131c4438446f58e221bd2349c7570d251ae63ab86b88d1b1dd434647158f0e1c52351c7870d451b2e3c386ca8e8f1e1c3b1409d8ee6027234fc7730d3d1c763be871c8e7f1df43bd46f18efa1bc239ec7890e791c3e3c6873e8e031e3438046e18f1a1b82340c70f0d011d1638787708e871c3c3af471b8e1e1c6a347c74b0d1d1c363b7870c8d4b1dbc352440d8f0a103233bc7850ced1d063c2876a8e171e14385452b8e9214aa39fc7450a551cf63a3852a89bb1cfc26e471f8e86137238ec73d09b91a4e3a084dc881b1c7420646818e3e103204ec6930139001634080048cfb19f4002421383ca084a720c165036b151c0da455189fe0d762a08550826f186409b835d0655131628484c49ae7153473a4c1f83be3b6a09ac1f1026919860f68c1e85af07c416b461f83de19822abc1ef1c8108160f58204880f0fa420344b58966187a1c0c1ef070104e625a8138840707ac101422383da088a112c1ed0449099e0f782668a9315242ab45538a92154a110c1ed0441087e0f6821e843b07b410e44cb895e132a263c4af098d11ee2a5847a88330fac20c426f83de09ba134c1ef04d109b60f7826c84d707bc135447d8a9611f223cc54b08f111fe2a5847e8903152c240432d83e20cb2195c1f106550c9e0f88326865307c419441cf8a9a073a0e4c54d0391072e2a681ca839b15340e643c9879235ca732c1ef1cc938de2a68e3683a315340e84f0b8a763a2a784c1b30a4e11ba73bc1610e6b13fc2a0817b0e6a39da757c15f1d5d3c1e01b808c9e0b049404a4f038b4a1742780c54b081e13ba77fced10d7d3a6e2a68e9a9897058474547178bca312c38b47338e661e2435481729dfb1ccc26d87890d5205e203ec07d0c893bee06c80db00453be675081729def151c0af81b49deb1214772420183d60802779c65b0cb215d2391c77d0e453a9e39a8172868708a41a146bb8e221aea357c7570d5e05ca46dc06f11b53a3654c81430d6e1aac0b947039d1a1c0a255c657074e3afa0ebc54903ae12aa24bc54d081e125c7534ef185ee082c6a144bd895a12f2777c15f028614fc776c6231d153bae0a28e8a9dd31c8c3be869c9dcf0e440d54ee5881610ca771c13b0993142c2644e8582923a12770c14903553b7e19c833303553b4e36086fb06b11bbe377867f800a1d2c33f4ecd82be05da75bc06902f538b62a383b31c593ab62a383af1c591cde3ab87369d3f188c52245138a92144c75b47278f1a1c9a735c6210c8905f6034806d12b105ce0be84d302e5391e1d886e2899312bc2644a9f8906184a54ec4ad09ee0524311853f097d131625784c48b6712bc2d94a9b8b721404036840b090e10ca31bc6370b7a194254ac4ef0ca2173420c44c98c561322548c5db0c1d28d66248dbf0456366a4e0c4f91d992506740866c8dc7082c1ac46bd892a391a35ac7730dc5155635e8a95153615544e081d9146a064c2a381dd1282057c35a8a9d0a0a2a4454f8143075a3ab235ec39b0d792a5e0a281aa8d7b1af454f48c59d3e05da35eca9b0aaa1ad454e854503ba077c0ec89c11282231451a850502be064c7498a95075a06d435e878d0d4e3b0c54b806b1da605d26b9c54d02da06840e84a99832a0e540a181aa952718b4547c6270ae915de227845c8aab15dc1c889c11d8a2a540ca8a9b0a921ad454e855509e2141c5488a990fff052429f86231d0915de4e08ec5152a2a441ca87ff1ae60f8c54f83ab0aed1ffe54987ff07860f5c1af8a8f1aba351415a82bd1a9e39ac6634ec58cba0e6c3344a9b9d8a2a6a747c54d1d1d3b7623a80ee9db71524255407d9caa1de203bc07d00ee008a76cc35506f70dec76bc6f91da31e2438146f78f1a1bda767c16b013e008a632cc650ded1cee3c6873b09b93b0e2a484a50a1e154a395c7730e553b06251845c95272a4c4e08ec11dae13c476188c51da228d42a3819302ca3b1454d850f0a26141c54b8941153201ac29f81451d163b3c0bd4ed79da228d476188c51d8a2a6c0ee89411d8a2a6c2a481930aa62a7c35a8a9d0a0a05942a383b31c5a1af4252878d152e1a9c76ac06b02f53b0e35a8a9d03be3b0a769c14315213b4635a8a9d03b23b0e7618a9a9d97152475b4ec193822a4c7608a350a8e064c0b28ecb09e23b1454d85130a0e250454c81450a7e05dc7458ecf8d4e18843c686bd1c5a3ae41d28a949d9b) (ReplayFast.packedGroup 6 0x12b420f87310e72395439d86890ef205e421386449f7b3c2c5db4fbb927e19d449d4fb9932219d44ca4fb7930e3ed633a898a9f6729cc33a8a769f632e4433a8b94951b057c04b8ef6899b01ac39a44c197962a345dc441f895a13342608fb102f21a9c344873b0f06107a7d8c421085e1cec3bb86449f5f05940b0893c951b2a3475889a8887313dc282899e886b10e421a84ee9f5b169c2d284ee9f5714ec25f4f9d934213fc5e24f978b2218ba757cd711de539665c98a751d5e26226b8c5890cd91cde6b88737066639627c5c97f16c62e0c5c381611e153a7e2a683ce9afb05840bb4d719afa3a7c6b84b3987660ed459c4f658c6218cc5d04f338c6218cc5d24f2f801209aa794c49b025d3c4e3118c4a9d4f057c53a4e9f865e34fa72cc33d1a5d1cde39b8d6a8a9312642a44737866e34c2379c7370de52c7e1d38ec6962f0584583c31f074e18d4571c4ab1dae0d520bac97f0f122d8a057cea7015e257458381df03b22374526819302be3b0c587850300d62c84578814302ea1a9c0788ef703660ed406380cf15c62c5c24c86011e2611fa583c95d1eca2c7458f8afd02c22c84578815b0d4e1c042558ec5160d2c7e590836b1f1522de58f878d8cea2c820adc14302ed02be753815b03b202bc49881931d86256427a89630f1a25541b58961116e254c3b98391072a3e72525cec309423cbc334478d9d86256427a8547095a05947af86350d7e1b0472a871d0816256c24c878d12c22a744a948b78c46254a399ce7d035902be0ad81d903be3a9c29f814509f23b0c057836b1cb2294445b8a4b00d63a7c39984be9d2f17ac3054e5986d6051429f815f1cb23a5c74586210c463ae4576878782be1e1c7a14e5991c63ca459340af9d8605140ec81df0a7e02bc75d8e59148e294445b8a4b00d612847994e5982be3e5c3108eb913821a9c0788f431ebe2be2057c1d914a602bc72c86211f3f0f7c3364f97828a14fc27c84bf0e6203c472c8f5f11ad056e753815b1eca257c7cf895512c619d47cb4f9f8a7e258c7cf83910736255c4a98195095605240d58fa98d721c1a7cfc9630cda18844a9853f029212fc398870109563e7674989569ecf3a1c7bb415b9eca3a9c7ce8f6702b60dac59181451f3e075446f83670aaa01a40b986a91caa2a745794f9f82b60dac5918a4f02be051429f8fa882b705147b2853f06d63e7c0ea815b06ce19b42aa8621097e1ce4344867511c23e96034817282b70e6c33a8545028a14fc2568af51616065432b8a990d661adc73e870f1d221d3c22584bd06ba0fbc241845882ab056c00581549f3f3e940af836b0cea29427b3cf6715fe05847d24f679ece0f7c7d381610cea2c027b3c1450a7e0f7c1b785551f4e05847b38aeb00d205cc3548e7d1caa2a6425f8f7515f11e1e3c386c09f3b3a9c7cf8f9d164e3eac0ea88e31e5305141b3855515ee01a47944fab94a6057c7d24fa99d16188c5794fa7828a3e8629f8fa09f4b051429f8fa387be3e8671c8e8a9f3f0dac7538f9d828a14fc1ef8b031f3738e46254f998a2a173421f4f9786d6258274bc4f9028a057c7cb8e590c423ae41b58b0b1d863d0c5898f990d8139660af819309f2051429f8e59097e1cc439c80f10d763a5c0d94f998d563aa27cbc36b11c102be0ef88e2800b02bc1f9871b00093e5602080c48e97029c3a54f8181d21202753cf8103b226b448d89df1d86276c75d89e313ca18c47538ec513b13a9e27c84ad02be151c32b8f43075a1b04362871d0f2a1024205867313ba17ac24c8ea69f27126430086109f23126423c4f8193c227947c0867513c53e061b589df12363d944eb816113ca18d476289d9074e3e044ea4f8f8922183a7c6c9630cea25827c5c675163d3e2633a8b0c9f0f2b9c33a8ae89f0b028c1354f8393c619d44f24f81828e3dfe18f817706aa3df637b86a69ef7124423e4f7987da14e225dc4bb083f107c3224f778a760d727bac6211d713dce1d780cd03713dc61d481b69edf057c0a381771d161a9c28f80f11c59172e7a18b0a8b87170c2e585748d031a040024f6d8cea2bda7b5c0690e69149e067852708e13da606781b29e87066c7a14f6782c2057c46b81d5148d3d967b2895d09fe2c727b2c4f909e6257a7b1c71b0da13d8631986449cc339843224f5f832638b27aec19303693d6e228845e9eb3027c0624f57881e11e27aac19303553d4e25186129ea3033c0db4f4f81c20394011432380ba0c8a335cf3d0cd539162488e449e9b3a1c1ae4f4b897e39547a4c74f06b93d1e1d2819b1c81149e29381b29e8b12842a44f2d8a1212742d983f91e591d8e71a874d01e213fc0af8193036603dc3b1478587f21e127a1c3ad1ded1dd635587749e83102c0678f410ee9396672c84be9e831c8c2194f3f8a1e3b2279ec53308bd3c8679089c09e7705140b94f39811e004c0a84f37828e3a2a79acef30a713cce28281611e2e3a2c35486211e63395433284bd0a660fbc22c4f2f8a66117422c8043080d3cb622c846108a23cae01f80c49e531ccc54e4f27810a0ffc22044dd89ba397c2194f2583420742791c01902a13c8634487969e3f176c13547758d821ca43ba4f1d9de619a278dc6371de6199a78cc45108b53c5e0b0817a9e2b102c2374f1389c6154a788c5cf0c253c3e10482589e1b141c7644f098ea2))) (q (ReplayFast.packedGroup 6 0x25bc334865d0cb2264c194831f074634523bcc9a109e614fc7f480e9133a12241ae874f1caa38e425f46f587220f7c1cd8eab13261bce1d389a88163075406c80dd07c625bc1cf839b12c2264c133825d0746340a002c0b10009107e0b088c482eb0d9c1b680fb02ea107c1ec83d108723efc37a83c10ef214fc54e86f30e721a2435d8a990f122e423bcc779173a27e45d74779828633c41ca84268deb03ec37a8a870cea2a0a37ac36706da03ec0ba841f07b22a7439c86890de61e2453946f3953a1ce434487891371107e20f83c11f75107e20f8623153a05247db87391f721bd476b43478c462a740a48395063e1bca0baca6f02ea0e441b3836d01f61de43118149153a1ce437a83471f6e0c7c1cd8fb894df05d41b3836d01f61de454e87390d121e245374b398b7601cc53cc68f0eb929be0ba836706da03ec537877894e30c0c2c18e850dd129be54e87390d7614fc1cd8a991f6126e654e87390d76052429f86231fda2a6433a815d1f6238cc53b47799372107c21c89f907361de24fcc161118a2c1c5e348c5828614f44628a98869314f41a48173020a04041ae8e4f035d0d2629e86a90d5639f43a881af020638d20bac31706ce0db407d81751f7e26e47db836f07c62a7439c86bb0d121bd40a4853f0c46089c0b98fed1532018c0ae84db1f6201f47d9865d034216dc1c681d1063a0d1c1a4839903e615f401580af04b238a4724805d0d960894373855f0ad216bc3178d271a220b0469249b9973a24e633a8ba082eb0db407d81750f1b0c5c1f147318f1a2c720bac43902ea05840ad86a70d521c0473e8e55153a1cc45e3853d153226e2398c67509563a4c5d7417582ea107e4cf8675134505d61f086330872188c29f8a9d029201f472a85b70e9e05d44d38a9f1eed05d654e87310e0219d42558e93132103ee7df836f06da0d9c7a283e107be0f640ec81df01f605d420f89f914de29c449c893f153a1cc438084ab1d2624da538c50502c2056c35386a90dee395454e8a87163e3a4c53c4a6f926a29c445d8143153a1ce434481731d8601ac53749f9832603ec0ef89f91a1a14140af814302ee1a9c354868901e239543c18ef703662a745d088fd1eca3d0c59c80cf171e2e6c75c86210c8a16dc7c94d0d930a13dc3118773072a3a4c4c149f981f627e44bb8d0d1ebe1afc72a8a9d1d26263a686ce93132927e64bb8165032614140ad8143012e1aa41d98e55153a26e67498bb2883f05d41b3836d06de3efc7a283e107be0f6407d81d913f2245c4dc89b1137e14147f08623028e18cc2a2841f1d8626d24fcc54713f228244908a0f09ee188c0a38fe10c62107c7618a0693f325dc68689f91d26248a686c6210c463ae450a49f98a0a0594319854713f2051c7b7841f1d8628824fcc9771d2628524bbcfbd09773f147a3417586ce0db41b78fbf1e8a0f841ef83d901f6077c0ec817513ea247c4d78fe1114e280c282863307663b0c4fc806b1e2e1a9c07886f71e8e3bdc1aa89f703220c7432e838c82eb0d9c1b6836f1f7e3d141f083df07b203ec0ec817512f625cc49981650326151c319853f09ee12b44c083b31ebe1afc36086c71caa1cfc38e8797081212ec4ba86570ce61cf42f5844b08d63e444bc44bb89ee3b0c4bb8eb90c4212ea0bac36706da0dbc7df8f4507c20f7c1ec80fb03be0764686817516be29944798f130d821aac7eb8ec316e53c4e7af8b849a1b05840af8a6082eb051429f8fa31e8903ee0ef81d91e2625fc5c18a0102ea29a447b8ea70a7e051435386a9032603c473e81b30352033c07d80f916fa123c6864f1383b23fa47898a2b141a24b451989bd1fc213e431a83b302ee3dbc68c8eb39d661a9a789cfeb1d4e19a432e8fef0a7e27043548e7d15322e4c7898bb89fdf2e7c5e48a8517620ecc5714fed8a7e3a2a753c1611d4d3fae4c4893d1f5e26a41d98ae31d26264a7f4cfe91456051c4964fe9828605244d04ebd82d63af27f3c3d103953f9606e81cc9d573aac6794ae38c6a2b8a789c63502c23c4c7f18a7d15c70c7c5714fe3828a13e40c980969fc305840af89b09fbf0f1c06e81ce9daf0c7c1ca834699eb3b5c255464380d63084321825719e93f761e381ce89bb150c20584dc80fb13dc03e84be9fb714fc775c1611dd53f660c98ef69faf14140358f169fab03a40e64fbd82ca3ef27e2c6c50df93f06678832f19d13efe1b681549f7b0e94763409782ca025c72046f38de60d1a776c5cf0952110a53ac4e71d91130677684c114ea2e8a260c4c11e270e9c1d98a7c9ddb3bb47898675074e0ecc53d4f139dda3f047e2853b1f7a29ac789893e9f7b0e940b2899516e2188c7de4eed9f7e2e844c58a7716ca2e9429d815f1dd93f067e08bb69f7f3efc7d84fd3968e19d45a54fcd9f9a3f547e98dd70526324a7eac27305120a1c64a4fd384f609f464f4fcd9f9a366464582811b213f367e68c89051a364a7e8c27305160a1c6f44fcf84f609fc7004fcd84ee09d46464fcb808a3f262c8820694af295c1da83ab14d9295e52b83ad166d3f1e72c83a7076629625d3cfc717262e9c1d58b3c9f8f39645a483a514b939661d783a3076229fa53acb93174e29d41d68e589f8b2e845d98a871d62268a7e1cb9d0c462d827e0c3a515153efe1d68fb2887313f421c4779975e109e33a8bb2883f) (q (ReplayFast.packedGroup 6 0x45c63781a519b52a4669283df07b227fc1b38b6103aa299c1d7836d12fa0dbc5c385050326025c0b086331c821b0437d8359056a0acc15f82bd19ce349c0048315152207f41584a9185662a42693cc97034a378a548ca9104d5339e004810d017a339c78f8cd29a4b01fc18a80bf1a21345615e8d489a23128c0974bc9862a0f1c7ef8bc909ce343601f8043098d30e60b48c389a073af40e44611825a095c3084c399df611260b481cf039a05ac2244bc982d23f7c06e816b039a049c0cf807f00452e8604f80ec899b122c266474383f616ec3a186d0953f0e6c07d441d8c8625fa07dc1d507820f8a058c36d0162107407d836f14df25fc321897c93f3037406c8556927b173c30846438cea260220ec0b101f610744ff8367016203ec20e8b6102c22e0449e8a671e42190a49ec367016203ec20e8b6117023f8c1d98b888c870c5c07d80b1083a2e041b38b6102c20dbc5c38633095a0db421c89f9153e29bc5c485450e7624f447a864316ea2e6e2e78ae3893a184a321c0fb016210745c0814506ce2d840b0853f1d1618841b78b871f7e3e7c321493d88120f1c49e81d501ba2dd40e6840b0a6a2dec3008480953f1a9c4e04a898a661162537c0fb083a02c45988317170205141b38b6102c20dbc5c386331f7e1bdc5c483b106aa0d6418e8a6f07b20f045b686570ce60afc6764a6f9a120ad415e82bf1a0632fc3398d23014e194c2ab839b14dd27e65c081450a7e05844fc4a6f83420e324fcc3ef187126e60d081cc8f13139c2758444883b02c407d836f06da0d9c20e8b631706058450081451f16188427f89c10d561d447bb84830a76051479886a88ef311642998664883b10740588675170913062608644883b02c41b3841d0e6319d45b2441d816219d40b086330a7612b427f854114060c5c0a287890d4e1aa4355873b1caa1d4425e8f77083a1bce2418f1116f105d60b086ab0df605ec1ac80631e1d02c639881750ef202c431181470a763a2c398817506da03ec21c87790162188c0a3853b097e39543a784db00fa16dc37984831eed02c6398817501620db44d3c675125d26762b6862e927b022c776478d8f1a3f0419a83311a611e366778d6b067634ba3bcc73102ea02c433a8a2c8e6302c41b78a2b02ea02c47df836f06da0d9c29d8fe9141a24b40b087311f46283450c831f0ef105a60ce816903951de65068a191d6226f46778327033a05a47f383488e630dbc1b6892d06ce28340b0853b1eea3a2a0bac0b101f60dbc0ba8a2e8c3b3d8c1f9441f895204ba1a4c3290c3a1864333430f82d238ca0bac0b101f60db449580b101f60db41b38ec51452051c21c817502ee1a9c37b8a0b14622c7c50b417582c2282a058c0fb06da0d9c058819302ea10e4187834902ca107c0a18177012e1aa41d98e55153a2f1a20fc165134e267c29f8149083d0d264c38b9d1f86057c0a18fec861f0db40ba8367061e19d44c5836d02ea0c3c33a80b112ee0d24319853d01f610e44d18a9d02920c5c72a807d0e9e13062db8a9f06b90d2631086231d72263a187c0b10a7a0db407d81750872064c0d8815f028605dc33a86a70d5203c473e8e55036a06ac0d48a9d07220e6405683491d5a03ec1b7836d06ce130407d873116a60c3c13182ac8de70c5c30943498162057c1b680fb02ea10e40a181770d52395454e8367174105d6058836f06da0d9c7f48175069226245cf815f09fe23147858f7517250d261b6836f016206c47d781750a7a3fa40c983490de613fc04b817707421aa43c68e7d1dcd1bce1b6836f016206c47d781750a7a3fa4379434986da0dbc05881b11f5e05d429e8fe906921bce4d084f31352107e0c9863507663d7c35f86c11cfa395437d84bf1dbe0d521a4c0fb016206c41b681e107be0f841b78faf02ea14f47f4819309fe05dc35386a90d5603c473e8751036606ac0d48e35018e0e640568483015e04a412682b082eb0db41b780b101f60d9c5d189a5178a3f8c1d98bca816303ec7df836f06da0d9c0ba8fe901621de41ef834917460e6c5da86f3074e2f2a1a4c77907a20f741ef80b106da0dbc0ba8fe91f7e0d9c27f839119da0d241cf839b127a23fc20f8906927b24f40ae81611d4e3f7c6b98b0117262cf4133825d19d524f667684ff0a7a23140bb8b0b0d5239f40d7829119ed1de6058836d06de05d47f480fb06ce1de45448a851d4e13fc4628fed1eea29f23bcc0b106de03ec0ba836d1fd224f44ce89b902c213fc0ad86ab0ea238d446283e106ce3efc3bc836f13f23e845d849f989060dbc0d0865d071a19b430986190b9218ba4dcc1611f422f124cec36706de3efc07d817506da3fa405887790f1924f61b3836f1f7e03ec0ba836d1fd202c45d18b9f09e624f41ca8e93172524f667883e103aa341c1a488fe8ef30e841ec83c10de62e4c1ca8eaa8de705843798bc917962ee427c88c48de7058431a8ae317623fb44e08eb31d5502c61b6836f02ea3fa47df8367131224f405883a107a20f5c1e383c112de26a44c986350956195c1ca831f0e0a3b4468386fb0f1e0d4c15f8672816302c471b836f06da0d9c4c48fe91f7e1de41cd8993064e0c7c3798d148ef302c41b6836f06ce26244d486690a6e19740e889930deb057458340b186da0dbc7df8367131203ec4d28fe9062e02c444d86f50ef2) (ReplayFast.packedGroup 6 0xf441d0805111ea0db44be836716c205841b78b870c6614140358f170d4e1ab437b878b0d3e0d645c4808b0a8a19cc15f82cd17c630ac084873b04ae108c6b2407b80a223d41b6897d06ce2d840b0836f170e18cc28280d301b22fa45f5807b16ea01ac78b8c2f0d4e094c12182570e76357c6a38d8308160afc15e842316f6361c66484751b0101ee06c80d300a223d41b6897d06ce2d841b78b870a0a211442080b102d601ec2248cc9039e0ffc0428789185e095407e8d5e80f70364058836d12fa0d9c5b0836f170e141402880d302d605a44228841037a30bc1298243010a01ec6af8d4700460ad40538d50837b106c06980d917d62fa402888f506da25f41b38b6102c20dbc5c386330a0a089c03381bd06b2351c37e823f048a1a4c6998d830b3215f43a141bd86da25f402888f500ca019c06c80b106ce2d841b78b870a0a18cc069816b02d2142420d8beb17d20acc0b08843096e083c2d983f9027605446bf8177000e00241f886a701da1c4c39d8463081905ae28488f502c2299c7b981398d821aac073c177027616ca06cc05106da07841ef83e101a6014447a82b306ce0db44be836f016212bc2a689ff01b2001c0738b750a120ffc042813905ea2bcc0fe85cf04b21e242d8822482730d9c1b6836f0162014406983e107be03644be88f513fe039c5ba85090272103c24a8f268273002400388f505662dec07680d119ad039e03580e7189200e401b80d51a11039e17a8af303fa030e06182b081b32d845c380d90922120c47a82b30c6625f45bd80e7027203b402b813d093a2dd209ec54302c218cc282840b00d63f5c5e78eb4827327fc47a809f014e04f40598138827b328417a8139855a2bca073c8f501a227fc4be8161108a210471b8cd719b6054465f81a518de038c0e8816b0046028c66982b9056a097c1ac86ff0e5d038e29b866881b323d4422884101b238dc0a880e316f603441068ce481c738dc07181d10ede14d420b847a81c713ac0b5847b08a6008a06cc8f5056625f45b08161170e18cc2828845108206fc0de834901c6039c09e802301b204e409d81770d4e1bdc1ac893d16ea023c0358c49057e318206ccb6102c22e1c3198505095e0c741aa86fd0eda05ec7eb80d900c62dd41928509081e3c0431e85a5088d0d264ff88f516f60d2400c809f02a2083470a8d21034a32da1a4cb7b11ea25f4076801300ae05441068c5f061f01ac0ba425f88e6102c0ba420d890e05d65ba81418a1216ca09ec5eb0a9a2d843198505108a210425780e301ce11dc01180d70f2214e43298673171103665b081610a0a12bc0bb8fd702762dd409c85091e02186c19440d782c21aac37d817706aa04ec18e813881a70d9c5b083b1171101462518050813b357415a837c8117194c334405181ae0c541b6897d06ce2d840b0836f170e18cc28280d300a20e840458a6707822e245b68657013a037c5bd85ef0ce61e4435581770276036c0e281c701b20f041e888451082008c1a48138813b2e243198505025a093412b81750f2219cc2f58610811701441d080d301160c541b78b8706ce2d84319836d12fa141404e812d049a095c0ba86c11fb227fa04ec3a105662d840b086330a0a210c41f80c703721b0436186c70d561bec3cb817702f60d641aa802900c6083415f82b5026204bc056813d06ea2e2433985290a4a195404e86ef04bd04f60d883ce80a3034c06b836716c221144208c3914ce0ebc045836d12fa0d9c5b0816106de2e1c319850500a205dc35380f10dee06e415e835880a30db44be836716c20dbc5c385050c660c5404580d3016227fc5f58be91b0203d41598161108a21041138193027a050472086c10d561bec38e817b06b20d542048051084a018c15f82b516ea01cc096812f1b0e354428484470d16027c2ab85db0b861ac41ba861504bd034e045831506da25f41b38b6102c20dbc5c386330a0a02c41ef83d903aa27fc5338547075e064c04b8e410d821aac37d817b06b20af406981a5061e04345ec8ce50e3a10947888b7481a7018c60480d31c290c3e0318bd5196e034e38e8409084a2dd42e78509088d022e18a836d12fa0dbc5c3850506ce2d84069808b07be07544ff8a67075e064c04b83d901ab32840d28df8811704bc0458d6281a7035c1b38b61108a210406983a1075e0e8c5338b6d03aa0c3c7198ecf0891034e06b831506da25f41b38b6102c20dbc5c386330a0a02c411380d307a20f645f28be31ac6022c0968c2b013e03545ba85090862102433bc5cf088d10c60638161108a210438e871f0d821a2437f81b902ee0d54533813b063a036c0e381c50272008a06acbe317ca10c421286930f0238e4322408b97c62f940b086330a0a018c12b808b1e2e35945ba86a708461cea069c0f502c2210c41f8c011c12357c60181d5023204344ff8a671892335c0c980d501a6025c7208141027a1b0433b871d0d16109403940d7862a0db44be836716c205841b78b870c661414421883f004a34941ef83d903aa27fc5338547075e064c04b8e41027a1b0435586fb02f60d64106820f152230046fc871d034a328408680430242335c7038e0901ae034c215868095230db44be836716c205841b78b870c6634940ea8a67075e27fc0c98e410d821bec1ac8505012e0f641ef82b3057e0ad415e8ce71522)))) (q (q (ReplayFast.packedGroup 6 0xdb40b084ff140214f471a87350ea21c94355808482d70e7c1f140d386ce0dbc058810d00a2065c18a81d502ea034c1f18009153e0e7c57a8b3316de099c1d181bc813b01ec1b7810d00a22e2c1e08b6f0cae0d9c05881970c6a0f1c59983d707a20e8427f809d11ee0694334866d0cb6196431685190b82182c2f585fd0ce62df43c9879501a21cac3aa80db88e2035e28d835c813b0dbc03d83c116de2e2c32b8367021a01440cb8635078e2ccc1eb83d907a20e84500809d0ce617ac2f78b7d01be126c308409d832a14f41d0816109fe1e3c3c887951da21aac37d875502f60d641ae8063013a120c1cb812f025a2bd405e80b9038e071406d80d7004501ee1b3836f01620434028819702c213fc33a807b07a20f5c334866d0cb6196431685750b82184c2418a030a7a38d439a87510d5605dc09d816b1ea623e20b5c06b02822de203fc2f51a9501ee08680510cea0d9c1b781970c6613fc18b807b140614f433286690c420e441ef839b073e2dc457b819502d606b405680b311f230e4251807f025d05ae35b8e7d0e7e1d3c260407b86da02c40868051033219d4779865d16e2170418b836706de02c40868051032e058427f86130c16120c2ff8b35074606fc1f181d511f2280c0b5853d0ea21cd4355806b02ee01ec5bc41bf966a19745b8865b07be0e7c57b8269037b09746a841998c5a1994336853707be05a40e584e71d463a942028150832f1cc45b14175909a212461c414b8c2611d43054139808a132a033c0450092131a032c14b00ce04340288065029619d44278851062e04e447c8a0302d714f471a87570de504e618b80b100ca04e4319810d00a213f47a984a30b6e173c2e085c90c1e3bcc33486650736188431386450aea17e40b5414b80ca0434028836d0c85019e0868051016204e40b280650c6613f42a084b70e9a1d4407886f70d563d1c033808b02f6052c1d98ec516e1052e0148ef70372148c0c98199032e013438e814b07ce1a820b5c7770f0203c43aa8f4716d22d9c4fb84851c6904f618b8b9a82730d9c032810d0e620142033c1e503d20d5a032c36f06da25fc033806502723bdc07886c70e9a1e5c500836f1d8a2dbc18a836716c60db44bf810d00a238d42418b8b0c6a195c33985eb0c1d04e61b7836716c60ecc5c5406786de064c5004065821a01441b7836d12fe13fc1b381b11d4e211c4258b63016212dc47b81a502ea05ac09c813d0a3e06640cb835d0e6a1d4403380650d5619f40bb86a5029504e628484ff027105ae4bf81b10e4a1cd428f816a834b120c245848916ee2df42e785090f0905d60d8810d06da014429e836f11ee25fc1b38ea701621cd43b1807b0e4905ae534897f16ee1c94281817b0d4e03c409ece2d17150426361872b0d82151c084410d81b202c2084c0cf08161c74290846e81b3141c765408b8a0a05da02ac1cf0a6a13ac24040479d46011c752405181620dbc1b68367170e014459883090116015406c8b6101ea25f41cd839f16da04345338f470d821aac7eb8108821b0e7c57989ff016603d44be810d033e0e7c579839b16da0f7c5c483a71abe320406280411a660a2c6c2410d87be05a41cf839b16da03d44228841039a072c07080e501d2139c0118b7b0efa2e241d3813d02133cb45ba40d981b23a4c5b640d9816201540288b3106120db41b38b6106de2e1c5c483a70cae25f4319884510820364353878b0ce617ac30580e78cd217042e48ef281b3058428281771fae04ec0ba40d583620782023c04702a101560588841108a0144598808b11ea034c533836716c2015435380f113fe3d7c5c440d383aa034a02ac36d12fa0d9c5b0816106de2e1c282817b00c623d40458051166218cc4228841016201545c4854501aa17ec2ff860116f6042406c8b6d074e195c33987910f2a1c743628be91e8e039a084c40908162dd428484a90ced03665498eb881ab02c40288b3101160d9c5b0836f170e2e2431980d913fe138c272810916da3ae431680d50b82085c2da4109874e195c6c3867303aa1e5453386c51ebd0366058836d12fa0d9c5b0816106de2e1c28281770276036426340e783aa299a06cc0b100a22cc41b6897d06ce2d840b0836f170e14140bb813b06123a942c780d50b823d4a06ac841108a3bcc0288b310612182c334824f07be0e7c69e8d691b120a2c579405580aa2e22069cbc9187101564ff836f170e19bc33885450bd60db44be836716c20584282817b02ee022c0288b31061218cc11380d517d2357c06983010e0a1ba437d871d0cf60d6402a859f042103562f588f516620f7c0ea8a671ebe1b0437d83590412013c2d082f10422043436980d50dca0c02069c08b00a22cc418483e31abe0e441cd839f16da2bcc0ca837d04b609cc176823f1a65022e0288b3106120db44be836716c205841b78b870c66141405884b7044e0e841e883d9078e0efc5338b8916da195c7a3819b0d821b1c04b86ab0df61e5c09d817b06b20d543398029009e168409882110daa1b4c36586a30dca052c18783011aba0ddc1cb81a51a962bcc0fb8c7d054234b2042c17700f704ec0a04051816201445ba850906da25f41b38b6102c20dbc5c3850500f61a9c073407b80f60f5c1e8805116ea0e841b38b6106de2e1c319878b1712022c2e78e970ce5014603d83d707b2) (q (ReplayFast.packedGroup 6 0x12347ab40d78d8603c4395874d01ae11ba2a9c7270b65149629285529ce71b0c078872b0e9a036a727c0cd1ee13926090811f0c2538ee71d81ba897f051425f401f801a007c0a84e418d563b3271fc27f1a9d38de015858303f5384614b8d669c13164c2034e078e8a1b726f6c0451cdd376e28b814f00953706251860e9b3b064c0a18a8c9b1f08bc34047539cbe1d4a189c31305611b8e0b283af0dc50c660b283af1d5a082c7694087810e0c640974d8b98a2117a6c4c15f1c7e06ca6c3ceff06f936062518460999305ec0638cc8880310042654d7f83362f426b1c0b3035903ae02e80ea80970ffc3be8d0d00ce012a69ec601093211f232fc4991cad154e32f853888270fac20944938926154a04bc15f012e39041988e109a4f010465f4ca783d6329a692c56b0ae218f46024d2180ae03aa20fc089083d252e4a5806d1131342602282048b63087410f805f0b6105e6282815f02f102ae055826e99cf399429c4ba599ce0eb41d28ba499cf2edc1d98b909087210c1d683b311f5339602b808c99af1644153820299a7057c7b444e189c214e2664c06302591abe3578780888731442214cbf8b2208123a1c6bf0e8532e665c83ad076a2d1a65ccbb707522d5a65bc6c10d562fea653c1ef0555325e18683e298df0f740974c6580b602424cec561133931866328ec698bf0e4c626c25d06f931063be818e9877001c00480ea986b294c58d80cf11c530ce6cf8bef1bb930261368561040d30161f584b109dd300e65384b918e926e64dc829104ee37b24dcce0d050a376a3f9c5610ace174210dc21b04451f9605b85910cc91f8e02b803701211f6e3f187e500451f663ed87d900451fc63f887f300450f2e1e589b894eb29d40e74c0182da0f340e745c38462170a0adc16102b52fee2828eb697eb14147b0421b83da086a20ec53b08392fbe1398fce97db10e47ce4beb82ca3dca52bcfc714ad2f9e29e8f54881f16bc207441782ce105a5f2c1d51fbd07e60f181f88e9300bc3a4426185c20982556c16715592f8e28384c697b307747864aad83a638ca069c0d310892a963e586750f991c462548aac841f083c55287111b1e08d46204bd7801e00740628bd589462e6a0f9c1f307020a5421f4385870a14e25e9c4c105552f461d68f50979f12445cd4bc989062e6e1f483ed08b12ab61f483eb0112145c2204aab87d20fb422f4aa5841e31346ce822b1b812a7e1f483eb1f312a4e29d82b90c292a461ca81950355295671a8e4f153128ee0a381430fc9103620681b4946f0fa42cc493d863e35aa462c3bf07c5212e2db860a8bb3168c2ec85748b9f029c2ed85ce8f131e244258287052a3012425cbef051e2fd2423c5ff0bf615d2421c909074a2402398c73117a62f4414a8bd68b6b014c2da468783ca1a1a41fc1ef04da15bc011478998222ffc1458bf28f0b028c13342038082080a3b7cbe117da0a2c5f3435f86be1d8e2d4821e8e87066c77b47318e620a5c1498c108e632fcc14c8bf48e5f282450a83a714591c9673986448dff10ec04846f38cea283a30bc8b3116a19d4458421b8ad6086c01143218b52088a098c61702620c820f3c5d703cd1bbe3918ee48d9b16bc10f46ad80ba0872352cbf317fe08a45fd46a38b520882350c67513991a7e71d86728d3314b4334469395522ab433a8aaa8d17397433e4681809e19522cbc5970b7519f602982cd0ca919de1d383ad147519be5528aad075a28da32ac5a10421190e05385568c2b13cc7bb43538b5e19821a8c35309b60d42308c0a705be09aa2fcc02b1c510186030805d08f5170e02985c28b9f0b9c13545c38b3616d615e82fd0d3208422acc5590d99167e1e3859e8b67102c242846e8b3f07547f243c981d20f222ccc50b0c563a8a2a3c5fd082a11e2292c44f0922100422c403d886e162c01e84068a43133c26c835d1d0e06d2275c16d078a07540e744e58c6616e432244e3993e366414b8e00898309a413780a3056111de006801b018911c62c7866c841f083c11b8231047630ca107c20f047208b461d420f841e30d2229c62f0cd9111e2ed8f848703111c1c08c9504fe32321c0c2850701111e6598dad04fa37a221fc43f05020a4c6cb443f993609ec6474431845a08c46cc4425884a10c46f58281197110c61418299192d109670b8de3050a32aa211c423084a36cc1478da4884b0a1c1458e168847366c70582951bf110762798f4a882f074c0e5440f85c2087a206c4f31ecd10161ca877287e30e643ee43e7891e154a1c0c2971b250d660208e6e86af02c41b9434980a20dca192caf5063e2c2a191c0a31ca50c565b783a514d10c3e2ed82a286130e941d18a5486030b8412140a5814a3caa15cce4f0359097e73285db070214e212acb3104ba2db2121c5db04d1085e686812e841f08cc6c5420d8746082c6a341fd9402286418f8a0c83ef28345c98ea7037d07a60b081bf89fe23120dec53d02863be20d7c4f70ffd069e40687d701661e8a03ec62300f9069601f8158833316bc191407b834e147c0d74065887e095c2204051821a01441b7836d083a0194086805106de01ec0baca690cea29aa042c62d0cc901ee086805106de021403d884d01a719d4428409d82a2131a042c36f021a01444248675109d01ee1b780b1021a014403d809d01a623dc0d28367032e) (ReplayFast.packedGroup 6 0x64c0678d8892070fe422c43bf926226b406c8a4f0377291448183bf149206fc0b08a4706d606ec52843bf89fe0efc1de8a43148e294c0b0815b0cea1a9c52886f706de1d642aa490389fe05c40dd8a5314a20dac1b78a470aaa05840ad8b170d4e292437b872707361d640578c97148506ee33a8a52821304240dd48f391e634b247ec2851b2123ce6a5827d18f9234e57288d30a262542469cae511a63aec57348d391a63b0c56f48d39e8a076452188d315b62b8457448d39e8a077c46989d303b2290c0c98fd70d4e03c47168ae891cf047c08781c891bb23747e88bef1bad23766cc8dad04f2364a465c4f90326052454644eb81be13aa125c24b0401110e25485cd0886083a0c5c53f1dc1060e0c5818309dd17ce15f85f2917f102c282871f0d12104a3a1cec50e8522be24c860e91330f1c64b474391fa0dac4888d13121e240c68a88bf0a26226448983ad0e8623f44888d13121e244c7618d15117e240c1d686570a262264282819b11e63b4405888cb012a23741e188af19fa30ba457cc53072a22ba46ec90311ce317c46e8d17873e0c44334866d0cb619647cb8bd29a2b3134689890e989b07647a248fd91fa31344888d130a26243a689c675122531361b888fd91fa22644798903115e2c5c4894a4b832a0e5c626458f894219a43368a4b0a66163a67ec1d9117e22bc67e88f30d82050c720439d8cba0e743344cfd83b20e6c45f89031e86244a4a5c26b077e09b2485c2df0b521982465c94b119601bc034890a9297252c4cb44078b16101a67dc42b07e50d8627383611891328619a83391a7d319e34185e09893319c111805f09dd310621583f317ef1c643b385e097a3064c18c4437886e1e4a345c68b03f527e659a8b330cea2cc21a0c2cd1ad2345466542cd86820b0c1668d428683331415f8cc0867f031405081c88123004400480908677280c500867513fd0b3e1678ab6866f35741148d44865f0cfc19d8337067a0cbc68b433f86820cfc6d883391b410cfe198833f1b450d0667d8cfd066633fa19bc33b1a260cdc68f433b86820cec19a8e12887f0044004808c87030e0421f829905063222018c9f9006200d468d49f999fa00cc6d3443d831a10f404a45858b0a0d0401881fa8f27162c2e844a7894e39d2209c5031da901e628b8413004601e422046e1878e3f5203bc0df093601da222c057174102ee044851707f2050424f8ddb0882053420980bb1e3110462088444826704cc0d146b5814e0ab227bc165160d1256053826e86ef13dc27e8b80869b18c43198b64859f2ae433a8ab4833306641b481d3155a0b3c1a683770cea2d9424a83e3073e0b421bbc36903320b3c1a68af306220da40cc82cf069a2bcc0e9816a869b074c0b381cb0a6e05a45568271069a19d4422884116da2d844ff83a70d6a014455a87e50dc2366c6df837704562f947a78c4911ea00dc0598ca08dc30bcc17c8b3117ca23d235ac271061a0c5c16c825506ee36ea1a6c271155a074c0b4832702ce2d9424a805115720d3447c8be5166a082c5e8434d85f2350c6af834d1ab512561868b35092a0c5c55c4495841a2dc2167c3d7059d0dde5b08b3104162ad2168cf6d15e50b3e1e383a10332031c1b481d3155a0b3c2f582d116ca2cd41bb84951a850dde1e38b3506ee1256105805115710dde55683c7166a01441e88ab905ee2f4447c89f90cda0ab415580bd197d0b46318867516da2d8459886570ce61e4c35a837705a2096c12e8af3073e19b415682ab00a2349a1bbc20b00a22ad2167c3c7074206641b48aad02ce153402883d1059e19d45b08b31156a082c1bb8dc317ee17bc5bd866d0c16183c6b884950ba215a47d6850d0c5d0dde0e982f711ea037c5bd85ef1a910b3e0638b8916ca2ae45b88b3509fa18cc105866d0c16183c31085b70c8a1ddc37086f706a20b3c17b84a311f10b3e6de8377059d2f4659a8b7115ee09741798db705b3029c133419986d2014402e8199044608742d482d90c152b3e286814f18812a3e752819d8c320ca203bc1671d360724096819d00ed02160428a8f0cc91ce62bd8bd10d0d1aee54e81490e721aec03d4287850e2b3a025c50900952b861b58ae703be07744e988d312a202bc72b84830a0a064c56c81431d9a2a3433886a7099e197c5704eb59f0e2b92759c5dd04d93ab601d8eab8b1a081234dc7690d35138e04c80b480a7014c15e8210850f3aac2718287051232ca271ceab194a0a4c2714eab852a0a5c1458c9e959f3aac5678c8b0532138a567c28f159d3aae6cf8c8f051a36b2753c5dd04d13a5e18388470c151dc60a187709d1704cc0a84e738c661b8a26ac4d508d61cf25e8c6d5152b1c541f947e3804e15e4395c42f07e51c9e3158eb8880b065420246c3828a2a32293c1450ee1133e39380f10a4d11ce3618e730e56133c23944e58a0213922efc4f31f55042e08587e28157177c05545218c6e2a52084c4870211035e1d6819b019e12245e8852101ad3a262f586729d0f12247424c8d828e1072567c2911919232e465806b159d10067e48401040d163e2c784589d0b1c9c07880cf037206dc26c8e888aeb171c2df8574896312c47bc4e4f8aca15c431745b3893a11622a5c44f1ef51496257854b089e12442a385248807100c2634527819e149c26c8472891b066c727446f889e))) (q (q (ReplayFast.packedGroup 6 0x6c41f38af702863bbc0df808b16422c943538493094e03c461a81b287cf14140cd8675075a2a340a18ec315e505ee06a817d0a0a06c41b4817b162a2bbc4ed83ad0f0e1344587417b82fa057c06a86b10aaa01bc0bd8f8313ca278460f88a3082638f47a1417b82be14140bd86a701e23d0c57b8eef037e2c845928f0d0a0e077c1f3871282fb066c1b480d50d62155448d89631f1a254c1ca83ad12be3b0c60f895911220254280817d0ffe257478683d907be314a06ac36912c21ac446d8b2315ea155406a88e100d2278c29e81430b9605ca06ac0d515ce0da44b086b111b62c8c27f8af5164e0c6c22d86a91cfa3e0c29e814315322c2c1cd80fb14a20ed4262445b86d2258446d8b2315ea15544f184ff1032205c0a18ecd02e6294403783c503aa30e4589845b1d0503561b489610d62236c59184ff15ea03547c18143152a3b340bb8a5102ba2f9254ac53d0b971aa473e8a9907933b1458540d58d62236c18683c316460da44b08af50aaa238403480d514a20f247c18b190a7a050c2448e2e81ab2c8c4b084ff164e057c06a817b07c61a9c1cd80f10b950f261e48f831616277e29e8e8c91b70da446d8b190a92197c05748db983e258457a855511c201a446d8a5102be278c0c981431ed238f40b948db8aaa2584470806915ea2b940ec89e30a1e141c0a1809502aa308245fc17d11b51f8e034875b83363622358c3670d61149e29f85268d631ac4289875b1d761ac23aec14515e11d6e35880d906ad1c4e58a89e511c62c6c035890e8d6301441b7836d06ce1ac204bc19b012d1ac676285bb1f0619e47c681e91f122c2a33ccb010cea2c0a2ddc95f15fe2c245928161160e2782109c161042515fe40a8675103513460a183bf098b064c54644298a8622fa129c4d11db1092e0a3814313bd092629d8f36842706fc4f241858276051c2648b2082b32bfc5278977161104c64bb8b0c812f025c76c412381620f64786409180823f240ac4029812200a41428279050635a413881231a7e35d468d8d5c824706140918c831c9a39b2091c6ed03fe164c6b0409180520a1413c8d6904e204c404881230426092463e8db11ac90926124824b03fe3212109c02d0b02175c6968d390c0e310469b4123826200a414282791ad209c4091818587ba34b2048c13100520a1413c8d6904e2061420d842f08520244091c12303fe39bc01d8c168247092410940919a5a31e4613812304a602420acc0c5003205640a8850d1d45048e08d8123186106160988029050a09e46b48185098a34b40ff8c7c898b0f740984185805235a40c2802d098a15fc1298c268aff0924262c2791a5a084e1268c2a830b00a413c8d69030a166c26282491ad206142cd8212898b34b411f8d42842709046944185844e16042dd8a950eb504c60148279050635a469f8d5d049235a469f8d15008b0104019c2711cdd00a60c28d530b0200a46b48d2b04e23524019824d049e30a43ae8d54806735642c0841b1cde02dc003800b008a00ec2af85630b1a33ac6148d55097200cc38986d30d62084c6ac84c504663504111834b06b604c46a644c5898a2aca019c03318d506166b48d2b027301241388e46805335a46958029049200a46b48d2b04e204e41258d54827335a469582711bda06146148d691a5609c47368d53085e33ac1ac8c7b0fc61c4c3698e6f0016085405b8d590ac612e409c821386723534195834b06b63504027859b0466084a09cc13916e500a66b48d2b04e2210427580411cde09c46b48d2b108213ac0208fc91ab215fc0c28c29005219e42c685931aaa354c3aec75d0e5700b4395402984e235a4695884109d601040c28c2919d600a46a984011c1100a61388d691a56210427580411f9235642bf80290ebb1c643ae8da09b6316343764da1844e08fc1278d411aaa166c21785ba805300a41388d691a56210427580411f9235642bf8c6b085e093c6aa41859ad234ac1268271007639ba02cc059030a02326cdc0110189024601b8091018935a613f828b1a960f7468f4d4984e208542c886ed1a9209244204d49849213aa68acd1518fe31ec1418c869a7f34ac69d82831a61347e68f82951c7d347e6ab827b1af5346e1248e6c9a2b34546ab82811af5345614c82851a9d344e6898c7b04e631e2689c28904ee34aa420c84105220a146a548419aae09dc6b344eb98fa321c13c8c7a879b3d8c0fc425582da095459883cd039614dc4ff8841108a3004070816901ca008c27588f5061a01441b48ab512fa01a46848af301660be463e80371855095627588f504aa0bdc689425597123a3c5b683ab056605b41e28d1504aa073a68ac3c50622357a689c3671569095657982d904aa3542275ce8f16da27fc67e8b3117123a0c275853716f6344c1b58b869a270eac32b863114861e3c7688a4b1a122bca09cc049027134261cf866899fb0374600410982ca18d41d98108992f051425e4c5f8756292a3bec0dd187234343be812697df05740df44bf8a7e12fa249c507092506a629f814503512b960ec8ec895c317bc3394adf82ce074c7ee44b58c4e12d409a8ea494930a4462d4a45828e2a321e5c0dd079502ee22d814101763a2a22dc535093e0ff405f845a94870eac2f786570ce5244e48983a907562902489ca3d076a2b2a488c5911a111cae2bd872a921f) (ReplayFast.packedGroup 6 0x3bca0acc3c70aaa05a46178095087e0c342e68d5f1b0608c411b8d471a66016c01d821a826f008c1b586b10aaa04dc10680fb0116056410983a715d6085e46b8be517de275a109c4ff11b22be4576859f113227640c883910a7a050c750815a82b313fc034815915f22bb444c89d90722050c78b853d0d521aac73e8751035638d40c884890dc22c12106c36b06e22c0c4b18af70116084c586413780460dac1b886b10aaa02bc0ea81371606207440d896315ee2794471816100d214f40f48735161a12240d08525163504de0ea802306d61ac42aa813711ae0e9c04588d8826f03ec1b880af07be0dac0348159011604da0acc3a713ae277c57541378a16204440781318b3218ac2388f1a81f70dac1b8895501160e9c4ab407d964a01f4527802306d60dc457985bb01170dc432e83c103420e6c393838d015e38cc09b866c80fb008c1b58aff07660dc44af807d16121c9c58e8fe313c101f6011836b15fe0ecc1b8895f02c218d4579831f0261008e07d849300fa1ac42aa802316460c342dc8b110b6e2b8a03ec0fb09262c94358855501162bfc59188d300fa293c73986fd0d8a008c2dc8b111ebe116a03ec4930d62155407d8023164616e4588808b0b6e056403e83d715c501f657f88d3164a0ec42aa820b102a01f207dc49302b2022c35885550792129c1068b270c6a03ec470821d15ce082c1d8821f14a2278c10b83c100fb01f46a3421f8dc63f145f5421d841a2c9c0458493079205641688b0b043a0e9c1e38169064e0c946b6421d841a056424982d11616022c1e48a5102ca087a07dc15901f60874168c39b07cd08761068b0b0116124c1e480fb043a087e4f1820d164e022c24983c9160e2bd210ec15d02ca2f9452840fb841a124c04583c90d62155457380fb13c6085e04584930792083459383b10d6215541058b0b15ea0c9430d40fb86360e6c07d84f713c50836762867500461ac42aa85b9162a16dc1068ae9061a2b8a106c675161a008c35885550b722c5424984a701160f242db81590566085c57183d70419085e33a8b0d00461ac42aa86410116124c1e4821703360c62106c07d041905f61bd83508047124c0118f8313c105ee0b2813189760d5203ec21f0d5a08742b580070891008e03e86b109260564045855502fa12bc0bd83d107ba0e6c1b983c90a1a129c098854d02ce05a425a8acf1a4a35cc0e783270b6239bc61c802305a2237c02b8b2511a60bdc1d88a34826304c45798b2516122c1c0b28a4e896b14342a6816715be2b3c6928f4e894f15fc40b42d18aaa16c47c3820b05a219d41d883251b8d0b465868af7063e0e8c6e3417d892622dc58e417b82fa01f4358849302b2022c2aa84a70a1a0f240bd854d155a059c44c82d11a4a12d2168caf3164a2c2446982d109560c7c10587050df60d4225ac49302fa129c03e817b02ce1ac4556854d01160f2428684af0aaa16c425a820b1f0d12d61e484b515ea2c9c1928b0b074e186e67a8350896b12bc33a857f15ee2c3418f83951ba237146b88fad06523bcc30d84b482f7022c24983c90d6205642aa867902620f9c75a84f70d5e05ea27bcb2714a218d45e8413182622bd45938a5109ee2c2a098c67502f604c457b467996462bcc5278b251e6605945838b0917a23ad41f3c30d11890b461d083b107c60c34469407d8926022c03e82d1079319e457f42d185a22c9c1e48af485a318cc1f382d08d5f18cc5e84685872a1ffa268c95502ca24c203ec49300fa05241688af480fb124c26d815d02b2022c268867900fa2c9c57a816514a238cc58585cb895606541ca87070d72062a03ec67500fa2bda268cb2300fa2bca253cf8d12bd124e358808b0a260dca1f3c14900f9056635883e701160dcc0ee81d316462bcc762815887cf05f40458f8d0cf2074c7c183e70cea2bd4528816507932c1c1e443e7964e2bdc529897707cd05f604586b102e20dca0bdca4d1e1a085a06ac2150cd902ee342864481170da406a808b02f6116c0be8217017602bc0ea8f2c842f294c33a8a4e81770da40be857f0d62155405d8963103a2bdc5298b250a0a0f147478e830a7a2c340c8839514aa06f43ff848300c601a459088e30a120c6c10b8c3881770da40be857f0d62155433a8a4f1d0614dc05d85b70cd20f7457143ff80d23be205dcaf31d0605b41e2895f0a0a050c318807d163a0ffc31086450d5e01a405d88de87ff14247518ea507fe1d7a0bec17d1e7d05ee045836902f63e0c4f0817d1e8905ee045836901aa1ac42aa817b12c62bdc58a8505028616e4037849302fa3c345908a9d1dfa01f2249c143164a14f40b986a91cfa2a641f3417b81160da406a86b10aaa19d4318817b15e6257c5888a4f028614142dc806f0d5e191431086650cda14dc1ef8e8280fb14fc03e417b82f605f47868155077e155460f8095117e30821dfc1430eb905f605781d9077d05ee626893081170da40bd808b1d8a255a045c17b01aa1ac42aa850502be05f40458f8313ca27844ed89d90c6216e475c8621183e191445187810eda104a045c17d02f60da406a86b10aaa0f9c33a8631011603640578f448117057c2828af316122c440a185b901161a243c18e6b1d7105f60bd817d07cf3b14586417d81aa19d47618ec5161105ee06a817d02f60f9c22dcf831d8627821f3c15f0336)) (q (ReplayFast.packedGroup 6 0x102c0eb812d07820f141e3813516ae2d544f783a1167606f45a7850d166212ac18f8395160e1c1426986f10e7e1bec1a8820905de188475283d707a20db422d8aa885df0d147b0822d06da2aa20dec347166104d61e083c5078e0f440de8b3f13e62d6459a8347063e0e545a98d6b0a1a04d454741bd85de11b4336819d06f606f2177c47f13e1075e09683c1078a0f1c18e81d712e22cfc26889f283af075c1d0846d0cea0bbc4f8814316650c7659d83e716ad0bbe0b084ff0c6a19d47bf8b3283af19d44b7412d878e075c177831d025a27ca18ec2ef07820f1c4f5412d86e20bbc1e3891d078e04b417788a5078e0f14177836f13d20f1c31a831d0426270a18ec3c707421a9c37b838b13cd0bbe18e83d1078a0f1c199837105de007c0aa8131946e04c2177c53d19e213241ca82ef16523e6c5974333863a0f141e3837102761324177814502862cba177c2ef12cd0c761e883c1078a0f1c59b8827104a04c45a28333028a0c72199c827104a04c45a2853d0cda1884625831d86e225a2177c97112ca172c4b541d7878e075c1b8896c83af0f041e38b47078a2cec59883c916ad04b609683c705de075c5ab42ef825a0f041e381d7168e0bbc1e283cb16750bbe09682ef078e075c4b6412d825a0bbc1e083c707420c744b4897112ca0c7c19984ab072a1c1433a86f10df625bc1e8831b12ca1ed43db813106de05544b5894306a205241a18d0686670bbc1e3891d063b04b417781d507820f1c1d083d10976129c268863506de0c7440f882102622cbc71c8fda8263142c098431d82c213fc0ad81bf0d4e1aa437b8e5506aa0c7419985990c56314439b4333828605545a28cf1066612fa268c161169606fc59a44bb87a20c6c09683c1078e0e844f389f313d618d433a8657071627c437d87910ce617ac336864b0c15129e0b0854f092606fc2054493966a06f633a8b32825b07541e283c7167e0c6c33a8b3d07822cdc1778b2907a20dbc551896713d20e540ca853d037a357452a8063045e120c09686ad1a89102e7e98b4885df0dc41e083c705de2d2c5a486750a262d1a177c3c5078e0bbc59f8b3d0a2619d459d42ef85de102c1e3883102ce0efa205c3c70816124c2898b308927102c1e386751669102e20583c7068e27cc2058347078e11fe33a851313dd0bbe1e3883306e20bba205c3c706e2102c177883288db19d459e445b830e04d46278df1045e3712205c40b0a9a059c1e28371078e110c2868d25077d110e5a9867516a1102e0b383c70a2620ac41683be87cf25b41e5cb3107932c5c4f7430b986e08bc6c642ef905e19d40eb882a85d707542a680dd0796167c5f2830b05d614c40cf84e709da31242b385af04da0bba175c1d501ba0f2c2cf830b05d60bc40cf8e52877f0f4433484a30a6614dc32c8ec108b2239c309860f0b16176219ec14506790e3629a8458840f0024103438b82c238c21bdc39512790cf62818ea8859b033c243840b02be1dd420942c580ce3f22125c50300d63d02077c1c101dd087e0c98be71cf206d210ec6350cae12ac381867284370fbc722420d82c21d6201cc0391e7106ee1d68770837339a40fc41858b8e184a0b7c017004205bc602413783661d34269835c81bf36f466a82c51bad01f6315866c8047008c75d807c815f064c27c86c281171734571407d80460dc41b5807d011602bc5238aeb12aa2c0c0af84ff026e3b3435380f11e862be406f8adb076a3d744eb41378276051c2648afc815f022c01186b10aaa02bc1b88963126218d44a9836b09a2246c0c98b070632255c06f8950815f01f4045802306e21ac409b8a5315ee13fc0c28eb11d9a2c343548727073639f472a8b21015e03542ef89e502aa2f9c19e8ce8826f01f404581370045025e1d9863502c2195c18f8096826f04dc0dc813b099203ee1df80fa83730ecc31a816109fe15047668a8d0d4e1aac344851f0a4614a40c980f10f161d4438f81b90ce6154420480c708da17ac241847f13b904de0dd89ac81f7092c4ea40df8e4e02bc168408b80fa008c1b583710d62155409b820d01be25444aa895301f6022c1058957063e0d4437c8ed10956246a06fc0230d62155406f821b02c2084c7be821c84371554034836b15d6022c57c89df13ad037e011836b0d62155406f8aeb11ae022c18d81d515f2275c29e8143032a0e5452a8ef90906018c037812d15f61ab422140df80461ac42aa8161043a1bf43b680df0436228a10ec6350eb22b640458add074e38c206fc0230eda086c358831b06d6037c3b18f528437058427f8217138205dc7718af081bf1ac4011831b03aa058431a855513a6022c1d8875913b21bec32b8791148619cc4ee80df0599085e27f815a841b0834011421389fe05660b08eb6826f008c09b820d00460dac1b886b10116056410d8213043e087410b432597de2f9210fc3c7101a202c46a89d5061a07545f284e70efa05541df8cf2843b058431a8657037e0c7c45181d50b3e22640c883911db1084e10981d511b1086e4aa889112a6255c5f286f5123505662a0836b06e205644aa895312ae18d418f865712360e2c29e8b07032a1c1c768870909a6135c29587550f1e112c1ae87570ce6120c24489590bd63d5c4ad415981ea0dac1b8855500d205641ef80af0a16166431584c907d211c4333801f0c6e) (ReplayFast.packedGroup 6 0x3d22096c02102a6055c3fd888b058e144c3f6836910b60e9c192812d0bde0874426432586aa105a163c02102a6055c3e582c710b60c9474183558a6e342422d43258fda07640ea88870f5a14f42448a5510990b1e0a980210fda222c58b884c841f077c7864205891212143d6871110e5042629e8a968043042418282050f8e0fa400783ed003a005c5ea87ab155603142d9839f011e21c403587c70fd2003c0108151108a0e540a18c22840b2f5423584bb0212055c33a853d09120c943e6418d8ba2182a084c2c709760b1c0848157031a14f427e871106d219d43fe887510ba3d1c2428f4c831b0da4084816717ca15340a982c706361c4469280170ad60894007856506da06342e88205041e19d440442c782120c140ab87e906d20b1c1aa87f8858f0da40b38be5105a21641d1863307d2222432b8a430f1e3b441e48a4b004504261b48109003a005c182840b0f560b1c07683c702ce15340a98d2509e212c2163c1d302ce0dd40ab856f003a15ac00b8adf039e09bc301882d078a034411282c682130c1420587e9032a1eac0ab83e907da1fe406788891afe1b0439185b310e2140454d810908c2201a205c15708d612d420584a70cea0da442e440b891213f425d853d06ba1d34742840a897719d43f744b588d613f425881d306ea055c2b7801d0ad6005c09a83c5078e0344112826f01da180c163ccc119860b1c66544b183a6059c2a68153001e00842b9801d0ad6159400b8417039e06441b6836901da08146928223061a12d444c8517031a0e442e8820f0fa220143ff880088d719d43d7446186ce2162205c6750ff90f2e33a87f88793128c060846086ab21644bb884485732f543d641a78a0a1f8a032c3e907d6143c252806482bb065429e8e3501660e5c15c415382ae3aec1b8815302ba069c3e388450fd22c5c0d4c36b10b1069e0ab815309120dc41f48599034e1eec3e2853b0f6206540a483950961069e0ab81531d760d5424483e90b320f242a8874f1caa39f427f80f507961f5c0ca81a9097e02b40d38621073e19aa1e5c489001e008400e801714aa28ec1e5816106d61f621e5cf090aa10f260078021003a005c3ed8a55107905763e6888909121fbc29e832482a70dc475d815702a60d543e687af11121fbc0ae832594aa21420aec485079221d20a9c40b08d60f2c0ae81530976003c010801d002e0c941b587f0864b003c010801d002e0dac41187d9064a20d225dc36b0f4912c673f86148817057423583cb02a6102c3cd8b170f45102e1d3863502c2195c20587cf0fa607542cf889903220e4476c831f0fad102e75d81570cae13fc31a83a706aa05842a18195179215443a6874f0f1619cc26a873b095a102c0ea813517d111ae1e5815d02a63aec3d587f9105a0cbc3f48859162e21121e5c15d1d76055c1b584b107960d5431a815f075a066c32b8543077e12b427c8f430d7e1b04363873d0e3a1e5c235867287970eb40cd8ebb079512c61d6819b1d7621641e5c4ff1dee03c41aa874d17920d720aec15306e21e643db815d0f660f2c1b587bc82bb2f94197815d0f621ef458387ba87970e9c1b88ebb0f8e066c0b283e91792166420687c4865f075467e415397aa0cbc0a9879c865f3aec3d583710f320eac0cd815f0795054e1b8856b0ade0acc30181570bde0eac258854d0f32003c010816d078a0cbc3cd874302a6051469144b19d761eac1b8879902ae1e9431a8a430f2a1d541f3879a8703008c0f9c1f30701129e1d283a70ff911fe24e8a9e88db3d347ae440b87d2102a1aac3550fd214fc1df43558a7a14ec1aa445b97ae2aaa205c5990fed02761f4800f0042142c04e43e7979238d21e5c3e90b321d0c5e4840c879312a454f43bf87d21664440435587d2003c010801d002e16643ed41b38cba06ca197c50b0c723012182c4a1173506ce2a681a10961055e0d9887b10fa055c19787c282af06cc43d815710fa05c4182839b0cba0fa4007857100421594333815117c618ba197c513060b19d443c415790760fa4007802102ae21dc182835510f10c160d9887d0cea21ea0abc0210ae20cb443181b310f6003c2b58565002e12dc3118e4f02ae215c18f80b11006088c1028dc91b46082c11481f5105237dc182881282af00842b8832d036612dc727887b0c46003c010856501620da440182050f86055c1978147073e33fc0fa8812836706cc1b58856838f094475641b383660dc43e141b3946e21dc0e388790fc214441a5883b15ca1fd40d988ca838f21f451b883b077e1f0c43b854f1792071c3a680f10fc2172c7af87f5155a218a1dfc87709e6153c0a3816102ee1aac3a88bc9038d0dee68f8d3e86ab2f8c5ec8150838f21dc30a8878836721f41d98856825f14bc29684ee810313ec77a4063890621444278f45171212145bc831b00c60d5405680c118722bdc5018a6b072e14f40c981ad0d661adc35580f11e8e2d9404083691301020627f815f199206ca031c31b083e2604254812f1e7e2e2427f80630256031c0408a6b1b12064c5014081863612a40978081025621444278c39038e214442783be86ab02fc040812e868f160c2f18e690bf10d161cb8d62868717d42ad85f6866714f452a431d9d5e19a2177c0671d55092e0af824a83af093465f41bd997e194209acc4d025b0f641e083c7025a))))) (q (q (q (ReplayFast.packedGroup 6 0x6b409d80ad0aee2d9c24f814116d604244ba808918dd15de27d857706b916ee1cd83df072227dc19e85bb11e115de24184850aee2da22ddcb710b76307c5b6433d832602cc19e8b6b1e1a2db429e81ad0d6603c42f18b5b06d616ce2d88b70867b064c29f81ad0d661adc07886ab0bc62d6c5b885b316da144c79f897516ce057c19e45b38cea16ca2f1cf5f16e10b1672882c48bbf34041488c728bb3377c64e82911bdd173e2e78277050a343a2e7cc7504f231da103c26904ce158410342c5858a3a8a293c3ad0a4d17365498b8284fb09f42e6829711f91736645827f1925171e2e38b2b074e2ca22e3c3ab07622d6a2ddc67516b616ce1b58b6e8b6319d45b7457f9f5a174200cc0190016031229dc67514cd11e6145857e88cb28ac33a8a28881b066c6c38f46881313cc29d84ad074e18d432b854503363d1c20686bf0d82120c39e871d08961024232847913f5162e1cf80228aff09cc6f5456f8b221bb22b5c67513dd155633a8a168a870ca4193856d003209b229ac4af0a71101e02184068a5b18047c7452b8cea2422294c9130cdd149631a86c10df60e2a01ec03d1b0111e623c847b0bd6031c71d867289d70c6c68844a59fa6144c2838ae51cae083c4b48a5911ca197c2528b43059a2d0223ac135082d09f621e8d9f1bba09f46524115908213aa02bc2e700ae11d408a80ec8a47160401783f281db029c07645218afa08e4714410f821e2e8228bce6d070110e65f6843909e613e44d243098612145c530451f973e07a45e2451d9eb2001c5d0451992663d1c4b94517874a0ea459443ff87be33ca105c14307fd05f61d1820b02f914460ca8e7b0919143e0048f2289ef0d9c48c44e186e2247a26fc489083913562c585891d4513460ca8684899f14f43ab44bf8556237401144bb85c60b6225ac2df05b112ce16182fc896317542f344a785760bea029c23100a5125e07c85c288ff1d142f8411382263392029c59b00a511ce15f8d8e87d310bc1f4446f8cea286a236c4b3095e1624325862e88d70aac0114461809a03f4039445b89be1382220c27519650a06140844119260a0c64f444185320a146eb4281994a37741408e00887b10f4144829104ee365a21ec43d191e09cc64d443d84f20a2c644438783f206cc70e4385870e0e1220cc63b1c55102e6018ca287fb344c47943fb87c60da40f043f5885e0fd21b0c4ed06c10fa6016873887cf027c35a41dd806a077214fc29f01c90f2e2828d7c843b0e9c10e43bf89f2325a1afc58119f50ba62c382e886ab13e425f435384ae10f21a0c24506bd075e01d81d6864b2f3c010431385be19842b38610800b0f94002430581820c4a174c03507ed0b1e2ba849d0c1a11641fd8846857311bc2fe844f1c96391422e83fd07f63d647798d0881bb14f4236406395ee02cc16388f8809718fc025816703320f440e7404b8c7e0d244c0863f1d0614dc15c8b851d0614d41e2816d039e280c1cd8b71073e008c1c883dd06ce2ae4031813b0096037447c80b305f231f461582d5806e3d6206ec02301ba33f4249825d05e6352a025c851109e01bc0348b7911f2012c61c40638a7a06540d58ef91cfa01bc034874f16f223e471a849700c62dfa15cca03130214f41cd8b71032a0e7c1c884b7057205541ee836719da3be455c87e5046a33a2163c0ad1d82399442042b993020514501425f970a19d45c04253850e0ac40114243806e028c08e80c4843f093c65f41dd8b0e18740fc41c385d20d4a0d9c5831c5106a6145829118f1037606e82d8833f07bc004801d014e1122072c0b71cde1584004826c81070b64133819f039900961cf8e65035205a40d985cf05b2029c07480e505aa3acc136883f0ace15b42e9808302d20cb4012854d00a20d9c058836f0c7a12dc25785390cca012c0e1841909de130c305824f03ba008a102c5830bf107760ee82051a6a0a2c6f983351a1508162c08bf707ed077667b8d6f066a34ea0dbcf3f031f1fcc3054083873e06cc053826d0ace15840d4816905b2039441f8eb305aa173c07480e50c1e182c041818f02da0dcc3258664831f00842a681cb0a62063c32786490c9614820c7c49d0ba1020e0b383710ba2145c041818e836706a41cf854d039a14c429b819f04be099c1ee82f083530e7c1e98135078e0b64121834082af0b9c321409d87a205a2032c395063e0e940cd81650ee2131428e825280433b1404e802100ca21a433a886e80cb307c03281a90042055c28988610f520b343e041a9804206a40db81b3189a21a20d9c1b3035106de0d4809d0cea00840d9886e8353027418283cb0ff9019628783e9001e0fac00b8f3f00ca129422081df03ba02320a9c193036d02be1ce8022813b054c04e80af111104de1d986350d3e3d7a057c09d040a04dc1df83710ff21fa43e380af0ff20ecc0d44205813a054c01081b310d1054e75d8136813b04dc5ea809d001e0074555839d018902765ea802108fe21843ef87a9013a0dc43e0409d8a7a1d5c3a886ab02e201ac04e8f3b10c904de0108ec510d904b629e81930912033c23984cf026d0086010815302ae04b410287cb0fda222c7a180f10e9a0f9c1828886840b144c443888b0fda0eb4102853d043e220c27980d70571087e29e83e90ade15c42b585650a1a1464263839502762f9c10f8e7d09a6) (q (ReplayFast.packedGroup 6 0xf9c0eb8cbf000e02f479480f2817f0f44053c36701a9024e04383bd0786008c18d839f0d32038c33682ab06d62f4c4ce80ab0cb614d2043c31b07c6029c049839f07360dac1b38087017e184c0888114817f0c6c1f180a7073e0e6c1b58367010e08040db40a78636162c1f1409386360f8c1cf836b06ce024c011831b07c60e6c1cf8087036d024e0ff8e6f0076049a044c1b70045021e04382a3061e0a22043c089010a04ac04384a9001209b42fd818e8113029c0ab828904d9021e042812b024e12a4049801100b609b42fd82f0810b1e1413382d90256049c00880090952024a032c49b08f5018e0a1806480973bcc042403d87be09cc76d81cb013a018c025803d05aa24ca01ec3df04e63b6c18d80890396065404e804b07360e7c1c8803d12fa0a7c0da86b3035a01ec29f813b0946021c05f8b810c1e100418781b6836b03c412a403d84e60c6c04481cb032a027403183df072214f433a81b5035a2f9c05682f3027625fc2648f53007a13aa0dac53d0cea0eb40ca86570a8a1acc73e80f10f161d3c7a381b502a6134c26b84db018e0d7438786730906112c23385eb08fa2d741b58b7c85e709cc18d83df073e0a7e056808789463d4c0438201033d09ce04481cb013a018c02583df073e0e447a28273053e23d433a837111ed0a7e14f82d594ce19d41b88a68853f02cc0ca8657075a0dc414f853d0cea06b43598e7d01e23a1c3a7848d02a62df42678b33018e180435e8b76853f02cc0ca82550d7e39f476881ad14960df429f8b3104b62e04186850d058a06da139c195112625f4059853d0cea06b44bf86b301e20dac28c425594ce3d1c1b48b6083970e4404480630cae012c4d783ad0336072c12d837d0e0e1b1477b891f135e3d1c1b489f483970f7c0e58f4513fd072e02589af07be072c031867514020dac4fa816501120eb432b839f07221034204827313fa142c1e882c51a65072e0e580630112012c4d7830d075a0f7c1e88d5e8397018c044804b135e0eb40cd865707be0e444f3825d06fa1c1c36281cb1a960eb40cd82f5114e3b6c4ff8ef7123e0dc433a8a0083970f7c1e98d5080c7012c04483df07360e7c1c88a6b1406066c04e89810a262e2429e83dd06d22d947a386bf00c61cca0aec1b70146067a099ccb914f504267a78448813b0f740e5825b02ba02740b88089032a012c1ef839b073e0e4409981550212051467681cd19d2014407241cd851633da099ce65095e16642648e510a1e04cc759876f0a7104265328b2f170a195c08483ad081a0f0c5af41cb87be072c1ee811483970f7c02883dd03fe06de014827d0396359a0aec3df00a20f740ae8029022a073413e415d809605745348a6b07ba0f4402883df07360a7c0cf830f036e3c3429d41b782e20554532814519e619c467c415d87ba0f440288089032a0f7c1cd8391021209541ee805104fa057414f819e82bb0c3c151860f0c1606dc24187f31712057425488f88513183c30584a90fe509f60148d5684ab0f7c12d8029022a07366b381ff039709cc69d41098cae3d0c1d686bf1abe3b441be82791b090276044825d0566012c1ef839b073e027408483d31aa2081c3c28d851a660a5c640410985660f7c1cd839f0212081c0d4c785033f067c0d48d3b0512321a0cfcd2d1c2231f2084c0890096027412e83df07a2354204ec3a9075629aa025c3d1009601de1ef8f448097073403b8a6f039a0cec0e6807707be012c12a8348809702240ca809d07ba073403b83df07360e7c1c8853d00961d3c73e81ab035a04ec0e5819f0049012e1ef8e350692300419780e9021219d40254109821223da0e5c3df108102761ee81cd00ee02241ef839b073e0e440e5827d010627e412e809c84fb0e441cf839b07be022403b81cd07ba012c0e5c27d15ca141c53a84e702aa0b6402881cb032214dc3f282d504ba0c045018b85157205141798d0085ab3cfc55082d5165e2cb403789e70a7e3be2180c25d0756365423c8dd884fb247c4c0896512fe195c1d58a4b0c623b443c78675148625f42a48978839b0f7403b804702aa0f7c1cd839f039a00941e8819e839b01dc02383df01120e6c1cf83d102d201441b5832704fa05545018981170a05146778ceb06f233ca0cfc4b50a9a067c0e681cf00a209b4298856706c109f60b48327060209f46af83791ab509f613c827d1b090c066a5827d1aa10b5659789e7028a259213ec3a70b8e2abc17582f911dd034e01b82d5067d01de1b8807680ff10f413e407782ce144c04483df07360e7c1c8804b00ee04d423a8169039e06440cc80d3109228045c38b3317ca03a47a788f716fa2b3c05984890b9901de03b8369032d01de1d58167056602a41ee807680970f7c5c4804b171501de12e86570c6a0c044248a01109a292c768878f14862df403b807f11ed0c0632b8675033227fc5258ed10f1e290c3398b7b0bd6152a0cbc19716c102a613382d901520722069c0d3109904262448b7c813b0eac6a8408987360f7c7a28b6d16e202244ba867506e22dba044c39b07be3d145b68b710b620e6c0b8839f07be02245318b7113ee011c5b58155028a33dc0148025060212d467c854b0ce22da467985ef0269011e1ef862b0a1602740234089873627dc0c983df07220cf447885bb0bc61afc0788e7d0e9a3b6c5b6853d17ce) (ReplayFast.packedGroup 6 0x12742ba845d15c60c3418883db169e008c28e83ab01a20e5c66d409389223914238809284172f1c31880b115ae16e47308a9a83632f1c4cf8a2902aa2e041ca8b1702862e741e2833a80cb06c403281e083972f1c5c08b1706d62e720dfc61308b2101c22e41ab81622b5a093c1ab0152153c5168127037e24a2093ca2d0a9e049c1b58464824f13fc516837514121cbc31a80b90e8627f41c586fd0eda049a0dfc37108c9049e0ac81268153082c05481aa835b074c1cf88991a2d02a605482b3061a06b40b381d3078e11d41b88d73016214dc3328d090fca267401181bf036d06b6186853d06e20c9405c874306d206b435f80f11cfa1d3410b84cf00460e7c68485330cb619640e58ca7058d072e5de8675177d06b60e582551e8e24e2054c375035a059c0e983710886345c1ba80230152087e12e827c835b0dc405c87430396065429e854f088602c4246825f0d7e0e5473e821f035a008c05683111a120e7c2998d8b056109565cf8f471509085e0ca83448417085c0d5825506460c340ca853d0a9e02e4296874301620dac12f83950666082c2448ad084ab0c3412a80b90e860c3429e830505e2022c0f48161099a2dca12ac98504aa02e4045874305e6265c3838755099d085e10b81ab067a0dac221433d86460dac05c8743064a14f42a7815504be0e5419981430906122c244851103960f1419d83ab110a2efc15c8bc286770ffc68c432386d6095210bc1ab042e0c162a7825504be147c0f4893884ab09544d14217835601943a1821705e3065429e898516be0e5410580b11579085e0328743032a14f41788023072e02cc0d686b30d6e39f438086ab0e9e133c179821704262dcc559831701150bce4d184ab12f50bc61ba8311073e3424045866d0a66196c5e982a508be02c4693416b862205aa0d5cec503560dc42138bb085130f246288304830b12740c241ab85e20a220c8c39107be06ac0c88e8285e33b145d9867506d62ec2144c28905e101ee059807a85130a241ab84ff01723b143a18b8f142a2dac0b0815b0a7a1a9c26680b10dee2ea4562808b041a0c345a242f19d8a2eca144cec5131d087e05983990359076e1e682e88253038c0e440bf94d205945008b77170e29a427d80dc817b0a3423540b981720c6c03284a31ea6029c1b683710ba21e4c2c487788173019418d81db083e030425481850dda04a40444065863602fc144839f055a0aac33680bd00ca012c10f8e4880cb0e74144404b86360a241cf80bf055619b42c881eb055a02f405c80e300960f8c65f80b1043e0214178860b0266019468183ce8513008c14482f307be02fc18d81b6860332ec19c8ca885e70bcc14483df017e0c6c08a802285e70c6c376858d1ea50bc618d81110c250b66027859b16710a2618d82891ea50b562378a18853f132c058406587da0192144c0bf06360a246d88023051b2374146829f04ea0a3c6cb429f9b3e0a0c6c8428d91ba3f4414a8c3285130c6c05f8087810e008a140c0a31d6619a2139cba514e629ec1d38a8a843300f457940bf817e04a20efc5690b7a18ba0dfc26b05a209b2094c31b1d8a128c732860f06463b02093c0b1139503ee01e8022813b0e4403d80fb0286027205fcec5063604a41cf80e30cda1a6405f81d50b3e02ac0df80b1095e14e432d8bd3092a0a840eb8126837f012c18d837302530e7c1b78218817f0e7c18d81ef037e0e841f181df0cda012c1ab83730692021431682730542075c12780bf0c16120c0998a57174e04a4140898b141e0ccc5ca42819cb212944bb8a5e84e7342432d839f0cda18b404281ef06360ac426081210266183a0dfc39f00960c6c0df80b106e6086633681ef0c961894314860b0bb604cc0fb8bd3041f002465f41f783de04cc2ab41bf873e19b4310804b0636083c3158349031a16dc7a941b58cea29fa0c6c1f7050206d427f8161037e063413941bf89fe06fc50c8d9d14f906fe0b084ff037e08620dac1b513263ebc4968b07135106d627e8675036a2652140c281134a0a244c8428182c20a045da8a2f160e2f2a140c1610a0a063450b828114f507de0fb8a73130e282c5d185051b3907de14684ff053e19d40fb429f941e367453b428d9f6a2622144c97712750a060b08f5d098a1b040a1873f17ea2e1a139cbf50eee19d40788a1b1fb229fa10cca3303d2025c4de41b59ec21ddc33a80f11e8e24fa0c6cc611ec1045e7538668814f183c2d18612810b1964313866680cb0fac032802080970d9c04283d9036a0dac05383df063619b4334862d0c4e197432d8117055611ac7e6812117ae392430785a30ba2012c0a0411783de1304099860f022e12a417882190319097e12f8b8284ab19d44d041cb950e19d454241b5810a0f7c18d836b0cd23d4c32c8d7108a504ce3008021108d04a60998cb914b60eac54540f3954a1f1a053c0a706ce31441e440bf8252055c30740a7810a0f7c05340938a66151c77940878502021c04982770881024e0438de9051a326a043c28f052209e464a4085810e0f440798087010a0c6c1b380bf0cda075c65f80bd024d0216049831b06ce021c1de83c304e2021405f837a831f0af46dc413b959219d456540f3810e03cc13880bf077a12ec1e8837a82570e5c2d9404b82aa007c02540f3810e0f0c1e2831b0126008c1cf866d06ce))) (q (ReplayFast.packedGroup 6 0x46469841f9848e183a0d0c189066d03fe113890b046a307462b82c301fe11a40758c530ce20d0c0d082fe836706cc61b823b1b5506ce11b823518b104461858235045230f2026c04d0222311c0d981c58c1e09c41298243097d06e608c8d5c8367183c12981111c02380c2ea8d990b06115c2f281b91bf50446307825308ae04447138daf06f2387c2c181f9028f1da4368411184a6013425f811104e2051c1218c36828f09c412984bf0516090c62d411184a6115422b804d097e028c01180c102222fcc5f88dad186e369c2ea85810bca1d8434186d30dd60b046d28385028e333433e8d8d048e182a0a3c2e3038a3482088c04d0215000673887610eca1b4c73381f90366373400082bf0ca9042e129845704be182c24e8247021604440a385831ce212c43b081f90da619f466e410b84ae042a12fcc5b18aa06e47384205986e0a2c62d41dd831234c20d0c7450dd5051e6708e1d0cfa39740fc4111987a10ec6a2825703123c12075c2dd068101c66e6833b1b950136307804d04a611547018d991c0217541a3807119aa160c0758dbd028e19f2075c04d04a60d5c25f8253009a36647008e030baa0d1c1388583014600647958d0701d6319c36840eb9c6e161419a8e051be20d6c731407184e238042ea8bfd17fe12fc12980a3022203ac6de83610c3e1e1429c8385058e068461d404d84a6115422b804d00e2008c12f837903ba36ac6d383071999077614583511c460c1c70e407184a6115422b827101820aac7128daf1c3e10bc0ee404d84a6115422b820500460de412f804d1b5a369c66685d50b0203f40388d8d08e6051e36a87470bc101c6251838e809b008c129845700560a2c1a88e1d009a03f42c3826d1ba611cc34586d50db61c5434783f700e212dc0b8814702aa3472136c25300460a2c1ae80fd071d097e01183790f12120c25f8253014604441368bf11b5a03ac2ea8d8d06c2097c231851c84db008c1bc8789097e094c051802b051630346078c0b1c3a161c0758dd308e6097c36a84630e2a0fcc210842d0a3a11cc36c870d057e031c011825301460b8c1b084230ba611342f6826d1e2a0dd439483b9076e05941a7871c81d712d430880eb0342318a102c25308aa115c25f80a304e203041558e271b5e160c10286c90da21b2c36986830dce15642f285d3067e3754179833d071f0914450433f982630540278211094e0acc70c838504dd0bce1c784be855709c425f825301460cfc5f98bf11b5a369c2ea85810bca1d8434186d30dd611cc17982c11b1a33341558da4867f09c425f8253014600ac1c386c90da21b2c36986830dce11cc17982c1067e39c46068c111ba6385c155c0eb05be0e140e2c1c505550c1e217830681d70b7c075438f848a242a1bcce27051636ba1b0c5a105660b8c34086d7084509ae338847e84bf008c25f83611c4e11cc15f825f0dba174c3a2826b06860b8c338842286c30a2c6d785d504bd0d7e7138dad08e600ac72e8386868b0d146c6435d824235ea1abc1211ab90d4666a828b19c10d166de828b1ba50cf601583870da21a0c19f80fd1bf6380419e8e02867f33746718ce1067b161c634433b83f2306c160430586e2025217ec0ff057a16d417e8c450ab1091e02d824706090cbe38b872a864708440008e28860f00b42bd846114f2165a182c037023a1bfa12fc4731c0e097a179c0fd09650bc63248c4885db177424a42eb819a033c4f642ab85562f4c0558c62839b33b40e68ce8835735ec0d58d30858f031405180a1071d069600c81a484c701ac62740ed84c603b215cc1d907c501561e386e101d20152154c3070c150a5e62380f719a909f61088e070be10016217800484bf16842f941df8abe077a12ac57b07e908261e38208849713a41b041ad87d606b210fc02b0a41087629f83be843300b41af414f8a1a053a105c4f91489082619782ea81230aa4048414d890e092a03cc49d00f2240a0a0c4fb175901e6228814107f212740a68078835b15942b881ac829f053c20141d585c2180a0e5c1850cc906ee2258458835b04cc1f68f81004106ae14b8c7e830b14dc32c81c90ef6139c276865082fb18843bc41598c9619b2093c6ef0d39045e1558d27055903860148cf681a7130425f409d872a06ea032c1591efa0832025cec500960dc4093804b0a2628a45d78195178e195c0328a83035a0da40118b9d072e0e9c12f84ab063e087438285eb0df60d44104809d169e05f40d5409d861a2b7c1e380e10c1e182c05882ed093a1fcc13640658a262f145d78369173a25dc5c0404b80ca3d14762804b024e2ebc4cf81cb1451012e093899f1452220443f80650872034c5dd849d00961d0c15c8bc1027a2b5c034890f1506153404e8311073e34240718185014e14bc2998f34813b2ebc01180b3013a226408b821f169d027610c809d02861adc3558fa481a7049c5d780650836012c0698bc1089e12440df845d061a0c443c28b4f0363087c01140d3824e267c3a1806b145201945e38439178a0b3454181b1073e08640aa8023162e050c0598b9d184231c40b680d2836338e410540659d8a0f7c2c783df024e2ebc43f8881133e019454181d50e862f1c33686690c42024c5e082551776140c1058bc506d62e741d381b084ab049c1ef887f110219a40498bc10cb2196c29987431452) (q (ReplayFast.packedGroup 6 0x163460c8c5b0cda314462a85810bd21d942ae85230e92106c25b81df0ba1032e0658231045e056462c40cb988e08cc0ac8dfe802f07e407c8dbd068a005c08880cb046d005e0fc86a504a603e46de8111006e363402c8bf9046e0d4c7d682c7002e0cda07cc1f9007603e4045c08b060903e60fc8253097e028c01d8037018a09c402c84310d4a03e45f88dab06a63eb406581f904a60b1c698801783123c1c00b81b881f3094c01b8059086208a45fe8dff06a63eb421b8dfb0226127404a85d1030e162426a8d0701f23812089c253006e01646ae83d90312044c0f0838d03a100ee088803b1b3101ce0278072845b02dc73785611e5d07e6188830d03f219a47498f3d1d4e145a115cec5050107e60fc80a3053a19a47498eb283f3046c66b866c83733c7433484711511046e18880610045037e08d803718c901861f0837a80bb113c0304021837207e418683170c12124422b805d0042037c395842f0e321d9c1168239045508b65538acd01a22322115cdad1b26175c2f0410f8abe088202ec05d021d06fe0df8c368043008470e422587b634520fcc5790afa36b20dcc1b91c4506fe13f8c42837336ac13f8de681bf3384666827f19a100d615783808043369c13f8de4803b00740dc8035003a3b0c33485330c0a395c0df401d803a0b1c01a802101bd03e625c804a81bf00d406f81a104d9037e1b7801c804317fc30085fb0042250204fc3d91ab900ee1158c46803b03e401a809f01be007433680b90c2e08d465f8d2705ce00ec0c0c297193d007600e80de81ef349c33640df813e03e41638035097e366413185ff0c020b8401082511b7a08b418e8dfe813f00d413e82ad003b03e45fe8bff006a0a9433680b90c2e027c64f80870bb6007430984910c0616ac2d68ae31d2606cc13781571eb600440048cd5098603dc2778c471aba0604047401d806a176c3368591058e168c00e409f8cda164405c80f91c020b1c01a804103f20c946eb85d7057e37fc30985790922027c0628f1d08ae09c42d785e51bf6037c3b284450aba1cac623409f9bae004404f8cd501be0b2417580d10b5e08946fc83c5136d0afe33685910b463c72156c035097e098c058866d0c5a0b0a131c26d0069078e19a8d0681f303e40f181b98942184a07cc1b901f208d615f866c81f319b407c862b03720b1c31480350c4a04cc025832503c6184c2418621056e16bc1b881b3046a08dc4e689c5191a24620dcc36f01f106ce74980d3015606cc0dc40f983c619b401a80b90c2e098c13e825105f2008c08b82e105ce08dc15080f884fb19b4163827d0581098e05c8617054a098c17b825084c719b4131827d8c5a02c2131c2a50172185c0f18035055a021c16e85690b5e17f40c78ae31d2611141b3836d065209f40fe8a1f04c624b213ec27d05e2310c15a8c3c85e30b8c33a8a1d00d624aa171c92f00d6288216ec325058e3c72156c0b90c2e00d4136866d1d8a075c156401d8cd23b14779801d04dd078e0f18d71058e00d409986590cd10b1e0f581ef097d0b0e0f782c18266021405841e38172078a156c15703f2033a0f1cd71006a168c33681e3055a0c9415b82bf897e045c06a42b783de176c4a042ad8ba23b0c30b825105ee0a964f8827d8ad627ca128c9cf0d4227420f1cd71006a168c0f181ef04a21e6c78e42518c0a09b412881f9013509b676280d283c7093c25f40d3897e176c069409b83c6026a11bc237045208c46d542379b1a08dc6e8426b9af235142e18cc6846b145411a804904bf1454208803b0469091e1238e1a84970b9c76e424799ba170c6e64235997e18da0fcc2a1088d03e611a80f903f108d66588231192107e666f8231199d063e0c78cd1056a333a0c7c2b7031d078e0828101195d07766668cd9066a32f202dc05b198d014e0298daa83ab176c2d781d483670a841404035806a06cc30541c58b4209f20dcc2a508bd06ce12781a18cda19a465f853302c70104024845e80e7009c039412183ae19b2081c0cf0202242c65a8cb318fe32442ea82bf08e616841ec86dd04d632aa07fc8cf11a219d4466409b9832040c04d40cf819e306407c8c1c810f0ab404340eb94923062067c0fd020231b2064ccbf0cd903060828d7680b703f4616404d8b52193c1784035809a089c01a80c1019e016c6de84311bfe183c21d80c90129033e0608035011b06e4129405b8182016c1298037006a0134113808d019306246ae40c1806a094c067804d006a366406082711c0612fc623822b1b7a08e46ff80eb1bf219c41138bff0b52092c5fe82530146183c06480c4818300d470184bf1b320134623822b1b7a08e46ff80eb1bf219c40158e010baa160c12980230bca03043b2860f0aba115c6fd83f300da22d2067cd5d0242183a064c00706420d8c21a88b500da288201ac035038a370401a8379097e013408881b301d6108c33882f9116900d60268253006a0324307860b0197008c12980c1044e10ec04a81a103b903260fc860a806b008c12980c1009a089c25f81110366242c01a8daf186e333407e80eb1b4a19c445a4035844e242c2db81e3046a316c62e8bcd183a17542c185e501fe0b0c07587610eca1d9c341848308ae314c38587410aba1bac62a867105d20f9401a83430be20bfc1f980cb0192033c2ce84f50cfe0eec0b184dc8477) (ReplayFast.packedGroup 6 0x4009823f0002000c2d780050386005c04382e1081e0884008805f0aae0ef479283fa802f0014009802f0469004e0008003000a12fc00b80130c25005e302824505c21a8c02e81d4802712440ea4003800a000c3054005800a090400040058622000400282d3002608840088ec504cd004e2b38ec50d2900160008005006a08f40d0400580260014188800f0002005c2d782db062e088200bc013003a008c0008317061a005c18b8609093a037c0108c5a803b00040f685a90c0e013a009c00100060c5c18d8311061a005c00985af001e088200bc02b040600440874013862e182424e80df0622008c18d8021037d003e0038d9a800700042d481ed0231000600780010026094c12680030002003c009808b1ba636f46488291010e089c61e810106061b9c34b801d199e005c305401d804e040414884e28027000c0078001002600fc309824d044e36341a280b1096e115c0ed8dcc8027000c6e9800f1b7a000461e801304b2374430980b1096e128c2bc802f1b7209e42eb84571b9a00b438b82548027000c0078001049e30f46de82271b1a01d41a280f501fa04141b68ccf1a8a373c0f08457038218140388dd4800702e4000836f0062003c00180870c16004c00bce9302ad004e007800304a600041268031001e182c0018253058e00041138013003a005c2c98e5104e200e408882c10b2a00dc2da82bb19b500e61ec826a803b004c1298e01188e37fc64f801d19aa15e40138e51013209c434d80b4806f23ac474867511d900c600780030119004e06781808007003c00080030026047412b86128027003c0008003007e184c305824d006e089c25f824300ae02c41b6836700a209c424e8457011e00e400980310996398c02c81dd057a0bec3748e670cf60e1c029403f84ae0002001c00f0002089c02d861304b2128c22b80b106da01cc13882a1007e000a039c04100320544200402f81460a847ca4017802e02541238303005e1ba4373868d0d2e026c039842f09c6337a04dcc59092e307204ac0eb0522388c6708e1d057a0fa200bccb11966306400b8cac811b0004045c24f04a5013e5eb81b8807f022c02782b305760ad401f404f809e0bec37486e70cf61d1c34382110ab2388a045ce011bae37fc6fd85790bae0cba001cc4718b6310c15a82fb0dd21b94373867b05361d1c0f380030ab2084202dc001001e0c9416380e680b337c40f18d9880930894212402b854e3e52007c3170001001608f8d7a800302e40fc800501160002002c1f9000a182c000866d001e00ac0eb826c80570b9411a400f81720f8c0c48ae30129001600285a303f20b1c08c4005800207e4307843b038e35c42e885a71e0602e412980370cd201641a9812e800300ac00081f9001e001201fc18f1a9e00fc6f1400f858e19b4312862b0c5208d409980490192314400782b704be06ca024c66d0c4a0b1c314813304d900767008c471bfe37ec00bc579085e00b416c4005800207e430984a30056005c0fc8005187a06846de84bf00ea176c07e8ccf05ce3b1424a4005803a07e400b80010056001433680ff197e001c020823501aa033c0ab814b01d900fe0a580ee803b07e425f80170056094c11582710002001430980ff003a00fc07e839d097e034c0ab82b319be1b7c343403f98b630dc62c85830b360f6472182fb0dd2399c33d8322803b016c1f1824b0782055a002c01d0cda38046238dff0af200fc4888d07009e079407f8cbf009201041678dfb193e04fc002403f9c0215e412984bf1b3208ac1388147043d00ae00081f90c1500060fc8017005630f46de80010c0a373c082803e80eb36f46e983450216363201fc5a30c0a0b1c05c879f037100060fc80170056183c0d08dd51ba636f412983451b1a115c000402b82b202e401f802b002e01d40468605013603fa046c075005600fc0fc8017010e080413880f9020603fa03ac0f7005500fe0fc8c470056005c01f8605187e032201fc04f1c02380c089809f1bf100ae05c81f9002e00fc12984bf014601d4046802b0c0a388408280fe805736b4015801d0c1e389c22b84731c3a0d7c36a858704e21b2c38a8f2b03f634740a482e8811b12fc129808d01861814060822b04e203fc09081051b5103061ec80c101fd030e02780cb0186008c1bc81130845023612984bf01460b1c062808d0b460462090c02b0b0617e474e86cb020a1b9c2538e14823335c4088c3251e3902361388253097e028c3078457093a11543f982ab1b5e387c6da83470bf2156c36486cb0da61b9c19f407583f2005c01f820518b612fc046860518ae0bf460e8ec502ad00fe62380b91c0236642c1802b009e094c00e8111008600fc6fd8d07013e37e40898e030c0a37f410c842b0e321c6c367869103f6050c03a41138baa19c416581c4822338046cc858304a612fc05180c504e2051c2fc410b805629c2065c253097e028c30780c3129612743f9408d986e183c0858c5c807709c4062401783f2005c01d808d0196184c0928d44819702340fc803b002e071c1298d8d02320cda046c1f9007636f400b811103f203dc6488dbd1ba60a441448022807700ec09081f9002e00ec04682290476094a046c121011900ee00b81f90076032c0898231045e31643368cbf008203ac07c4113988e08cc6ff82890401005e0d0801681f3)))) (q (q (ReplayFast.packedGroup 6 0x1934323864b03de05bc74b402f81ea008c0598c7101c200bc0e64027804e00ae1b8802106de012c1b5802b0125010e1cf80fa802300440004031927e24dc2e58934804f012c0a4802101ea003c2a781e102aa009c1b5839f079e0004679839514ae2d2c72c8b94804f008c0598c710f0a0382010cec5004200c40258021004e02e4478804311960dc444b404386d6210a018c0b9009d009e00780b9117900860258027017206540078067072a06bc48a80210b96226c1b4804c804f0dc4013804b01720dac42180311196026a018c0431125009e1b8800f06d602e444788b911862c5c45d40118732008a007c011001e2ab40e981670a9a153c018837106da16cc013800111320e64011831100b319b4071811700e20722018c011001e074c0b3854f06e20db40138001072a01cc02c8128804f0db405c8aad03a6059c1cf83d107ba008c20b81cf1ae6009c0cf8f2b006206da039c0b900a623dc5b182cf004605ac1888135078e01cc778404f8a56241a026c8ff0cea240200bc3c7002d011e1ca8000804f14dc3f2401186d2003e7628011001e13fc29e854f009e050c0468027073e0c44000866d072a1884023816102b61aac3448f370ea21e0c02585510c5618b42418d090c26029c2db8f6110da21ac7794047873e19b4310854f00020e541888b9510aa214c33a8b930c561894025841d091601d45c64027811a003c0278143002213fc29e854f00460e6402680010d6e39f43558e910e9e056c7d28551099e120c0138047013219d4560813d1731026655f813d172d02360278011001e02e429e854f011a0e7c000866d072a188448488fb0cea05844838f370c56012a046c00f009e13fc05c853d0a9e008c1cc8001011a056c0f486a90d56242472a87510cea15444838483008e009a046c54f009e008c1cc8001001e004405c853d120223ec33a8a99066623fc35b8483008e3a44013407b8bd60ec4339404f80220d2405c800f0022010c028802b8056008c1cf83110cda18843158117009607bc0a2841d0906122c3078e99014e176c41c8e80805714f42a7803d00a620dc5ad802b156204c435480691cee395404c40438a7a153c3d088ef11e2019c0298023073e04c4336804b0c423baa015cab104262d6a008c54f00f600441cd804300010046007807b028605b41e284ff017215342a7802b073e0c441b3800101c619b41b5839503a2188408b807103de055c132805b0c1e182c24185b71ae211b420c84351c6a1d4439f86ab02e605dc26d864500222b22015c367001e14f403d81430a9e008c1cc8001032239f43a7855107be3a0c29b816d078a35cc1b580b90fca023407f84890056013c569867515a900ae07f816d078a35cc011869307ba0bd40158f2b19d902360fa8ce907ba022e795819e80f73b141e2805102da003c27f80b90a9a14f42a7836b059e019c03485b300a6008c1cf83110cda038c310811703a207bc0ab860f0c1601c413284830b6e35c4236805b1c6a3dac20c875109b2136c21a873f0e4619142198b7680e30bb4055849500db14d44ce4053807a014a033c8f90cea23da026c39900f5010e1cc80ae801f3b14007402b87ba0f7c015400f801e010c4ca87bf0cea264c02381308087003c04580b90a7a153c1ca8001008601342a78395000202e429e86570cea0e7c0118047113601c44c482171f523afa021c54f01160e54000800f017214f4021804d913a0e7c01182171cfa1d3c2678f2d1335010e1e2854f01160e54000800f017214f433a836b01e61f2444d839f07be008c10b86b31cfa1c043a7806d099e25bc4cc830d002e14246868067033d003e04580b90a9e012c0aa8149001e26543df88970cea264c021839f0cda015431084df1319010e1b5854d011a008c00080b307be31c45ed80e10f0a009418782d3009a182a007c08b0096052427984ad0a7a15040ca8395001e2a440d786b30d6e39f44d48e910e9e195c25e86150e1e0fbc24181ba801f153c04583950002012c0a484f302aa02e429e839f07be008c1b58a91080a1adc73e86211d221d3c25e861507de120c04d80b318e2003c5eb8477039639140218ba0813722742e588948117026c02587b90a9e260433a897f01160e7c098409b8172224c04d809392e625d43dc854f012625e4045839f00a9022e4ba808b12a600f40004093930214f433a897f0cae0e9c31a87bb0f72122430a874d0e9e1e2c73e86730126085c2f5896500460aa468485bd0b8a3bca04dc9810cea0dac4bf40998906009e01380a8812b1e4474440938c6a0ec4570408d8116255c1cc897481170e541cb895280f3153c00040758cd22b8c32d857480e71b343b1860a80e326a41d3898880070284001404d848a013202bc32500ad015602a866880db195c62f405f80ee163a02ec0770cd1016e2b981ac80b318fc0cc4057829e01e202ac3250125014e1cb800080870c943328533184a116423b801900863d3c0c2404f8c02015201fc48501021d4c2a840399a1e383425c8e0e806f0f541e981b6806b1d5439680da80631d2c012402d8326062c73c8152805702cc17a8c7c804f08741aa83ef02f9008645989151182149c483401d946628641d689bc802f05a408440138826281a008c01100d201b44cc4011921a01bc44d4005986e308c19a8c4e800700640d140018172) (q (ReplayFast.packedGroup 6 0xdc4010405b873e3b141b9807d0022015602a8ac680b3011c4c8405795760da44a44055808e2ad2027c39f008d01361b484f680630e540a48031075a346201fc093123e248448b8635063e05ea013c027073e089c7628311194e19b4325864d0c8e18a431281170c16176c0fb813317a600240de402b873e01f40254027862200b4013802b073e329c336803f009a0da40278001072a2e1c4bf88f7109a003c008853d09fe01a4534862d01ae1d6c6848ef316fa031c29984150bfa1202027cb8b13522f2c48a806913bd01360158027073e3b14653803f032a19b40268001072a2e1c4268b63001e004418a863514d2021431683191a123bcc59980a71d2e120c2df80be809b011c5c5403f873e3b143368bb9120e21b45da80110a7a003c3168a7d1a123bcc0538483007e264c0af8f6a807f003c53e801106d22e4c0b283b301ba015c0a04027804e00b606c805e804f089c02c837300560e7c762802d0a9a0f14007816d0002329c33680e3022e18840e880c702ae01c407482df0c1e182c02d8265090616dc6b8846d08320d9421a82d70afe002c278804f015a01341ca803f12fa2dec5ba80271dd22a6a026c991120a2db45db8bab00d2050c31880ba805b089c02c837300560e7c76281e102d60e841e18001005a06541ca804d0cea015402e803e809b260453588f900d20132016cfd300ea13f433a802d0b6636744ca405d813225f202cc39f044e3b1434c866d01c6045c02c81d302ce072444c807080b30e7c01585130cda18841138117194e0da402c819500020e540cb834d00ba195c33a8a67108a3d7c18c81370d822cc42f5873f04ca182c27285b716ea19142ba808506ed01761cf866d171229ac428801109fa05941d2862d01ba34247798483014d01661cf866d0c42089c08b8ca70a260da476280590c6219d453d8b9110d22db40c98f5f06321afc3608fd31caa1cfc1328a9d09ca012c5d580850c5a15d474b405986d23b141cf866d033a1a64289822714fe2dc45db8b9510de064c0088633063212bc28680850c5a3f4c6848ef31d2e16942d38fad05de060c0bf878c80ab00041ca8a66807f00041ca88f48057089c762805906e600ac046803f1466286445989bd125a057c7a186c10d56104c7618a1e807f089c02c8373005602341cf8ec500ba3b0c653866d022e194c299862104b600fc03780810c6202842828099136a16e4322877f1cbe2a6c02a89b6814318c448b8925075a14042dc86450eee1dfc3c58e5f0ce62a6c2f588af124d020649789bf1442069c2dc814d018e03345138d3d13e501be453888d116a227c45685050c62066c1d685b900de19143bb87810e021db41be837f066205e201fc923143622ac4d98a110a0a18c40af85b90e4a2fea015c22700b20dcc1cf8ec5005615341e2816d01421fb43f588b3145e24b4034866d01c6045c0e8815700e2099406380e90c1e182c51285b708da35c420c8435143e00fc040851b0aa61c82050c39f044e01641b9802b078a05b42a68ec5194e19b4071811703a2055c03880c701d2183c305805b04ca0b7c24185b708da35c420c8365086a1864196857f001613c402780ad014222c44958a23143a01a40938026814319d445a892f144e288417180271dd20202015c22700b20dcc1cf81e107c60f0c05088b3137a24b401589f0814301640f0822706e60e7c05083e3078602ac33a89bb1162026449540ab844e22d449789bf005627ca050cec5013d01661cf82271d8a0da4289805903a6027c336811704b602ac4dd8a0b014228ba055c0ab003a02ba054c0a9140501662898369073e089c762805905660f8c1d08135013e19b408b825b015e26ec5058a2f13fe28c40cd8fbd063e195c37c8ed106fd02be0558a3303fa28344de8657033638b477f837e815719d45018a0f015325dc4df40a192ee27fa04fca1b0aaa286202cc369073e089c76283e31d3e0f3c0b38058811b01dc046409b893228441668a1281333d0c0af8cb681270eb41d389b0811b0f1415c407380e627a41d58a0e80eb089c4c88a7b00562412039c07307460ec450d407393d60e9c4f9404f8cda32fc158402b80d200aa026cb35171603342828d8880570bdc0668c2b00563312017c563065500ae21f8d20804f01a4083402193a219d44e7401180560c340138021009614b40268011073e19a433686590c4218bc6b882a90c2617ac241812d083a05245be867516fd004676280270a9e008c0178001002204aa017c021004602cc026819300560c3407a804b09e60e441ef803d0ee62a4c0a48621090600bc33281a5184901367628027001e153c016804d00460e7c000839502e90136007802700563b140168195061a14b4010804b0a9e02cc1cb804f15261224540402d836a29f2015cec5004e00ac68b8022805700ac0c980270042012c2a7804d019a01cc2d98399005a06bc1da8bb880e70ea402983930059013601080b30056009c025854f009a013c7e9404d832613cc29e8b3316b22d240a480d70ed6086c5a6402b9d8a012c279800f005619d4026404f8166014c1cc86ba809b29ac2688a7e8057009c02584f3001e153c5348a5d14fa10141ca862100023a541ef839f04d206c2013cec506e2012c01581490a9e003c01080f503c205545ee8027061a0dac017839f016219b408b86290c4a) (ReplayFast.packedGroup 6 0xf7c5ef8be10736004c011803d000600e46748ca10cc6339c0db40198026008c2a1832700320ff200ac3dd07be004c011803d002a356c19a801f19d900560098023007a0f741ef828b0072005402c403987be007e009802302ba022a00dce6d06b2015200bc39b07be0f7400680130046001c03b836906d600fa006c01300460d640728114800f0f741cd83df001a001c00983590111001e00280130f0a0a8c05180170412159c7958007008e0092006c3dd0736004c011803d00b639b405b8e6f1bda085407284cb0ac6002c025832d001a00e400f801b06020ce413b85d880b70f7c02d404780260c4c023822280b7004c0cf802280b30f7c67b404f9d8a0f440288013009e008a01ac013006a08b4020405784c209143054017864a005a02acf3d0fc9007600e8a02806b004c01a8022805700ac0d5400d80aa176400684b90bbd015613c82850815002608a8013042a08fc0588fc9001600247e58e651d66009416281a308b5007e6fa8ca904ee378200dc5cf1a09005619a8d6e801b26e464c40058026008c00283dd03de07ac006801b00fe02e40624005800a004c01181ef03d60f5c146400580ae004c01181ef03d600340f88015071202e402a80590f4e219c761851310be1efc047801f0fba01ac1cc800480b3015c0098023072600b400040558026008c2a7805503de07c41c4801300460fc403c405780ae3b1441b40578026008c0f781eb00ae207c186828c80af02e4009802304ba1e84009802303de1f5423b839701663252020ce6f0082021a02ac3930001011e0b683c5039d00a61b48028805700ac14a8293190d00ae63c82991a7500a600980230a9e3b1401483c301720c341b3836b008e07841f1803f01ca00aa01fc0b903c2004c3b781b7033e057473282a300063acc2b0856d007e1992023c02906ce0c3476280130046011c1ef804f81aa013614382810519011e0b6854d061a02e41e1801311323a0c0e7804f0a6214dc0cf80a5036e12d40124029809a0f7c76280130046015401483c5010600de1ee81b6805300f401b8057005206dc69d8d85062e011a02bc0130f0a0f740cf403780260f4c0d4803680ab0f7c009820700570d9c1ee802a809f004c741853706ce1f92026cec50026008c1b3836b01aa004c071866d009a07cc3988e651d4e01b4134404d80261e14030828c808f07d4294403f8a6a18ba01ac2870f0a0a32018ce510946360430985c90dd900ae0ff8114804f004445340219406003c5c4401d93ea0ecc4d7401381720084086802101b20084018802b0a2600740098077004e012c0aa8145006a0dac72d8ac1155e0f640ec8677072a346201ac0130a7e0084018802b0a2601dc0138373006a00fc0238ab7013a28fa023c1950f0e28e41ca81ae807f3e9c0af8a408063004c01581950042144c00e8027128e01641b58395129a06bc023402b8042007400980271d8a231c55d805715620dac01a8143159228f42828eef03263b3402586a71cae03c4669848f15850076010810d00560084289834b002601dc0138ec506e601f472d804b02aa0f640ec8031028a13e400e8ab914720e9c2624031928a00c44a7402b9d8a009c010807700262b2c289894906962ac41b9814300fa396c02581d909f228f41d984c4803b2c5c0318a4080270084762802b01620d9c1b68507003a22a4502892115ca283c4d88fe11e861b043558ec300250076010802b0162395c283812306da01441b3836f00ee3b1457280850652013418f803f02c2007431989770152227c1d38ec30932301c4da8429136d00764de801d146614947a3403f807e24ba026c8ab124626cc761809a805700840138ec5139200ac02689c7138a274401a89ab03360eb4105804781b2012a01ac311011900ae01380211d8a27242898919069627141b9802b1cb613e44e881d9012e26aa010c0271d8a00d4010804700aa0d9c028804f172101567628ac7009e2ad2023c021006a011c0b88311004e3b1427f800f073e07843368d0902d6196c1d0800100aa0d9c02883951b3a29b202ac39f1d8a016c08b83c304de083c2604021806a009c01089cd06ce282a010c03500420dbc1b386f31419008601a8027138e0dac0104035808e0c44762803500aa0e7c653866d00ba0dbc0588051010a18b40a18d090002194c1ca8bb510d22edc31983cb1de61a9c2e0878b1d2e182c03d8fd280bb009c0238035069605c402d405580be00d602381610622009c7628035139a285c3f487e706de02c40288a2f0c660e7c3368d09146218b43298ef3074e2c7c2e0805c806b011c1888ec500aa0dbc0588051073e329c042866d1a1218b432982d5006a1fb45198ef3074e18d42e0838b00bb182c37d8094806b0d2c27f86330cea1fbc45a8ef30b82029c74b860b090627cc03985eb0bfa0e2c51386fd01a200d202ac04702c2009c1cf866d0c42274433a89cf005609244e24047804e3b1402a839f00ba0d9c028836d1242011c4c1405d80ae01340238059928a0da4557404d809a271a02ac0271d8a0e7c02e805f00aa01441b6805880bf0e7c33686210622329c1a58ec50022003c09880850c5a017c028836d03c205ac1d083cf031a04cc425405f873e00441888ca70262009c76282cf00020e5409d405d804e01744e6836d1255017602e836f06da269c496405d9232))) (q (q (ReplayFast.packedGroup 4 0xf840074011802600a402d8051008e008400c80050086028c02a830d084609cc0148013004e03d401d801d029e0042010c3d7009d00660288019061a0014009802701ea010c006805f00610066002802701ea078400980210146006402186688043004c013805705ea010c009802b00ba0c5c6ae8c7d0532359a007c059005500160298029004e010c0028061001e27d444c8057004219d4500813106de012c4e284f300ca1382030c01313fe010c030405380a23b14009806313fe014c5b64063801a074c0148013004e010c007891f138a27d410986a70dee0084018820d061a015a014c013008600a401689ff00c300041cb8ec516d9017e0f082d080b7010c74940278172009c01688f4804f010c00280670262009a02bc057005a2cc202bc043000a124c098801113cd002602d83df1d8a002201ec3830079005602b80151c1609d46f54015851e005202bce171bc609e46fc404d84e2015a020c271008100c6138804c804709c401840138026008a02ec2710459000e138800280b709c42b7405984e2081a02ac2710f09011e13880e4807f09c46f6403d84e23aca01cc2711811006e1388e64803309c430f401784e202da00ac2831bb10036009801a800f0e6c1ef83dd001a02e400b83dd000e0f7c1cd80130046006400a8d2f033e) (ReplayFast.packedGroup 3 0x27dc003800c802300b404f400f80260f7c1ee80090172007a006c66d0c5605541b7800d06d6004c0ce803107c21e32005c399000b00b4002800f0026010c0104005800a003c014801300860c5c1eb8389023600cc00b800b005d001600780050052004c0218019003a009c0088015062e0114000802b050609ec6d9402b9b2a0a546f54027801e004c021830d0043008405e401d801e010c00e830d017a003c009804300430144020401d808600740288034803b0064007801300860c5c1ed804506f5006600780050052004c0218087061a0124008c0570612298c1d78b5a801f004c021805100b6011c0088253061a)) (q (ReplayFast.packedGroup 2 0xf740038139001200fc00180230121000e1ef83dd00060452004c3df07ba000c08a83dd000e002409c829f03fd001e1ef8003006e004a001c01307ba0e6c00380b106ce0f7c00d801101460c3c01e8665001e183c22b84c708b602e40268025000500460cf801b0272058c22f80a300710036008837106de) (ReplayFast.packedGroup 0 0xb4762800300020014006800b00250016001800100260e4c00240038026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24551 : (runProg 6 (evenMask 217) (s24551,get4 s24551 0) p24551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4264 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z931 u90 90),(R (R Z5124 u78 78) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1774 102),Z6461,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2823 120),(R Z7656 u118 118),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z180,Z4676,Z180,Z180⟩,⟨Z1103,Z5295,Z1103,Z1103⟩,⟨Z2048,(R Z6924 u16 16),Z2048,Z2048⟩,Z3327⟩,⟨⟨Z365,(R Z4848 u127 127),Z365,Z365⟩,⟨(R (R Z1226 u32 32) u56 56),Z5451,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u43 Z2250 43),Z7215,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3589⟩,⟨⟨Z596,(R (R Z4990 u90 90) u127 127),Z596,Z596⟩,⟨Z1500,(R Z5638 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R Z7371 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4372 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R Z5164 u78 78) u127 127),Z985,Z985⟩,⟨Z1841,(R Z6748 u16 16),Z1841,Z1841⟩,⟨Z2946,(R Z7783 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z225 65),(R Z4752 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R Z5327 u90 90),Z1127,Z1127⟩,⟨(R u120 (R u102 Z2089 102) 120),Z6974,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,Z3412⟩,⟨⟨Z394,(R Z4909 u78 78),Z394,Z394⟩,⟨Z1278,(R Z5498 u127 127),Z1278,Z1278⟩,⟨(R u45 Z2306 45),Z7266,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3652⟩,⟨⟨(R u109 Z660 109),Z5044,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R Z5697 u127 127),Z1572,Z1572⟩,⟨(R u49 Z2588 49),Z7435,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3998 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4450 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1020 92),(R Z5207 u127 127),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1885,Z6801,Z1885,Z1885⟩,(R u64 Z3057 64)⟩,⟨⟨(R u102 Z289 102),Z4781,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1157,(R Z5362 u127 127),Z1157,Z1157⟩,⟨Z2179,(R Z7054 u16 16),Z2179,Z2179⟩,Z3463⟩,⟨⟨Z470,Z4937,Z470,Z470⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3722⟩,⟨⟨Z758,(R Z5073 u78 78),Z758,Z758⟩,⟨(R u96 Z1601 96),Z5838,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u120 Z2661 120),Z7507,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4520,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1067,(R Z5235 u90 90),Z1067,Z1067⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),Z6860,(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,(R u109 Z3151 109)⟩,⟨⟨Z340,Z4810,Z340,Z340⟩,⟨Z1187,Z5424,Z1187,Z1187⟩,⟨(R u107 Z2227 107),(R Z7141 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3536⟩,⟨⟨(R u43 Z522 43),Z4963,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),(R Z5593 u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2507 113),(R Z7336 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3810⟩,⟨⟨(R Z825 u78 78),(R Z5097 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z6236 u16 16),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z7584 u118 118),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4312 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z5132 u78 78),Z936,Z936⟩,⟨Z1784,Z6569,Z1784,Z1784⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z7661,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z185,(R Z4708 u127 127),Z185,Z185⟩,⟨Z1107,Z5304,Z1107,Z1107⟩,⟨Z2058,Z6933,Z2058,Z2058⟩,Z3339⟩,⟨⟨(R Z378 u16 16),(R Z4858 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1232 96),Z5459,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u107 Z2270 107),Z7230,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3596⟩,⟨⟨(R u92 Z608 92),Z4999,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1513,(R (R Z5646 u90 90) u127 127),Z1513,Z1513⟩,⟨(R u113 Z2550 113),(R (R Z7392 u16 16) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4396,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5178 u78 78),Z990,Z990⟩,⟨Z1849,(R Z6766 u16 16),Z1849,Z1849⟩,(R u126 Z2983 126)⟩,⟨⟨(R u65 Z237 65),(R Z4756 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,Z5335,Z1138,Z1138⟩,⟨(R u120 Z2094 120),(R Z6988 u118 118),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3433⟩,⟨⟨Z402,(R Z4915 u78 78),Z402,Z402⟩,⟨(R Z1302 u90 90),(R Z5509 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2311 45),(R Z7293 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3683⟩,⟨⟨(R Z693 u16 16),(R Z5055 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1586,Z5719,Z1586,Z1586⟩,⟨(R u113 Z2605 113),Z7455,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4458 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1026 92),Z5211,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1889,Z6821,Z1889,Z1889⟩,(R u92 Z3087 92)⟩,⟨⟨Z304,Z4790,Z304,Z304⟩,⟨Z1162,Z5370,Z1162,Z1162⟩,⟨(R Z2204 u110 110),(R Z7060 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3488⟩,⟨⟨Z478,Z4941,Z478,Z478⟩,⟨(R Z1331 u28 28),Z5539,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7317 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3741⟩,⟨⟨Z772,(R Z5077 u78 78),Z772,Z772⟩,⟨Z1610,(R Z5861 u127 127),Z1610,Z1610⟩,⟨(R u120 Z2667 120),Z7520,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4110⟩⟩,⟨⟨⟨Z158,Z4536,Z158,Z158⟩,⟨Z1090,(R Z5244 u90 90),Z1090,Z1090⟩,⟨Z2006,Z6871,Z2006,Z2006⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z346,Z4821,Z346,Z346⟩,⟨Z1193,(R Z5430 u127 127),Z1193,Z1193⟩,⟨(R u107 Z2234 107),(R Z7173 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3547⟩,⟨⟨(R u107 Z551 107),Z4968,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R Z5601 u90 90),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u113 Z2512 113),(R Z7340 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5103 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6261 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z7601 u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R Z5139 u78 78),Z959,Z959⟩,⟨(R u107 Z1818 107),(R Z6588 u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7697,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z190,Z4736,Z190,Z190⟩,⟨Z1111,(R Z5314 u90 90),Z1111,Z1111⟩,⟨(R u120 (R u102 Z2078 102) 120),Z6950,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,Z3359⟩,⟨⟨Z383,Z4891,Z383,Z383⟩,⟨(R u120 (R u96 Z1242 96) 120),Z5476,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨(R u107 Z2274 107),Z7236,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3620⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u113 Z2557 113),Z7411,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,(R (R Z5186 u78 78) u127 127),Z996,Z996⟩,⟨Z1856,(R Z6773 u16 16),Z1856,Z1856⟩,(R u43 Z3005 43)⟩,⟨⟨Z258,(R Z4763 u78 78),Z258,Z258⟩,⟨(R Z1147 u118 118),(R Z5341 u90 90),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7004,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3439⟩,⟨⟨(R u1 Z414 1),Z4922,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1313,(R Z5516 u90 90),Z1313,Z1313⟩,⟨(R u109 Z2324 109),(R Z7298 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3707⟩,⟨⟨Z724,(R Z5061 u78 78),Z724,Z724⟩,⟨Z1590,Z5740,Z1590,Z1590⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4468 u90 90) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5219,Z1031,Z1031⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6833,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z310,(R Z4798 u127 127),Z310,Z310⟩,⟨Z1174,Z5397,Z1174,Z1174⟩,⟨(R u43 Z2213 43),Z7098,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3496⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4952,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1381 u28 28),Z5574,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2457 u16 16),(R Z7324 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3760⟩,⟨⟨Z776,(R (R Z5087 u78 78) u127 127),Z776,Z776⟩,⟨(R u96 (R u92 Z1652 92) 96),Z6044,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨Z2678,Z7534,Z2678,Z2678⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z162,Z4604,Z162,Z162⟩,⟨Z1095,Z5252,Z1095,Z1095⟩,⟨Z2020,(R Z6901 u16 16),Z2020,Z2020⟩,(R u64 Z3220 64)⟩,⟨⟨Z351,(R Z4827 u90 90),Z351,Z351⟩,⟨Z1199,(R Z5437 u90 90),Z1199,Z1199⟩,⟨Z2242,(R Z7179 u16 16),Z2242,Z2242⟩,Z3566⟩,⟨⟨Z565,(R Z4978 u127 127),Z565,Z565⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R Z5607 u90 90) u127 127),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨(R u113 Z2518 113),(R Z7351 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5112 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1753 u38 38),Z6314,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R Z2809 u56 56),Z7634,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4360,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z5145 u78 78),Z980,Z980⟩,⟨Z1833,Z6722,Z1833,Z1833⟩,⟨(R u113 Z2928 113),Z7773,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4745,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1115,Z5321,Z1115,Z1115⟩,⟨(R u120 Z2083 120),Z6964,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3375⟩,⟨⟨Z390,(R Z4905 u78 78),Z390,Z390⟩,⟨(R u120 Z1246 120),Z5491,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 Z2297 45),Z7257,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3639⟩,⟨⟨(R u45 Z633 45),Z5026,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1536,(R Z5679 u127 127),Z1536,Z1536⟩,⟨(R u49 Z2578 49),Z7425,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4436 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z5195 u90 90),Z1005,Z1005⟩,⟨Z1880,Z6788,Z1880,Z1880⟩,(R u107 Z3035 107)⟩,⟨⟨Z276,(R Z4771 u90 90),Z276,Z276⟩,⟨Z1152,(R (R Z5351 u90 90) u127 127),Z1152,Z1152⟩,⟨Z2175,(R Z7012 u118 118),Z2175,Z2175⟩,Z3456⟩,⟨⟨Z455,Z4931,Z455,Z455⟩,⟨Z1317,Z5526,Z1317,Z1317⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7302 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3715⟩,⟨⟨(R Z749 u16 16),(R Z5067 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1596 u32 32),(R Z5751 u127 127),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2648,Z7492,Z2648,Z2648⟩,(R Z4070 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5224,Z1038,Z1038⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z6851,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z328,Z4802,Z328,Z328⟩,⟨Z1180,(R Z5418 u90 90),Z1180,Z1180⟩,⟨(R u43 Z2223 43),Z7119,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3503⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4957,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1385 u28 28),(R Z5585 u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2490 49),(R Z7330 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3765⟩,⟨⟨(R u96 Z813 96),(R Z5091 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 (R u92 Z1657 92) 96),Z6137,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u113 Z2718 113),Z7570,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z176,Z4656,Z176,Z176⟩,⟨Z1099,Z5262,Z1099,Z1099⟩,⟨Z2043,(R Z6917 u16 16),Z2043,Z2043⟩,Z3318⟩,⟨⟨Z356,(R (R Z4837 u90 90) u127 127),Z356,Z356⟩,⟨Z1213,Z5443,Z1213,Z1213⟩,⟨(R u43 Z2246 43),(R Z7185 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3574⟩,⟨⟨(R Z589 u28 28),(R Z4984 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,(R (R Z5624 u90 90) u127 127),Z1477,Z1477⟩,⟨(R u49 Z2523 49),(R Z7365 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3859⟩,⟨⟨Z906,(R (R Z5118 u78 78) u90 90),Z906,Z906⟩,⟨(R u102 Z1768 102),Z6366,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u120 Z2816 120),Z7652,(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4288,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R (R (R Z5126 u78 78) u90 90) u127 127),Z932,Z932⟩,⟨(R u102 Z1775 102),Z6463,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2839 u127 127),Z7657,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z182,Z4684,Z182,Z182⟩,⟨Z1104,Z5298,Z1104,Z1104⟩,⟨Z2049,(R Z6925 u16 16),Z2049,Z2049⟩,Z3328⟩,⟨⟨Z369,Z4853,Z369,Z369⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5453 u127 127),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u43 Z2251 43),Z7219,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3591⟩,⟨⟨(R u92 Z597 92),Z4991,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1501,(R Z5640 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2529 49),(R Z7372 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5173 u78 78),Z986,Z986⟩,⟨Z1843,Z6755,Z1843,Z1843⟩,⟨Z2962,(R Z7787 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z226 65),(R Z4753 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5328,Z1129,Z1129⟩,⟨(R u120 (R u102 Z2091 102) 120),Z6975,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,Z3413⟩,⟨⟨Z395,(R Z4910 u78 78),Z395,Z395⟩,⟨Z1279,Z5500,Z1279,Z1279⟩,⟨(R u45 Z2308 45),Z7269,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3654⟩,⟨⟨(R Z665 u78 78),(R Z5046 u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1583,Z5699,Z1583,Z1583⟩,⟨(R u113 Z2602 113),Z7442,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4000 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4451 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1023 92),Z5208,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,Z6809,Z1886,Z1886⟩,(R u64 Z3063 64)⟩,⟨⟨(R u102 Z292 102),(R Z4783 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1158,Z5366,Z1158,Z1158⟩,⟨Z2195,(R Z7055 u16 16),Z2195,Z2195⟩,Z3464⟩,⟨⟨Z471,Z4938,Z471,Z471⟩,⟨(R Z1328 u28 28),Z5535,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7308 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3724⟩,⟨⟨Z761,(R Z5074 u78 78),Z761,Z761⟩,⟨(R u96 Z1603 96),(R Z5842 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2664,Z7509,Z2664,Z2664⟩,Z4096⟩⟩,⟨⟨⟨Z141,Z4528,Z141,Z141⟩,⟨Z1070,(R Z5236 u90 90),Z1070,Z1070⟩,⟨Z1996,Z6863,Z1996,Z1996⟩,(R u126 Z3191 126)⟩,⟨⟨Z341,(R Z4812 u127 127),Z341,Z341⟩,⟨Z1188,Z5425,Z1188,Z1188⟩,⟨(R u107 Z2228 107),Z7142,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3540⟩,⟨⟨(R u43 Z528 43),(R Z4965 u127 127),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1395 92),(R Z5595 u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2508 113),(R Z7337 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z6245 u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7597,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4318 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5133 u78 78),Z941,Z941⟩,⟨(R u43 Z1789 43),(R Z6585 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R Z7663 u118 118),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z186,(R Z4728 u127 127),Z186,Z186⟩,⟨Z1108,(R Z5306 u127 127),Z1108,Z1108⟩,⟨Z2067,Z6934,Z2067,Z2067⟩,Z3351⟩,⟨⟨Z380,Z4870,Z380,Z380⟩,⟨(R u96 Z1235 96),Z5461,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u107 Z2271 107),Z7231,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3606⟩,⟨⟨(R u92 Z610 92),(R Z5001 u127 127),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1514,(R (R Z5651 u90 90) u127 127),Z1514,Z1514⟩,⟨(R u113 Z2551 113),Z7399,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4402,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R Z5180 u78 78),Z992,Z992⟩,⟨Z1850,(R Z6767 u16 16),Z1850,Z1850⟩,(R u126 Z2984 126)⟩,⟨⟨(R u65 Z239 65),(R Z4757 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u118 118),Z5337,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u120 Z2095 120),Z7001,(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z3434⟩,⟨⟨Z403,(R Z4916 u78 78),Z403,Z403⟩,⟨(R Z1304 u90 90),(R Z5510 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2312 45),(R Z7294 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3684⟩,⟨⟨(R Z694 u16 16),(R Z5057 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1587,Z5720,Z1587,Z1587⟩,⟨(R u113 Z2612 113),Z7456,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4032⟩⟩,⟨⟨⟨Z87,(R Z4459 u90 90),Z87,Z87⟩,⟨Z1028,Z5213,Z1028,Z1028⟩,⟨Z1890,Z6823,Z1890,Z1890⟩,(R u92 Z3093 92)⟩,⟨⟨Z307,Z4793,Z307,Z307⟩,⟨Z1166,(R Z5372 u127 127),Z1166,Z1166⟩,⟨(R Z2206 u110 110),(R Z7065 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3489⟩,⟨⟨Z484,Z4946,Z484,Z484⟩,⟨Z1360,(R Z5541 u127 127),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3756⟩,⟨⟨Z773,(R Z5082 u78 78),Z773,Z773⟩,⟨Z1612,(R Z5867 u127 127),Z1612,Z1612⟩,⟨Z2670,Z7531,Z2670,Z2670⟩,Z4112⟩⟩,⟨⟨⟨Z159,Z4542,Z159,Z159⟩,⟨Z1091,(R (R Z5246 u90 90) u127 127),Z1091,Z1091⟩,⟨Z2008,Z6872,Z2008,Z2008⟩,(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩,⟨⟨Z347,Z4823,Z347,Z347⟩,⟨Z1195,(R Z5431 u90 90),Z1195,Z1195⟩,⟨(R u107 Z2239 107),(R Z7175 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3551⟩,⟨⟨(R u107 Z556 107),Z4973,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u92 Z1446 92) 96),(R Z5602 u90 90),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨(R u113 Z2513 113),(R Z7344 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5104 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6263 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2787,(R Z7608 u118 118),Z2787,Z2787⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z5141 u78 78),Z960,Z960⟩,⟨(R u107 Z1819 107),Z6590,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z7703,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨Z191,(R Z4738 u90 90),Z191,Z191⟩,⟨Z1112,Z5315,Z1112,Z1112⟩,⟨Z2080,Z6959,Z2080,Z2080⟩,Z3366⟩,⟨⟨Z384,(R Z4893 u127 127),Z384,Z384⟩,⟨(R u120 Z1243 120),Z5478,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2275 107),Z7239,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3632⟩,⟨⟨(R u45 Z622 45),Z5009,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1524,Z5660,Z1524,Z1524⟩,⟨(R u113 Z2558 113),Z7414,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4418 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z5191 u78 78) u127 127),Z999,Z999⟩,⟨Z1862,Z6779,Z1862,Z1862⟩,(R u43 Z3009 43)⟩,⟨⟨Z261,(R Z4765 u78 78),Z261,Z261⟩,⟨Z1148,(R Z5346 u90 90),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7005 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3451⟩,⟨⟨(R u65 Z437 65),(R Z4924 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,(R Z5518 u90 90),Z1314,Z1314⟩,⟨(R u109 Z2325 109),(R Z7299 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3708⟩,⟨⟨(R Z746 u16 16),(R Z5062 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R Z5742 u127 127),Z1591,Z1591⟩,⟨(R u113 Z2617 113),(R Z7464 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4470,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1032 92),(R Z5221 u127 127),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 Z1931 109),Z6848,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3105⟩,⟨⟨Z314,Z4799,Z314,Z314⟩,⟨Z1175,Z5400,Z1175,Z1175⟩,⟨(R u43 Z2214 43),Z7099,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3498⟩,⟨⟨(R Z507 u78 78),(R Z4953 u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),(R Z5576 u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7325 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3761⟩,⟨⟨(R u96 Z809 96),(R Z5088 u78 78),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u96 Z1653 96),Z6068,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2681,(R Z7535 u118 118),Z2681,Z2681⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨Z164,Z4612,Z164,Z164⟩,⟨Z1096,Z5253,Z1096,Z1096⟩,⟨Z2021,Z6904,Z2021,Z2021⟩,Z3237⟩,⟨⟨Z352,(R Z4832 u90 90),Z352,Z352⟩,⟨Z1202,(R Z5438 u90 90),Z1202,Z1202⟩,⟨(R u43 Z2243 43),(R Z7180 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3569⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4979 u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R Z5619 u90 90),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u113 Z2520 113),(R Z7362 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3830⟩,⟨⟨Z883,(R (R Z5114 u78 78) u127 127),Z883,Z883⟩,⟨(R Z1754 u38 38),Z6316,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2810 u56 56),Z7636,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4366 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R (R Z5147 u78 78) u127 127),Z981,Z981⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z7777,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4748,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,Z5322,Z1122,Z1122⟩,⟨(R u120 Z2085 120),(R Z6967 u118 118),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3380⟩,⟨⟨Z391,(R Z4906 u78 78),Z391,Z391⟩,⟨(R u120 (R u96 Z1247 96) 120),(R Z5493 u127 127),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨(R u45 Z2299 45),Z7258,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3641⟩,⟨⟨(R u45 Z634 45),(R Z5028 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u126 (R u96 Z1549 96) 126),Z5687,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u49 Z2579 49),Z7426,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4444 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z5196,Z1008,Z1008⟩,⟨Z1882,Z6794,Z1882,Z1882⟩,(R u107 Z3041 107)⟩,⟨⟨(R u102 Z277 102),Z4772,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1153,Z5352,Z1153,Z1153⟩,⟨Z2176,(R Z7032 u118 118),Z2176,Z2176⟩,Z3458⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨Z1324,Z5527,Z1324,Z1324⟩,⟨(R u45 Z2330 45),(R (R Z7303 u16 16) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3716⟩,⟨⟨Z750,(R Z5068 u78 78),Z750,Z750⟩,⟨(R Z1597 u32 32),Z5802,(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R Z2651 u56 56),Z7493,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4504,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5230,Z1042,Z1042⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z6852 u118 118),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z331,Z4804,Z331,Z331⟩,⟨Z1181,Z5419,Z1181,Z1181⟩,⟨(R u43 Z2224 43),Z7137,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3505⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4959,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1388 92),(R Z5587 u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2495 49),(R Z7332 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3794⟩,⟨⟨(R u96 Z820 96),(R Z5093 u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1659 96),(R Z6170 u16 16),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2720 113),Z7571,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z177,Z4664,Z177,Z177⟩,⟨Z1100,Z5263,Z1100,Z1100⟩,⟨Z2044,(R Z6919 u16 16),Z2044,Z2044⟩,Z3322⟩,⟨⟨Z357,Z4838,Z357,Z357⟩,⟨(R (R Z1223 u32 32) u56 56),Z5445,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u43 Z2247 43),Z7191,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3575⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4985 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R Z5633 u90 90),Z1489,Z1489⟩,⟨(R u49 Z2525 49),(R (R Z7366 u16 16) u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3860⟩,⟨⟨Z907,(R (R Z5120 u78 78) u90 90),Z907,Z907⟩,⟨(R u102 Z1769 102),Z6368,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2817 120),Z7653,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R Z5127 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1777,(R Z6480 u118 118),Z1777,Z1777⟩,⟨(R u120 Z2872 120),Z7658,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z183,(R Z4690 u127 127),Z183,Z183⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨Z2054,(R Z6927 u16 16),Z2054,Z2054⟩,Z3335⟩,⟨⟨Z372,Z4854,Z372,Z372⟩,⟨(R u96 Z1229 96),Z5457,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u43 Z2252 43),(R Z7223 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3593⟩,⟨⟨(R u92 Z599 92),Z4996,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1506,(R (R Z5642 u90 90) u127 127),Z1506,Z1506⟩,⟨(R u49 Z2531 49),(R (R Z7373 u16 16) u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4378,Z35,Z35⟩,⟨Z988,(R Z5175 u78 78),Z988,Z988⟩,⟨Z1844,Z6758,Z1844,Z1844⟩,⟨(R u126 Z2973 126),Z7788,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4754 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,Z5329,Z1132,Z1132⟩,⟨(R u120 Z2092 120),(R Z6978 u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3417⟩,⟨⟨Z397,(R Z4912 u78 78),Z397,Z397⟩,⟨Z1299,(R Z5502 u127 127),Z1299,Z1299⟩,⟨(R u45 Z2309 45),Z7270,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3656⟩,⟨⟨Z688,Z5048,Z688,Z688⟩,⟨Z1584,(R Z5701 u127 127),Z1584,Z1584⟩,⟨(R u113 Z2603 113),Z7453,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4452 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1024 92),(R Z5209 u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,Z6812,Z1887,Z1887⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z294 u78 78),Z4784,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1160,Z5367,Z1160,Z1160⟩,⟨(R Z2202 u110 110),(R Z7056 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3465⟩,⟨⟨Z472,(R Z4939 u90 90),Z472,Z472⟩,⟨(R Z1329 u28 28),Z5536,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7311 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3733⟩,⟨⟨Z764,(R (R Z5075 u78 78) u90 90),Z764,Z764⟩,⟨(R u96 Z1604 96),Z5854,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u120 Z2665 120),Z7513,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z4100⟩⟩,⟨⟨⟨Z146,Z4532,Z146,Z146⟩,⟨Z1072,(R Z5241 u90 90),Z1072,Z1072⟩,⟨Z1997,Z6869,Z1997,Z1997⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z343,Z4815,Z343,Z343⟩,⟨Z1189,Z5426,Z1189,Z1189⟩,⟨(R u107 Z2229 107),Z7146,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3545⟩,⟨⟨(R u43 Z531 43),(R Z4966 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R (R Z5597 u90 90) u127 127),Z1412,Z1412⟩,⟨(R u113 Z2509 113),(R Z7338 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5101 u78 78) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6247 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7598,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4320 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,(R Z5135 u78 78),Z953,Z953⟩,⟨Z1807,(R Z6586 u118 118),Z1807,Z1807⟩,⟨(R u120 (R Z2889 u118 118) 120),(R Z7669 u118 118),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z188,(R Z4733 u78 78),Z188,Z188⟩,⟨Z1109,(R Z5311 u127 127),Z1109,Z1109⟩,⟨(R u102 Z2076 102),Z6937,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3353⟩,⟨⟨Z381,Z4873,Z381,Z381⟩,⟨(R u120 (R u96 Z1236 96) 120),(R Z5463 u127 127),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R u107 Z2272 107),Z7232,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3610⟩,⟨⟨(R u92 Z611 92),Z5005,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1515,Z5654,Z1515,Z1515⟩,⟨(R u113 Z2552 113),Z7402,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R (R Z5182 u78 78) u127 127),Z993,Z993⟩,⟨Z1852,(R Z6770 u16 16),Z1852,Z1852⟩,(R u126 Z2989 126)⟩,⟨⟨Z247,(R Z4759 u78 78),Z247,Z247⟩,⟨(R Z1145 u118 118),(R Z5339 u127 127),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7002,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3436⟩,⟨⟨Z404,(R Z4918 u78 78),Z404,Z404⟩,⟨(R Z1305 u90 90),(R Z5512 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2320 109),(R Z7295 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3686⟩,⟨⟨(R Z695 u16 16),(R Z5058 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1588,Z5722,Z1588,Z1588⟩,⟨(R u113 Z2613 113),(R Z7457 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4460 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1029 92),Z5216,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 Z1904 45),Z6824,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u92 Z3094 92)⟩,⟨⟨Z308,Z4794,Z308,Z308⟩,⟨Z1167,Z5383,Z1167,Z1167⟩,⟨(R u43 Z2211 43),Z7073,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3491⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨Z1371,Z5569,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3758⟩,⟨⟨Z774,(R Z5083 u78 78),Z774,Z774⟩,⟨Z1615,Z5993,Z1615,Z1615⟩,⟨(R u120 Z2671 120),Z7532,(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z160,Z4544,Z160,Z160⟩,⟨Z1093,Z5247,Z1093,Z1093⟩,⟨Z2015,Z6892,Z2015,Z2015⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z349,(R Z4825 u127 127),Z349,Z349⟩,⟨Z1196,(R Z5432 u90 90),Z1196,Z1196⟩,⟨(R u107 Z2240 107),(R Z7176 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3553⟩,⟨⟨(R u107 Z557 107),Z4974,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R Z5603 u90 90),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u113 Z2515 113),(R Z7345 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3821⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5108 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6280 u16 16) u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2801,(R Z7614 u118 118),Z2801,Z2801⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R Z5142 u78 78),Z962,Z962⟩,⟨(R u107 Z1827 107),Z6592,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2893,Z7770,Z2893,Z2893⟩⟩,⟨⟨Z192,Z4739,Z192,Z192⟩,⟨Z1113,Z5316,Z1113,Z1113⟩,⟨(R u120 Z2081 120),Z6962,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3372⟩,⟨⟨Z386,(R Z4902 u127 127),Z386,Z386⟩,⟨(R u96 Z1244 96),(R Z5480 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u107 Z2276 107),Z7240,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3633⟩,⟨⟨(R u45 Z628 45),(R Z5011 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1525,(R Z5662 u127 127),Z1525,Z1525⟩,⟨Z2575,Z7415,Z2575,Z2575⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4424 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,Z5193,Z1001,Z1001⟩,⟨Z1869,Z6781,Z1869,Z1869⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z270 u38 38),(R (R Z4767 u78 78) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1149,(R Z5347 u90 90),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7006,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3452⟩,⟨⟨(R u65 Z440 65),Z4925,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z5520 u90 90) u127 127),Z1315,Z1315⟩,⟨(R u109 Z2326 109),(R Z7300 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3710⟩,⟨⟨(R Z747 u16 16),(R Z5064 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1592,Z5744,Z1592,Z1592⟩,⟨Z2626,(R Z7483 u118 118),Z2626,Z2626⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4472,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1033 92),(R Z5222 u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1973 102),Z6849,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u45 Z3117 45)⟩,⟨⟨Z317,(R Z4800 u90 90),Z317,Z317⟩,⟨Z1177,(R Z5402 u127 127),Z1177,Z1177⟩,⟨(R u43 Z2216 43),Z7109,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3500⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4954,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1383 u28 28),Z5578,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z7327 u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3762⟩,⟨⟨(R u96 Z811 96),(R (R Z5089 u78 78) u90 90),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u96 Z1654 96),Z6069,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2682 49),Z7536,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4138 u78 78) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4620 u127 127),Z165,Z165⟩,⟨Z1097,Z5255,Z1097,Z1097⟩,⟨Z2032,Z6905,Z2032,Z2032⟩,(R u64 Z3270 64)⟩,⟨⟨Z353,(R Z4833 u90 90),Z353,Z353⟩,⟨Z1204,(R Z5440 u90 90),Z1204,Z1204⟩,⟨(R u43 Z2244 43),(R Z7183 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3570⟩,⟨⟨(R Z587 u16 16),(R Z4980 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R Z5620 u90 90),Z1466,Z1466⟩,⟨(R u113 Z2521 113),(R Z7363 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨Z894,(R (R Z5115 u78 78) u90 90),Z894,Z894⟩,⟨Z1755,(R Z6336 u118 118),Z1755,Z1755⟩,⟨(R Z2811 u56 56),(R Z7639 u118 118),(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4368 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,(R Z5160 u78 78),Z983,Z983⟩,⟨Z1838,Z6739,Z1838,Z1838⟩,⟨(R u113 Z2937 113),(R Z7778 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z218,(R Z4750 u127 127),Z218,Z218⟩,⟨Z1124,Z5324,Z1124,Z1124⟩,⟨(R u120 (R u102 Z2087 102) 120),Z6969,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,Z3394⟩,⟨⟨Z392,(R Z4907 u78 78),Z392,Z392⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨(R u45 Z2300 45),(R Z7261 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3642⟩,⟨⟨(R u109 Z657 109),Z5039,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u126 Z1554 126),Z5693,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2586 49),Z7429,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4448 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5197,Z1016,Z1016⟩,⟨Z1883,Z6797,Z1883,Z1883⟩,(R Z3047 u127 127)⟩,⟨⟨Z285,Z4773,Z285,Z285⟩,⟨Z1154,Z5357,Z1154,Z1154⟩,⟨Z2177,Z7044,Z2177,Z2177⟩,Z3460⟩,⟨⟨Z460,Z4934,Z460,Z460⟩,⟨Z1325,Z5529,Z1325,Z1325⟩,⟨(R u45 Z2333 45),(R Z7304 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3719⟩,⟨⟨Z752,(R Z5070 u78 78),Z752,Z752⟩,⟨(R u96 Z1599 96),Z5804,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u120 Z2659 120),Z7503,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4512 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1044,Z5232,Z1044,Z1044⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),Z6853,(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z334,Z4807,Z334,Z334⟩,⟨Z1185,Z5420,Z1185,Z1185⟩,⟨(R u43 Z2225 43),Z7138,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3506⟩,⟨⟨Z512,Z4960,Z512,Z512⟩,⟨(R u92 Z1389 92),(R Z5591 u90 90),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2505 49),(R Z7334 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3799⟩,⟨⟨(R u96 Z822 96),(R Z5095 u78 78),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z6172 u16 16),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u113 Z2725 113),(R Z7574 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4672 u127 127),Z178,Z178⟩,⟨Z1101,Z5265,Z1101,Z1101⟩,⟨Z2046,(R Z6920 u16 16),Z2046,Z2046⟩,Z3323⟩,⟨⟨Z359,Z4843,Z359,Z359⟩,⟨(R Z1224 u56 56),Z5448,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2248 43),Z7193,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3578⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4986 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1490,(R Z5635 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2526 49),(R Z7368 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3861⟩,⟨⟨Z921,(R (R Z5121 u78 78) u90 90),Z921,Z921⟩,⟨(R u102 Z1770 102),Z6458,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2819 120),Z7654,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4296,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),(R Z5129 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,Z6501,Z1781,Z1781⟩,⟨(R u120 Z2885 120),Z7660,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z184,Z4700,Z184,Z184⟩,⟨Z1106,(R Z5302 u127 127),Z1106,Z1106⟩,⟨Z2056,(R (R Z6928 u16 16) u118 118),Z2056,Z2056⟩,Z3337⟩,⟨⟨(R Z375 u16 16),Z4856,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 Z1231 120),Z5458,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z2269 107),Z7229,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3595⟩,⟨⟨(R u92 Z605 92),Z4997,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1507,(R Z5644 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2532 49),(R Z7374 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5177 u78 78) u127 127),Z989,Z989⟩,⟨Z1847,(R Z6764 u16 16),Z1847,Z1847⟩,⟨(R u126 Z2978 126),(R Z7791 u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4755 u78 78) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5331,Z1133,Z1133⟩,⟨Z2093,Z6980,Z2093,Z2093⟩,Z3432⟩,⟨⟨Z400,(R Z4914 u78 78),Z400,Z400⟩,⟨(R Z1301 u90 90),(R Z5507 u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2310 45),Z7290,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3680⟩,⟨⟨(R Z692 u16 16),(R Z5050 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,(R Z5706 u127 127),Z1585,Z1585⟩,⟨(R u113 Z2604 113),Z7454,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4457 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5210,Z1025,Z1025⟩,⟨Z1888,Z6820,Z1888,Z1888⟩,(R u92 Z3082 92)⟩,⟨⟨Z300,Z4788,Z300,Z300⟩,⟨Z1161,Z5368,Z1161,Z1161⟩,⟨(R Z2203 u110 110),(R Z7059 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3467⟩,⟨⟨Z475,Z4940,Z475,Z475⟩,⟨(R Z1330 u28 28),Z5537,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7312 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3735⟩,⟨⟨Z767,(R Z5076 u78 78),Z767,Z767⟩,⟨(R u96 Z1606 96),(R Z5856 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u120 Z2666 120),Z7514,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4104⟩⟩,⟨⟨⟨Z152,Z4534,Z152,Z152⟩,⟨Z1089,(R Z5242 u90 90),Z1089,Z1089⟩,⟨Z2000,(R Z6870 u118 118),Z2000,Z2000⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨Z344,Z4820,Z344,Z344⟩,⟨Z1190,Z5428,Z1190,Z1190⟩,⟨(R u107 Z2230 107),Z7149,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3546⟩,⟨⟨(R u107 Z545 107),Z4967,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z5599 u90 90),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u113 Z2511 113),(R (R Z7339 u16 16) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5102 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6248 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2759 u38 38) u62 62),Z7600,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R (R Z5137 u78 78) u127 127),Z954,Z954⟩,⟨(R u107 Z1815 107),(R Z6587 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R Z7683 u118 118),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨Z189,Z4734,Z189,Z189⟩,⟨Z1110,Z5313,Z1110,Z1110⟩,⟨(R u102 Z2077 102),(R Z6942 u118 118),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3357⟩,⟨⟨Z382,Z4889,Z382,Z382⟩,⟨(R u96 Z1238 96),Z5475,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u107 Z2273 107),(R Z7234 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3613⟩,⟨⟨Z613,Z5006,Z613,Z613⟩,⟨Z1516,Z5657,Z1516,Z1516⟩,⟨(R u113 Z2556 113),Z7406,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4410,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R Z5184 u78 78),Z995,Z995⟩,⟨Z1853,(R Z6771 u16 16),Z1853,Z1853⟩,(R Z2996 u90 90)⟩,⟨⟨Z249,(R Z4762 u78 78),Z249,Z249⟩,⟨(R Z1146 u118 118),(R Z5340 u90 90),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7003,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3437⟩,⟨⟨Z405,(R (R Z4920 u78 78) u127 127),Z405,Z405⟩,⟨Z1312,(R Z5515 u90 90),Z1312,Z1312⟩,⟨(R u109 Z2323 109),(R Z7296 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3688⟩,⟨⟨(R Z697 u16 16),(R (R Z5060 u78 78) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1589,Z5738,Z1589,Z1589⟩,⟨(R u113 Z2614 113),Z7458,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4466 u90 90) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1030 92),Z5217,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6830,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u92 Z3098 92)⟩,⟨⟨Z309,Z4796,Z309,Z309⟩,⟨Z1169,Z5384,Z1169,Z1169⟩,⟨(R u43 Z2212 43),Z7086,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3495⟩,⟨⟨Z500,(R Z4951 u127 127),Z500,Z500⟩,⟨Z1378,Z5572,Z1378,Z1378⟩,⟨Z2435,(R Z7323 u16 16),Z2435,Z2435⟩,Z3759⟩,⟨⟨Z775,(R Z5085 u78 78),Z775,Z775⟩,⟨(R Z1624 u127 127),Z5997,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u120 Z2673 120),Z7533,(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4552 u127 127),Z161,Z161⟩,⟨Z1094,Z5249,Z1094,Z1094⟩,⟨Z2018,Z6893,Z2018,Z2018⟩,(R u64 Z3213 64)⟩,⟨⟨Z350,(R Z4826 u90 90),Z350,Z350⟩,⟨Z1198,(R Z5434 u90 90),Z1198,Z1198⟩,⟨(R u107 Z2241 107),(R Z7177 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3560⟩,⟨⟨Z559,Z4976,Z559,Z559⟩,⟨(R u96 (R u92 Z1457 92) 96),(R Z5605 u90 90),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨(R u113 Z2516 113),(R (R Z7349 u16 16) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5110 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z6304,Z1731,Z1731⟩,⟨Z2807,(R Z7628 u118 118),Z2807,Z2807⟩,(R (R Z4188 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4358,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5143 u78 78),Z969,Z969⟩,⟨(R u107 Z1828 107),(R Z6715 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2902 49),(R Z7772 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z193,Z4740,Z193,Z193⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z2082,Z6963,Z2082,Z2082⟩,Z3373⟩,⟨⟨Z388,(R Z4904 u78 78),Z388,Z388⟩,⟨(R u120 (R u96 Z1245 96) 120),Z5488,(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨(R u107 Z2277 107),Z7246,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3635⟩,⟨⟨(R u45 Z631 45),Z5023,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1527,Z5677,Z1527,Z1527⟩,⟨(R u49 Z2576 49),(R Z7419 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4426 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,Z5194,Z1002,Z1002⟩,⟨Z1879,Z6784,Z1879,Z1879⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z272 u38 38),Z4769,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1151,(R Z5349 u90 90),Z1151,Z1151⟩,⟨Z2155,Z7010,Z2155,Z2155⟩,Z3454⟩,⟨⟨(R u65 Z446 65),Z4926,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨(R u109 Z2327 109),(R Z7301 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3713⟩,⟨⟨(R Z748 u16 16),(R Z5066 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1594 u32 32),(R Z5746 u127 127),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨Z2628,Z7489,Z2628,Z2628⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1035 92),Z5223,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1982 102),Z6850,(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u45 Z3121 45)⟩,⟨⟨Z320,Z4801,Z320,Z320⟩,⟨Z1178,Z5403,Z1178,Z1178⟩,⟨(R u43 Z2218 43),Z7110,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3501⟩,⟨⟨(R Z509 u90 90),Z4955,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1384 u28 28),(R Z5580 u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7328 u16 16) u118 118),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3763⟩,⟨⟨Z812,(R Z5090 u78 78),Z812,Z812⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z6088 u118 118),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u49 Z2688 49),Z7569,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4140 u78 78) u90 90)⟩⟩,⟨⟨⟨Z172,Z4652,Z172,Z172⟩,⟨Z1098,(R Z5257 u127 127),Z1098,Z1098⟩,⟨Z2038,(R Z6913 u118 118),Z2038,Z2038⟩,Z3317⟩,⟨⟨Z354,(R Z4835 u90 90),Z354,Z354⟩,⟨Z1207,(R (R Z5442 u90 90) u127 127),Z1207,Z1207⟩,⟨(R u43 Z2245 43),(R (R Z7184 u16 16) u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3572⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4982 u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1471,(R Z5622 u90 90),Z1471,Z1471⟩,⟨Z2522,(R Z7364 u16 16),Z2522,Z2522⟩,Z3858⟩,⟨⟨Z904,(R (R Z5116 u78 78) u90 90),Z904,Z904⟩,⟨(R Z1756 u38 38),Z6354,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2812 u56 56),Z7641,(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4370 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5162 u78 78),Z984,Z984⟩,⟨Z1840,Z6742,Z1840,Z1840⟩,⟨Z2942,Z7779,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z221 65),(R Z4751 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,(R Z5326 u127 127),Z1126,Z1126⟩,⟨(R u102 Z2088 102),Z6973,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3395⟩,⟨⟨Z393,(R (R Z4908 u78 78) u90 90),Z393,Z393⟩,⟨Z1255,Z5496,Z1255,Z1255⟩,⟨(R u45 Z2301 45),Z7263,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3651⟩,⟨⟨(R u109 Z659 109),Z5042,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u126 (R u96 Z1560 96) 126),Z5695,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u49 Z2587 49),(R Z7430 u118 118),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4449 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1017 92),Z5205,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1884,Z6800,Z1884,Z1884⟩,Z3052⟩,⟨⟨(R u102 Z286 102),Z4778,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1155,Z5360,Z1155,Z1155⟩,⟨Z2178,Z7045,Z2178,Z2178⟩,Z3462⟩,⟨⟨Z465,(R Z4936 u127 127),Z465,Z465⟩,⟨Z1326,(R Z5531 u127 127),Z1326,Z1326⟩,⟨(R u45 Z2336 45),(R Z7305 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3721⟩,⟨⟨Z755,(R (R Z5072 u78 78) u127 127),Z755,Z755⟩,⟨(R u96 Z1600 96),(R Z5806 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u120 Z2660 120),Z7504,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4518,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5234 u127 127),Z1065,Z1065⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),Z6857,(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,(R u109 Z3150 109)⟩,⟨⟨Z335,Z4808,Z335,Z335⟩,⟨Z1186,Z5422,Z1186,Z1186⟩,⟨(R u107 Z2226 107),Z7140,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3517⟩,⟨⟨(R u43 Z519 43),Z4961,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1391 92),(R Z5592 u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2506 113),(R Z7335 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3800⟩,⟨⟨(R u96 Z823 96),(R Z5096 u78 78),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z6234 u16 16),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2726 113),Z7576,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z179,Z4674,Z179,Z179⟩,⟨Z1102,(R Z5267 u127 127),Z1102,Z1102⟩,⟨Z2047,(R Z6923 u16 16),Z2047,Z2047⟩,Z3325⟩,⟨⟨Z363,Z4846,Z363,Z363⟩,⟨(R (R Z1225 u32 32) u56 56),Z5449,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u43 Z2249 43),Z7200,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3579⟩,⟨⟨(R u92 Z594 92),(R Z4988 u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1492,(R (R Z5637 u90 90) u127 127),Z1492,Z1492⟩,⟨(R u49 Z2527 49),(R Z7370 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3862⟩,⟨⟨(R Z930 u90 90),(R (R Z5122 u78 78) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1772,Z6460,Z1772,Z1772⟩,⟨(R u120 Z2820 120),Z7655,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24551 ok24551)
