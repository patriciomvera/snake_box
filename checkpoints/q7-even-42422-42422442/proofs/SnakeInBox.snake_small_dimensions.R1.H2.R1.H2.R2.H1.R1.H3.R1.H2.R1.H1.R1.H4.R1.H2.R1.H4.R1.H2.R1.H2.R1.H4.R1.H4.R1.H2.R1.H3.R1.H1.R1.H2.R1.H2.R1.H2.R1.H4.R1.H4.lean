import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s23765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163272884254) (lf 57349) (lf 57349)) (node (lf 4094009381) (lf 8855392018564662329398) (lf 4094009381) (lf 4094009381)) (node (lf 59928820162573) (lf 6272532573176966791180) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873069)) (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 1144046255204073536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131955422773452) (lf 1153049057351761932) (lf 131955422773452) (lf 131955422773452)) (lf 991347)) (node (node (lf 1499287) (lf 139646433230878) (lf 1499287) (lf 1499287)) (node (lf 103916399648923) (lf 140752454778892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 6567806592340562624548) (lf 1728715) (lf 1728715)) (lf 9445881518900173848766)) (node (node (lf 88859811120685952419553314) (lf 1144014369366392878) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 6272523563778688778248) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 8707908131370195288106) (lf 6912794663) (lf 6912794663)) (lf 3375433))) (node (node (node (lf 1597579) (lf 13086752814) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 7822320309438543102010) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 6567779557548658819084) (lf 130306960629901) (lf 130306960629901)) (lf 69826438094895)) (node (node (lf 5167489035) (lf 92367298560030) (lf 5167489035) (lf 5167489035)) (node (lf 303125) (lf 1117002667073142856) (lf 303125) (lf 303125)) (node (lf 729159) (lf 1153024868229808142) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 14564139145) (lf 9371765736944066543656) (lf 14564139145) (lf 14564139145)) (node (lf 1548349) (lf 950362886474530852) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7010609514903689986084) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 7046766631) (lf 139646432968750) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 8707529810309797806088) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 8707709980683172020280) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 107214866481210) (lf 13221568645) (lf 13221568645)) (node (lf 4228243471) (lf 1080966173472718906) (lf 4228243471) (lf 4228243471)) (node (lf 114912858267791) (lf 6789167508031340363788) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262788341966)) (node (node (lf 9597698182) (lf 100062001020958) (lf 9597698182) (lf 9597698182)) (node (lf 105015642841255) (lf 9372026969911710318676) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 7010510426915794632724) (lf 1827015) (lf 1827015)) (lf 1121531562716496056)) (node (node (lf 1810573) (lf 9150503887250951602216) (lf 1810573) (lf 1810573)) (node (lf 35738356244511) (lf 950367284923760682) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 8707664934791293583398) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 128104447402121) (lf 1080980466318344238) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 8560054936911655288840) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063144) (lf 8781587031169715273788) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 10939760704) (lf 11208351879) (lf 11208351879)) (node (lf 532525) (lf 113256140750912) (lf 532525) (lf 532525)) (node (lf 6510223439) (lf 7674692288364302270476) (lf 6510223439) (lf 6510223439)) (lf 141303419363537)) (node (node (lf 1225023080049508360) (lf 139646432968734) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416639145) (lf 950373879711924232) (lf 12416639145) (lf 12416639145)) (node (lf 2040025) (lf 1153022669609173012) (lf 2040025) (lf 2040025)) (lf 2089087)) (node (node (lf 1368227) (lf 7527172396562072010796) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 1044951124644003900) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 8707691958588081111082) (lf 7315693605) (lf 7315693605)) (lf 3506487)) (node (node (lf 837764100167843978) (lf 9371783759039157452854) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262138234951729288) (lf 8560136001704948105224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 8781695128555888640080) (lf 16846282987) (lf 16846282987)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365933) (lf 1116992771468492854) (lf 7315365933) (lf 7315365933)) (node (lf 100344827939109294114947084) (lf 7674485122781442850828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057627309)) (node (node (lf 5033517067) (lf 136350381604984) (lf 5033517067) (lf 5033517067)) (node (lf 499763) (lf 918844281589432392) (lf 499763) (lf 499763)) (node (lf 1745107) (lf 7674584203072756809742) (lf 1745107) (lf 1745107)) (lf 1024085)) (node (node (lf 12416376981) (lf 774711497971826728) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276715) (lf 950373880114577422) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 8707628904894762926116) (lf 1663131) (lf 1663131)) (lf 17249059064)) (node (node (lf 127005875314855) (lf 1080966172666970158) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 7674476113383164837896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8560118010396182773810) (lf 15638257831) (lf 15638257831)) (lf 3359055))) (node (node (node (lf 1089541) (lf 8321876003) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 7822347331036307374138) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 7231862344203410636812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110621361578709332299202606)) (node (node (lf 13758472331) (lf 4295344158) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 8855392031758801862734) (lf 31339772698647) (lf 31339772698647)) (node (lf 778263) (lf 8707800029585975410702) (lf 778263) (lf 778263)) (lf 2039929)) (node (node (lf 1269907) (lf 927833887450071080) (lf 1269907) (lf 1269907)) (node (lf 8389107771) (lf 1044951123033391140) (lf 8389107771) (lf 8389107771)) (node (lf 2089183) (lf 8707709969688055742500) (lf 2089183) (lf 2089183)) (lf 3522833)) (node (node (lf 2751766537) (lf 109959484866606) (lf 2751766537) (lf 2751766537)) (node (lf 15503794375) (lf 7674584199774221926408) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 8707800052675719594040) (lf 136904835915945) (lf 136904835915945)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1116999922454822970) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 109957605818432) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 7674611223571009454092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946257)) (node (node (lf 13825597574) (lf 954865381221548062) (lf 13825597574) (lf 13825597574)) (node (lf 9076653869361651925142) (lf 136347764326496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 7010528441314304147476) (lf 2023575) (lf 2023575)) (lf 8523849851)) (node (node (lf 14832607381) (lf 837764092583591980) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956087) (lf 1071972721200316458) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 7674692302657953431590) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 128105521160329) (lf 131948912312366) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 7674647250169005228040) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 1153049060572987452) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162479))) (node (node (node (lf 7305658333200028598407) (lf 109962102538312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 925761) (lf 1144027563506122816) (lf 925761) (lf 925761)) (node (lf 5436448841) (lf 1153024868095590412) (lf 5436448841) (lf 5436448841)) (lf 141303419314385)) (node (node (lf 7748434236364146507923) (lf 112156629106718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 140751649439752) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007691) (lf 8781496937186935144468) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550)) (node (node (lf 88255274378863047984037892) (lf 7822347323339725979692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819316918) (lf 1071972722408276028) (lf 12819316918) (lf 12819316918)) (node (lf 15906709733) (lf 8560136020396645777450) (lf 15906709733) (lf 15906709733)) (lf 3195197)) (node (node (lf 1053944578863022218) (lf 1080963973643763766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 7231979435594699227144) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1153052360450097232) (lf 15772246187) (lf 15772246187)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 139651063988254) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 927843783054721082) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 6567707499954620760076) (lf 130305886871749) (lf 130305886871749)) (lf 8855504637150434525356)) (node (node (lf 13624254603) (lf 139648916504700) (lf 13624254603) (lf 13624254603)) (node (lf 4094107685) (lf 927851482723237960) (lf 4094107685) (lf 4094107685)) (node (lf 1744981) (lf 7674611224670521081870) (lf 1744981) (lf 1744981)) (lf 7986896951)) (node (node (lf 1220745) (lf 918826688060964904) (lf 1220745) (lf 1220745)) (node (lf 102816351084699) (lf 950352989795991572) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7010564478907416199204) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 8486322021408760414342) (lf 109955995140142) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 6936615357632695353352) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1153024870645727282) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 139651063988270) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 9371873833230728282170) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 1153011673955860492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192058063)) (node (node (lf 918828891447050372) (lf 6442827806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307581975) (lf 1117005965608026190) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038938879508502) (lf 6789140490831622602772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956299961)) (node (node (lf 1269909) (lf 92367298756648) (lf 1269909) (lf 1269909)) (node (lf 68723839311917) (lf 140751649669156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457315920) (lf 8707718976887310499876) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473695)) (node (node (lf 3825541129) (lf 112158508154926) (lf 3825541129) (lf 3825541129)) (node (lf 8486430125394151096454) (lf 6789149491433807593480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 1153025970828460092) (lf 132506789388457) (lf 132506789388457)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 112163272884288) (lf 2617319431) (lf 2617319431)) (node (lf 385069) (lf 1144024264971190336) (lf 385069) (lf 385069)) (node (lf 8781650092016033906830) (lf 6789203536828359393292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584194665)) (node (node (lf 5435940877) (lf 1144016568389681182) (lf 5435940877) (lf 5435940877)) (node (lf 1515577) (lf 1144050653250683000) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 6936777493816350752788) (lf 5973385289) (lf 5973385289)) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 94566321864748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148527) (lf 140752455090226) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 1153024869840420902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 1044936279962468488) (lf 131949717749806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 7231952413996934955016) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 7674728344649111994430) (lf 7315742763) (lf 7315742763)) (lf 3482023))) (node (node (node (lf 9740205152082650513412) (lf 954876383787122766) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7717969971) (lf 116556554731584) (lf 7717969971) (lf 7717969971)) (node (lf 6510223433) (lf 1153025967607234572) (lf 6510223433) (lf 6510223433)) (lf 1153054011731804368)) (node (node (lf 14295408787) (lf 1117005965339246622) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 1004392886252634124) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 8707718968091217477652) (lf 1827037) (lf 1827037)) (lf 141304358985919)) (node (node (lf 774711505958748292) (lf 1144008871808827436) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17047216310) (lf 140752455172156) (lf 17047216310) (lf 17047216310)) (node (lf 15906676901) (lf 8707718980185845383210) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 3020251149) (lf 7822320307239519846454) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1153052362329145452) (lf 68727060930605) (lf 68727060930605)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1144021519011135528) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1116994970222854202) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 7231790286609372577804) (lf 121510062301325) (lf 121510062301325)) (lf 1957999)) (node (node (lf 11476885643) (lf 92363272028190) (lf 11476885643) (lf 11476885643)) (node (lf 466965) (lf 954873080487510088) (lf 466965) (lf 466965)) (node (lf 8117540287063797563540) (lf 7674692289463813898254) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130791)) (node (node (lf 14564139157) (lf 92367298609192) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150620029082) (lf 950352990869733412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 7674674287159932289060) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 22542605918217) (lf 6442975278) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 6567707497755597504520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487820840) (lf 8707908135768241799218) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 954870335600754742) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 954865383906115642) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644899552838074382) (lf 8707610877302113878028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9372026984762366017742)) (node (node (lf 5301854223) (lf 139646432821278) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091751) (lf 116556554829908) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 7674584206371291693076) (lf 1777815) (lf 1777815)) (lf 136904835801273)) (node (node (lf 12684845205) (lf 900812290893873192) (lf 12684845205) (lf 12684845205)) (node (lf 12685099180) (lf 950357389318963242) (lf 12685099180) (lf 12685099180)) (node (lf 1892581) (lf 1153051257985663012) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 92919941079177) (lf 1117005965339246638) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 6789167505832317108232) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803241) (lf 8781532987974186729532) (lf 136905372803241) (lf 136905372803241)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 10939531328) (lf 9597689991) (lf 9597689991)) (node (lf 7583834159) (lf 1117004865827602496) (lf 7583834159) (lf 7583834159)) (node (lf 5436465229) (lf 7674674273965792755724) (lf 5436465229) (lf 5436465229)) (lf 141303419363565)) (node (node (lf 106505) (lf 6442975262) (lf 106505) (lf 106505)) (node (lf 66524816023607) (lf 950360685572194312) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 6936804515414115024916) (lf 16711885013) (lf 16711885013)) (lf 16846250171)) (node (node (lf 319523) (lf 9371765739143089799212) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 1004407183125233724) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 8707664936990316838954) (lf 7047258181) (lf 7047258181)) (lf 3326257)) (node (node (lf 90068884532267570048622626) (lf 837769590544482358) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906121) (lf 8781478916191355863048) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1153049060707205182) (lf 16040960235) (lf 16040960235)) (lf 3506553))) (node (node (node (lf 11342520453) (lf 1117009268907638868) (lf 11342520453) (lf 11342520453)) (node (lf 837769598262853778) (lf 8322285632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595533) (lf 8560226075896518934540) (lf 132505178595533) (lf 132505178595533)) (lf 16577880243)) (node (node (lf 1237015) (lf 1144030862041055262) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 950362884863918092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 6789149506826970382372) (lf 1810587) (lf 1810587)) (lf 140204578824383)) (node (node (lf 1026915284114751620) (lf 954863182198259758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575929) (lf 140751650029648) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 8707746001783609655338) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 59926403964965) (lf 9150512902146787754038) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1153035862943596552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110016382146554406048989228) (lf 107214597963806))))) (node (node (node (node (node (lf 90117) (lf 116559171977246) (lf 90117) (lf 90117)) (node (lf 3020201997) (lf 954863184882860086) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 6789041407241773760524) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029)) (node (node (lf 2885787659) (lf 136352529055840) (lf 2885787659) (lf 2885787659)) (node (lf 4094107699) (lf 136347764326464) (lf 4094107699) (lf 4094107699)) (node (lf 131955422773448) (lf 1153051256375050252) (lf 131955422773448) (lf 131955422773448)) (lf 8389599317)) (node (node (lf 12282159251) (lf 131949717749790) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 950352989393338382) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 6789167521225479897124) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054)) (node (node (lf 88859811084653856798556166) (lf 102258876825646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1153051258388316202) (lf 16040927463) (lf 16040927463)) (lf 3424585))) (node (node (node (lf 1335443) (lf 10939531310) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 9150485882748046737466) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 6789140486433576091660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110621361578709332567834670)) (node (node (lf 5167751181) (lf 1144006672784883742) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 1144024264971616328) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 7674701296663068655630) (lf 974937) (lf 974937)) (lf 17114783927)) (node (node (lf 972878684649324680) (lf 837761893963087912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362575931) (lf 1004406082002976804) (lf 4362575931) (lf 4362575931)) (node (lf 1040479) (lf 7231970443788607258660) (lf 1040479) (lf 1040479)) (lf 3293453)) (node (node (lf 57728185999399) (lf 109957605818414) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 6125057697579801018376) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803303) (lf 1153024871048380472) (lf 136905372803303) (lf 136905372803303)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 918841538850160698) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1116994970491748410) (lf 7449600047) (lf 7449600047)) (node (lf 131405666967695) (lf 6936741460621285212172) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758)) (node (node (lf 113259295359110) (lf 100063880069150) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322675) (lf 1117009264142909524) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023647) (lf 6567806583544469602324) (lf 2023647) (lf 2023647)) (lf 9445854497302006923448)) (node (node (lf 1810621) (lf 8855392010868080934952) (lf 1810621) (lf 1810621)) (node (lf 69823350956091) (lf 950373881993625642) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 8560118003799113007142) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 101716168319113) (lf 1117009263874179118) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 8707628889501600137224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 1153035866433257532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244397))) (node (node (node (lf 13355835527) (lf 13087244352) (lf 13355835527) (lf 13355835527)) (node (lf 925741) (lf 1080977167783411776) (lf 925741) (lf 925741)) (node (lf 7583965263) (lf 8560136003903971360780) (lf 7583965263) (lf 7583965263)) (lf 141303419347177)) (node (node (lf 1543675923) (lf 954873077803057182) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297257) (lf 1004417075240370184) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 7231970434992514236436) (lf 761931) (lf 761931)) (lf 14093884496544902529118)) (node (node (lf 1400995) (lf 7822320301741961707564) (lf 1400995) (lf 1400995)) (node (lf 69823216607263) (lf 1044957721713770556) (lf 69823216607263) (lf 69823216607263)) (node (lf 827461) (lf 7010609518202224869418) (lf 827461) (lf 827461)) (lf 3359035)) (node (node (lf 1053944578930204834) (lf 918834384642506806) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769480) (lf 8707709954294892953608) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 1153049061915164752) (lf 16040943819) (lf 16040943819)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 136352529055774) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 9372062982216054931510) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1152999579327774732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307497500845)) (node (node (lf 9597722763) (lf 136352529088632) (lf 9597722763) (lf 9597722763)) (node (lf 3422855189) (lf 8855355999663247949896) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 6936723447322287325198) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 1237129) (lf 774711499179786280) (lf 1237129) (lf 1237129)) (node (lf 138001528610995) (lf 1004417075643023374) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 1153014974101405732) (lf 2056347) (lf 2056347)) (lf 17249059056)) (node (node (lf 819747502366670982) (lf 1116994970222805038) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 8707493781512778776584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 8707691962986127622194) (lf 16577847527) (lf 16577847527)) (lf 3408207))) (node (node (node (lf 1409359877) (lf 10939760686) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 8855364999165921312826) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 7674584201973245181964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735787)) (node (node (lf 11610988677) (lf 109955994992670) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 9150539936938691559502) (lf 65424767508519) (lf 65424767508519)) (node (lf 974919) (lf 1153035863346249742) (lf 974919) (lf 974919)) (lf 8121032761)) (node (node (lf 1269899) (lf 954855485616947240) (lf 1269899) (lf 1269899)) (node (lf 68723570860077) (lf 1044957720103157796) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517712) (lf 8781496945983028166692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178773)) (node (node (lf 7046766629) (lf 1144024264971190318) (lf 7046766629) (lf 7046766629)) (node (lf 13490512007) (lf 8560027915313891016712) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 1153051259327840312) (lf 128108608430249) (lf 128108608430249)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 102265521143866) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1080973869248479296) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 8560054939110678544396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584211053)) (node (node (lf 113259295359110) (lf 102261024309278) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 139646433460320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 8707628896098669903892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389615675)) (node (node (lf 990895282450497676) (lf 900814488306303020) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738356146207) (lf 140751649718314) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 8560136018197622521894) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 828755251310133384) (lf 136347495694382) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 8707664918298619166728) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8781713131959281877052) (lf 1925227) (lf 1925227)) (lf 3211631))) (node (node (node (lf 1122313) (lf 109964250021960) (lf 1122313) (lf 1122313)) (node (lf 11216124835161132335144) (lf 116554675683392) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62128917192781) (lf 7674701295563557027852) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011731837160)) (node (node (lf 1220629) (lf 1080976068271767582) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 140752454746120) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 1153024868632461332) (lf 614427) (lf 614427)) (lf 115457101795695841518534718)) (node (node (lf 95119098552453) (lf 927836089560449068) (lf 95119098552453) (lf 95119098552453)) (node (lf 139650796044470) (lf 140750105501756) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638241477) (lf 8707709972986590625834) (lf 15638241477) (lf 15638241477)) (lf 3162431)) (node (node (lf 1417261) (lf 1116992771199598646) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 7674701293364533772296) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 8781713156148537688168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 107213658521640) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 954865381221597242) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 6789068428839538032652) (lf 130306155323589) (lf 130306155323589)) (lf 1080994218401956012)) (node (node (lf 10403045515) (lf 139651063988348) (lf 10403045515) (lf 10403045515)) (node (lf 499769) (lf 9371873840927309676616) (lf 499769) (lf 499769)) (node (lf 5704818709) (lf 7674674275065304383502) (lf 5704818709) (lf 5704818709)) (lf 8523800631)) (node (node (lf 1515669) (lf 927833887449923624) (lf 1515669) (lf 1515669)) (node (lf 138001260109995) (lf 950362885400789012) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 8707664933691781955620) (lf 8389402717) (lf 8389402717)) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 112155286831150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 7010402333927667777544) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 8707718984583891894322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 100066497396790) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 954865382027067450) (lf 3154468903) (lf 3154468903)) (node (lf 100948774286038799349235726) (lf 6272640659568023879692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735759)) (node (node (lf 1171471) (lf 131948911902750) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9372062995410194464846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 6936714443421567451156) (lf 1777875) (lf 1777875)) (lf 136905775456441)) (node (node (lf 1269901) (lf 1144006672785080360) (lf 1269901) (lf 1269901)) (node (lf 8389107757) (lf 140752454975524) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1153025969217847332) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 7046897705) (lf 954876376337989678) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 6936723444023752441864) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 7674728343549600366652) (lf 136904835899593) (lf 136904835899593)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 113260637044800) (lf 2617368583) (lf 2617368583)) (node (lf 7583686701) (lf 954875276826345536) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8707664920497642422284) (lf 1712209) (lf 1712209)) (lf 7584194641)) (node (node (lf 122889) (lf 109955995140126) (lf 122889) (lf 122889)) (node (lf 4362543159) (lf 950349690455752712) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 7010564470111323176980) (lf 6510288969) (lf 6510288969)) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 1144008871808188460) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 1004407182856798264) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1153025969352065062) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 1044936279962452104) (lf 136347764326446) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 7674674271766769500168) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255299691) (lf 8560172060188781084734) (lf 8255299691) (lf 8255299691)) (lf 3252619))) (node (node (node (lf 11342520455) (lf 113262784905294) (lf 11342520455) (lf 11342520455)) (node (lf 7718002739) (lf 1144030862041055296) (lf 7718002739) (lf 7718002739)) (node (lf 7583965257) (lf 7674728317161321299980) (lf 7583965257) (lf 7583965257)) (lf 1153054011597586640)) (node (node (lf 1220741) (lf 116554675683358) (lf 1220741) (lf 1220741)) (node (lf 34638576115755) (lf 950352989259120652) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 8781505944386189901844) (lf 1810643) (lf 1810643)) (lf 141304358953151)) (node (node (lf 1026915284316102818) (lf 837769590141796398) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 139650796044470) (lf 1062965523690389572) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369543845) (lf 1153025969620500522) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 7315234859) (lf 900819989354315830) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 8560226073697495678984) (lf 13758980235) (lf 13758980235)) (lf 62129722466349) (lf 107213658325022)))) (node (node (node (node (lf 1597575) (lf 918828892922937388) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 102262903406650) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323533) (lf 8707529812508821061644) (lf 130306155323533) (lf 130306155323533)) (lf 69826572574799)) (node (node (lf 13624500363) (lf 927833887449874462) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 9371900862525073948744) (lf 4093943829) (lf 4093943829)) (node (lf 990910679573217428) (lf 8560136005003482988558) (lf 990910679573217428) (lf 990910679573217428)) (lf 16712130743)) (node (node (lf 1515657) (lf 1144006672784932904) (lf 1515657) (lf 1515657)) (node (lf 9224227824150619963546) (lf 1004396186398179364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 8560118002699601379364) (lf 1810645) (lf 1810645)) (lf 3178761)) (node (node (lf 57727112241189) (lf 131948912050222) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 6789068426640514777096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 1153051258925187122) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 1116999922186387510) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 9371900854828492554298) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967755) (lf 8781397853597086302220) (lf 131405666967755) (lf 131405666967755)) (lf 1144046262788374758)) (node (node (lf 5301985295) (lf 837769590141796382) (lf 5301985295) (lf 5301985295)) (node (lf 105015777091735) (lf 1144030862041153620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 8707601874500905631764) (lf 1728711) (lf 1728711)) (lf 1153058410315186392)) (node (node (lf 1220749) (lf 7822338313941447966760) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 950360687853895722) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 6936741474914936373286) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 128104447402149) (lf 113258019799086) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 6936741458422261956616) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789159081) (lf 1153029269363392572) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 11208302727) (lf 13087014976) (lf 11208302727) (lf 11208302727)) (node (lf 925743) (lf 112158508154944) (lf 925743) (lf 925743)) (node (lf 53331750412361) (lf 8707691942095406694412) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107217)) (node (node (lf 5435924489) (lf 131948912050206) (lf 5435924489) (lf 5435924489)) (node (lf 4362543145) (lf 1004403881100640264) (lf 4362543145) (lf 4362543145)) (node (lf 1777877) (lf 7010591491709087449108) (lf 1777877) (lf 1777877)) (lf 1144052310303654074)) (node (node (lf 352291) (lf 837764097012875308) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 950367286131720252) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258149) (lf 1153019372550635562) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 90068884478223274941366282) (lf 7527109351664846848054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 1153022668803866632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1153035866970128452) (lf 16846266603) (lf 16846266603)) (lf 3187075))) (node (node (node (lf 13490004101) (lf 116559172304980) (lf 13490004101) (lf 13490004101)) (node (lf 1089973376620322978) (lf 139646433230912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 8707800028486463782924) (lf 132505178595529) (lf 132505178595529)) (lf 16846315699)) (node (node (lf 3691241495) (lf 131948912312350) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 1004406080392364044) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 6936723459416915230756) (lf 1827019) (lf 1827019)) (lf 9445881521099734106334)) (node (node (lf 1368103) (lf 100062001020974) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 140753327775852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 1153029268155433002) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 33538124898317) (lf 927841587118587958) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 1153049057083326472) (lf 1679437) (lf 1679437)) (lf 110016824868412175078228012) (lf 107214866432030))))) (node (node (node (node (node (lf 90119) (lf 116561319460894) (lf 90119) (lf 90119)) (node (lf 7315234853) (lf 9371900852629469298742) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 6936615359831718608908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823949)) (node (node (lf 2885804043) (lf 13087244384) (lf 2885804043) (lf 2885804043)) (node (lf 466995) (lf 1144050653250650176) (lf 466995) (lf 466995)) (node (lf 131955422757064) (lf 1153052355886694412) (lf 131955422757064) (lf 131955422757064)) (lf 1024121)) (node (node (lf 12282159239) (lf 136347764326430) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 950362884998135822) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 6936741473815424745508) (lf 1728667) (lf 1728667)) (lf 141304358969585)) (node (node (lf 88859811120682653817520134) (lf 954865381221548078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 6936606350433440595976) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 6936804531906789441586) (lf 16577798375) (lf 16577798375)) (lf 3342667))) (node (node (node (lf 1597587) (lf 131954482479150) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 900822188377571386) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 6936714439023520940044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 110620845065368920025317422)) (node (node (lf 9887797121270128132100) (lf 100059182383134) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 954875279510765644) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 7674728318260832927758) (lf 729111) (lf 729111)) (lf 16577781943)) (node (node (lf 1269787) (lf 7600896320263237877800) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 1004407181514620964) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 7674692301558441803812) (lf 778271) (lf 778271)) (lf 3326221)) (node (node (lf 57727112241161) (lf 1080973869248479278) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912811079) (lf 6789140484234552836104) (lf 6912811079) (lf 6912811079)) (node (lf 132506789404841) (lf 7231979461982978293816) (lf 132506789404841) (lf 132506789404841)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 954865386523361338) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 927851479636181056) (lf 7449468943) (lf 7449468943)) (node (lf 113813078204559) (lf 7010528436916257636364) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 113259295359110) (lf 1144014369366392862) (lf 113259295359110) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 9372062998708729348180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 6789167512429386874900) (lf 2023623) (lf 2023623)) (lf 1153058409375531192)) (node (node (lf 12684796045) (lf 1116985074618466344) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211759) (lf 1044951123436044330) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 7010609516003201613862) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 128105521160357) (lf 116556554731566) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 1153014972222357512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 8707908141265799938108) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309933))) (node (node (node (lf 11208417415) (lf 139648916504640) (lf 11208417415) (lf 11208417415)) (node (lf 532521) (lf 1117005965339246656) (lf 532521) (lf 532521)) (node (lf 53331750395977) (lf 8707709956493916209164) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 109959484866590) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1044951121154342920) (lf 16711622839) (lf 16711622839)) (node (lf 1007709) (lf 8560136008302017871892) (lf 1007709) (lf 1007709)) (lf 14093884496544902398014)) (node (node (lf 1466531) (lf 900814491796176940) (lf 1466531) (lf 1466531)) (node (lf 96114251527134608856891438) (lf 1062965523153518652) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 827429) (lf 7231970447087142141994) (lf 827429) (lf 827429)) (lf 3391803)) (node (node (lf 1053936882281627786) (lf 927841584031465526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 8781496930589865377800) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8781713142954398154832) (lf 16040943787) (lf 16040943787)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 10939760670) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1144014369366966326) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 6051198665889813790732) (lf 130306155323595) (lf 130306155323595)) (lf 1080994218402152652)) (node (node (lf 10403029131) (lf 1144050655733727352) (lf 10403029131) (lf 10403029131)) (node (lf 417829) (lf 918844283468480584) (lf 417829) (lf 417829)) (node (lf 1990867) (lf 1153012773601722382) (lf 1990867) (lf 1990867)) (lf 8523817079)) (node (node (lf 1515671) (lf 819747494782418984) (lf 1515671) (lf 1515671)) (node (lf 105015911211163) (lf 140751649488910) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 6789203550022498926628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304291852528)) (node (node (lf 1035927981128999074) (lf 102262903357486) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 1152998479547695112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 8560136024794692288562) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 8322048046) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 9150512904345811009594) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 8560027917512914272268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192090831)) (node (node (lf 13758472325) (lf 112155286683678) (lf 13758472325) (lf 13758472325)) (node (lf 34638307680295) (lf 954876379022393422) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 6272631656766815633428) (lf 581655) (lf 581655)) (lf 13872496543862660726840)) (node (node (lf 1532059) (lf 92365419708456) (lf 1532059) (lf 1532059)) (node (lf 4362575917) (lf 1062965521542905892) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1153024869706203172) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 31338833158153) (lf 954875276826345518) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 8707601867903835865096) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 8707718990081450033212) (lf 136905372803301) (lf 136905372803301)) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 107214866972730) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 1117002666804314176) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 8707628891700623392780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584211049)) (node (node (lf 1006739465) (lf 1116994970222805022) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651826838) (lf 1117024657305698416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1153014973027663892) (lf 1777753) (lf 1777753)) (lf 8523833459)) (node (node (lf 10551960965571011592206) (lf 918828887084220460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956079) (lf 140752455024682) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925283) (lf 8707709970787567370278) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 1044936279962468516) (lf 8322285614) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013061) (lf 6936804508817045258248) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 1153051259596275772) (lf 7449976939) (lf 7449976939)) (lf 3244399))) (node (node (node (lf 4899020807) (lf 1080976073842098252) (lf 4899020807) (lf 4899020807)) (node (lf 1466419) (lf 1080980466318344256) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 8560145011103226118156) (lf 6510223437) (lf 6510223437)) (lf 1085498367919587536)) (node (node (lf 1243039678052057092) (lf 112158508154910) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399027) (lf 950340894631034892) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007643) (lf 7231979442191768993812) (lf 1007643) (lf 1007643)) (lf 141304358985975)) (node (node (lf 125905692598437) (lf 9150539918246993887276) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044470) (lf 140751649865788) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638241445) (lf 8781496949281563050026) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 3020251173) (lf 100063880151094) (lf 3020251173) (lf 3020251173)) (node (lf 99740291179273090748661770) (lf 8560145008904202862600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1153051262549065832) (lf 1941613) (lf 1941613)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 900827139132686376) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 102261024358458) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 6936642381429482881036) (lf 114912724033677) (lf 114912724033677)) (lf 1067481769849749676)) (node (node (lf 11476787339) (lf 92362064068638) (lf 11476787339) (lf 11476787339)) (node (lf 3825508373) (lf 8855392028460266979400) (lf 3825508373) (lf 3825508373)) (node (lf 102762089264516544363790356) (lf 8707691943194918322190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130803)) (node (node (lf 1777813) (lf 92365419561000) (lf 1777813) (lf 1777813)) (node (lf 7010609527555859234970) (lf 1062965520469164052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 1153019372147982372) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 1384489) (lf 113254932676654) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7674485120582419595272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1153025970157371442) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 107214598045750) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 8855392020763685584954) (lf 4228243499) (lf 4228243499)) (node (lf 100949364644900102929465358) (lf 6936723446222775697420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485263)) (node (node (lf 2080497675) (lf 136347495284766) (lf 2080497675) (lf 2080497675)) (node (lf 105015777091763) (lf 1144027563506499662) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 7010501419716539875348) (lf 1777863) (lf 1777863)) (lf 141303956185305)) (node (node (lf 1548443) (lf 7527172394363048755240) (lf 1548443) (lf 1548443)) (node (lf 11658900736126696767532) (lf 950352991003951142) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876647) (lf 8707800041680603316260) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 7046766601) (lf 113256140750894) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 8560172059089269456956) (lf 136904835899561) (lf 136904835899561)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 116559171977280) (lf 2617434119) (lf 2617434119)) (node (lf 385065) (lf 112156629106752) (lf 385065) (lf 385065)) (node (lf 44535523156041) (lf 1153019370537369612) (lf 44535523156041) (lf 44535523156041)) (lf 7584161873)) (node (node (lf 5435940873) (lf 112155286831134) (lf 5435940873) (lf 5435940873)) (node (lf 3825655849) (lf 1004392885984198664) (lf 3825655849) (lf 3825655849)) (node (lf 8120967257) (lf 8707664924895688933396) (lf 8120967257) (lf 8120967257)) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 7600878308063751618604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 140751649833016) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 8781587019075087368230) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 1400875) (lf 1144050653250650158) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 8560117987306438590472) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 8560226103384309628990) (lf 7449960491) (lf 7449960491)) (lf 3375481))) (node (node (node (lf 13490004103) (lf 116561319559252) (lf 13490004103) (lf 13490004103)) (node (lf 102816619585683) (lf 131948912312384) (lf 102816619585683) (lf 102816619585683)) (node (lf 7584096337) (lf 8707745985290935238668) (lf 7584096337) (lf 7584096337)) (lf 942131)) (node (node (lf 1745045) (lf 1117009263874179102) (lf 1745045) (lf 1745045)) (node (lf 67624193450027) (lf 1004396184787566604) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810635) (lf 1153025968144105492) (lf 1810635) (lf 1810635)) (lf 141304358887615)) (node (node (lf 8412490009117514285188) (lf 100059853537326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592317) (lf 140751649931332) (lf 4362592317) (lf 4362592317)) (node (lf 1062977070777794724) (lf 7674728333653995716650) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3547567)) (node (node (lf 33538124898341) (lf 918834387863830582) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 8707800026287440527368) (lf 15772278987) (lf 15772278987)) (lf 68726792233005) (lf 13086605342)))) (node (node (node (node (lf 1204363) (lf 102265520603182) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1144016568389730362) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1153002877862707212) (lf 130306960629957) (lf 130306960629957)) (lf 69826572574767)) (node (node (lf 7453250302387237781643) (lf 954855485616750622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499749) (lf 1080973869248675912) (lf 499749) (lf 499749)) (node (lf 990909030104334484) (lf 8707709957593427836942) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114783987)) (node (node (lf 1777801) (lf 819747495453573160) (lf 1777801) (lf 1777801)) (node (lf 9224218816401005428890) (lf 950357388916310052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810637) (lf 8707691955289546227748) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 3825541159) (lf 136347495432238) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 6936642379230459625480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 7674692312553558081592) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 100066497888310) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 102262903668794) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 1153012773467504652) (lf 114912858300559) (lf 114912858300559)) (lf 1080995317913796814)) (node (node (lf 43433863667727) (lf 100059853537310) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 9150666041026793046100) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 1153011674492731412) (lf 2023635) (lf 2023635)) (lf 1153058410315186360)) (node (node (lf 1548437) (lf 918826689403387944) (lf 1548437) (lf 1548437)) (node (lf 35738356244535) (lf 950362886877184042) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 8707628905994274553894) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 101716168335497) (lf 1144027563506122798) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 7231889363602151653384) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 8560226102284798001212) (lf 136904835670185) (lf 136904835670185)) (lf 3342697))) (node (node (node (lf 13355786375) (lf 131954482479168) (lf 13355786375) (lf 13355786375)) (node (lf 4362444841) (lf 1144026463994478656) (lf 4362444841) (lf 4362444841)) (node (lf 5436465225) (lf 1153022669072302092) (lf 5436465225) (lf 5436465225)) (lf 141303419363561)) (node (node (lf 663565) (lf 136347495432222) (lf 663565) (lf 663565)) (node (lf 8120705081) (lf 950362884595482632) (lf 8120705081) (lf 8120705081)) (node (lf 16711885001) (lf 7674674278363839266836) (lf 16711885001) (lf 16711885001)) (lf 8389500989)) (node (node (lf 417827) (lf 954857684640202796) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 950373883201585212) (lf 34638307647519) (lf 34638307647519)) (node (lf 893029) (lf 6936804527508742930474) (lf 893029) (lf 893029)) (lf 3408183)) (node (node (lf 90068884532266470469812234) (lf 7822257256844736544822) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7969930299079227113608) (lf 7231970428395444469768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1153051260133146692) (lf 15906726091) (lf 15906726091)) (lf 3219847))) (node (node (node (lf 13490266249) (lf 116561319788628) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 1117024657037197376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 1153035863212032012) (lf 132505178579145) (lf 132505178579145)) (lf 1126035163082014898)) (node (node (lf 1237139) (lf 136347495694366) (lf 1237139) (lf 1237139)) (node (lf 105016045559979) (lf 950373879980359692) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 7010510435711887654948) (lf 2056415) (lf 2056415)) (lf 9445881521099733975230)) (node (node (lf 30239724216359) (lf 1116992771199516718) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 140753327874156) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8560226092389193351210) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 59927477723179) (lf 9371873831031705026614) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388921925) (lf 1153051256106614792) (lf 44535388921925) (lf 44535388921925)) (lf 110016824881924623227781164) (lf 13086752798))))) (node (node (node (node (node (lf 548871) (lf 131954482479134) (lf 548871) (lf 548871)) (node (lf 4094009357) (lf 100063880413238) (lf 4094009357) (lf 4094009357)) (node (lf 100344827885064449117683724) (lf 7010402336126691033100) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057823917)) (node (node (lf 2885902347) (lf 131954482577520) (lf 2885902347) (lf 2885902347)) (node (lf 4094058517) (lf 139646433460288) (lf 4094058517) (lf 4094058517)) (node (lf 696403) (lf 6936714440123032567822) (lf 696403) (lf 696403)) (lf 991317)) (node (node (lf 1237141) (lf 139646433460254) (lf 1237141) (lf 1237141)) (node (lf 138001394393259) (lf 1004407180038225934) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 7674611236765148987428) (lf 2056395) (lf 2056395)) (lf 141304291852528)) (node (node (lf 100616656707719) (lf 102261024309294) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 7010393326728413020168) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 7231952437086679138354) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 136352529055790) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 918836586887086138) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 7010501415318493364236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 110621361578709332567638062)) (node (node (lf 11610988683) (lf 102258474074142) (lf 11610988683) (lf 11610988683)) (node (lf 34638441930791) (lf 1080976068271931468) (lf 34638441930791) (lf 34638441930791)) (node (lf 679959) (lf 8560226076996030562318) (lf 679959) (lf 679959)) (lf 9372063017957968363702)) (node (node (lf 3959676955) (lf 9150422822457658785832) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 950373881590972452) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 8560136017098110894116) (lf 1827023) (lf 1827023)) (lf 3293455)) (node (node (lf 3825541157) (lf 1117002666804314158) (lf 3825541157) (lf 3825541157)) (node (lf 13893181639) (lf 6936714436824497684488) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 8707718987882426777656) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 1080971125435793466) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 954873077803057216) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 7231889365801174908940) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 13825597578) (lf 102258876825630) (lf 13825597578) (lf 13825597578)) (node (lf 9076653869361651925158) (lf 1144030862041382996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 6936741465019331723284) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 14832279693) (lf 9372062974519473537064) (lf 14832279693) (lf 14832279693)) (node (lf 35738356211743) (lf 1062965521945559082) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 7231970444888118886438) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 128104447385737) (lf 1144030862041055278) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 6789203534629336137736) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579047833768) (lf 8781695117560772362300) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342701))) (node (node (node (lf 13356032135) (lf 139651063988288) (lf 13356032135) (lf 13356032135)) (node (lf 925737) (lf 113258019799104) (lf 925737) (lf 925737)) (node (lf 62127843418185) (lf 8781496932788888633356) (lf 62127843418185) (lf 62127843418185)) (lf 141303419347153)) (node (node (lf 12013723795) (lf 1144024264971190302) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 1044957718224109576) (lf 16711622825) (lf 16711622825)) (node (lf 761883) (lf 8707709960891962720276) (lf 761883) (lf 761883)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 1062972120223285308) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 7674692304856976687146) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 8633913990596238000266) (lf 954863182198341686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 1153024867827154952) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1153051260938453072) (lf 16846250155) (lf 16846250155)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 13087244318) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 900822184887844922) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (lf 1080994218402152620)) (node (node (lf 11476770955) (lf 1144050657881211000) (lf 11476770955) (lf 11476770955)) (node (lf 417813) (lf 9150512912042392404040) (lf 417813) (lf 417813)) (node (lf 1728659) (lf 6936741461720796839950) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 12416376969) (lf 92363272077352) (lf 12416376969) (lf 12416376969)) (node (lf 138001528610987) (lf 950349691261059092) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 6936777502612443775012) (lf 6510321749) (lf 6510321749)) (lf 17249009904)) (node (node (lf 1035920284480454790) (lf 1144016568389681198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 6789041405042750504968) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 8707709977384637136946) (lf 16577781927) (lf 16577781927)) (lf 3539279))) (node (node (node (lf 4630585349) (lf 13087244334) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 927843786141843514) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 8707601870102859120652) (lf 1695823) (lf 1695823)) (lf 140203907735783)) (node (node (lf 13758734477) (lf 116553870065694) (lf 13758734477) (lf 13758734477)) (node (lf 30239992635415) (lf 9371900865823608832078) (lf 30239992635415) (lf 30239992635415)) (node (lf 974871) (lf 6567779561946705330196) (lf 974871) (lf 974871)) (lf 141303956300009)) (node (node (lf 12550627467) (lf 1116985074618204200) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 1062972118612672548) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 7674701308757696561188) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408159)) (node (node (lf 57727112224777) (lf 112156629106734) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1153011673687425032) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 8781505966376422457404) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1144021520219095098) (lf 1105927) (lf 1105927)) (node (lf 4362461229) (lf 109959484866624) (lf 4362461229) (lf 4362461229)) (node (lf 8781650092566125265038) (lf 1153014972490792972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584211025)) (node (node (lf 122893) (lf 102262903357470) (lf 122893) (lf 122893)) (node (lf 9076653868811560468630) (lf 9372063014101892137072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 6789203541226405904404) (lf 6510288981) (lf 6510288981)) (lf 8523833403)) (node (node (lf 10551960982613777399830) (lf 954857684640055340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 950360688390766642) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 8781496947082539794470) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 1044928033423917192) (lf 139646433230894) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 7010591485112017682440) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 1153052359107919932) (lf 7315742795) (lf 7315742795)) (lf 3342703))) (node (node (node (lf 4899282953) (lf 1144026468625399884) (lf 4899282953) (lf 4899282953)) (node (lf 3959873587) (lf 1117009263874179136) (lf 3959873587) (lf 3959873587)) (node (lf 7583965261) (lf 8707718963693170966540) (lf 7583965261) (lf 7583965261)) (lf 1153054011731837136)) (node (node (lf 1220755) (lf 1144026463994478622) (lf 1220755) (lf 1220755)) (node (lf 34638710399019) (lf 950349690724188172) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 7674701299961603538964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358985967)) (node (node (lf 125905424130181) (lf 9371900847131911159852) (lf 125905424130181) (lf 125905424130181)) (node (lf 17047216314) (lf 140750105600060) (lf 17047216314) (lf 17047216314)) (node (lf 15906676933) (lf 1153024870108856362) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 4094009387) (lf 1144014369366474806) (lf 4094009387) (lf 4094009387)) (node (lf 13893214411) (lf 1153025967338799112) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930637) (lf 1153052362060709992) (lf 68727060930637) (lf 68727060930637)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 107213658783784) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1080966172667019322) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 7010429357724455305228) (lf 130306960662733) (lf 130306960662733)) (lf 1080994217999302828)) (node (node (lf 13624270987) (lf 819747494782369822) (lf 13624270987) (lf 13624270987)) (node (lf 466981) (lf 9150539933640156676168) (lf 466981) (lf 466981)) (node (lf 990910679573217476) (lf 7231970431693979353102) (lf 990910679573217476) (lf 990910679573217476)) (lf 17114800375)) (node (node (lf 12416360585) (lf 1116985074618056744) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 140752454844436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 6936804524210208047140) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 2751782949) (lf 116553870213166) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167502018) (lf 1152999579059339272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205487820872) (lf 8707746006181656166450) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 954863187500105782) (lf 2483200005) (lf 2483200005)) (node (lf 3154468879) (lf 9150539925943575281722) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929432590) (lf 7231871351402665394188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 3154370575) (lf 8321875998) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 1117009263874277460) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 7231862348601457147924) (lf 2023641) (lf 2023641)) (lf 141303956185273)) (node (node (lf 10403094669) (lf 7822320299542938452008) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 950362886608748582) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 1153035864822644772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 101716168335525) (lf 1080977167783411758) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 8560036922513145774088) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 8707746011679214305340) (lf 136905372803273) (lf 136905372803273)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 116561319460928) (lf 4765048839) (lf 4765048839)) (node (lf 532527) (lf 1080976068271767616) (lf 532527) (lf 532527)) (node (lf 53331750412365) (lf 7010591487311040937996) (lf 53331750412365) (lf 53331750412365)) (lf 132507192107241)) (node (node (lf 663567) (lf 116553870213150) (lf 663567) (lf 663567)) (node (lf 8120639543) (lf 950352988990685192) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 1153019371074240532) (lf 14564368585) (lf 14564368585)) (lf 16846315707)) (node (node (lf 303139) (lf 7822239236948668891180) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 140752455139384) (lf 34638576082975) (lf 34638576082975)) (node (lf 860261) (lf 6789203553321033809962) (lf 860261) (lf 860261)) (lf 3244337)) (node (node (lf 90067113590792198824411146) (lf 139646433460270) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 8707691939896383438856) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1153035866567475262) (lf 7181262891) (lf 7181262891)) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 1117009266760155220) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213631667) (lf 136347495694400) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 1153029266142167052) (lf 114912858317001) (lf 114912858317001)) (lf 16846348531)) (node (node (lf 14295408773) (lf 116556554731550) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 950357387305697292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 1153051256911921172) (lf 2056413) (lf 2056413)) (lf 140204578889919)) (node (node (lf 1026913085091496068) (lf 927841584031383598) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592313) (lf 140752455237700) (lf 4362592313) (lf 4362592313)) (node (lf 1892455) (lf 8560172049193664806954) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 24741897609229) (lf 7822347328837284118582) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 8781587002582412951560) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630630956) (lf 100066497314846)))) (node (node (node (node (lf 1335435) (lf 10939269166) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 7600959380553625829434) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 6272631652368769122316) (lf 130305886822541) (lf 130305886822541)) (lf 62129856700463)) (node (node (lf 1155085) (lf 1116985074618007582) (lf 1155085) (lf 1155085)) (node (lf 499733) (lf 1080973870054113352) (lf 499733) (lf 499733)) (node (lf 729171) (lf 8781496933888400261134) (lf 729171) (lf 729171)) (lf 16577880247)) (node (node (lf 1777849) (lf 9150404808059149271080) (lf 1777849) (lf 1777849)) (node (lf 9224227823600260169882) (lf 950360687451242532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1153022670682914852) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 2751782921) (lf 8322023470) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487591464) (lf 8560136028093227171896) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1144014371850010678) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1144016568389992506) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967751) (lf 6567806579146423091212) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788374734)) (node (node (lf 81605370723245044522893318) (lf 954863182198259742) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135802102669479) (lf 1080980467123880020) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 6936723450620822208532) (lf 1728663) (lf 1728663)) (lf 1153058410315055288)) (node (node (lf 1548429) (lf 8855355982071061905448) (lf 1548429) (lf 1548429)) (node (lf 35738356244527) (lf 1004406082405629994) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 1153014974235623462) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 128105521160359) (lf 116554675683374) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 7674611221371986198536) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 8707800054874742849596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178861))) (node (node (node (lf 10134610055) (lf 136350381572160) (lf 10134610055) (lf 10134610055)) (node (lf 368681) (lf 954876376337989696) (lf 368681) (lf 368681)) (node (lf 62128917192783) (lf 7231970430594467725324) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449)) (node (node (lf 663561) (lf 8322023454) (lf 663561) (lf 663561)) (node (lf 8120639529) (lf 1004406080123928584) (lf 8120639529) (lf 8120639529)) (node (lf 1777865) (lf 8707691946493453205524) (lf 1777865) (lf 1777865)) (lf 14020088513050138345532)) (node (node (lf 1351843) (lf 94566322012204) (lf 1351843) (lf 1351843)) (node (lf 69823216672815) (lf 1004417078730031164) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 7010591503803715354666) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 129205167038635) (lf 837769594571014198) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 7674692286165279014920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 8707908152260916215888) (lf 15906726059) (lf 15906726059)) (lf 3375485))) (node (node (node (lf 900812293645844612) (lf 1144030864524427348) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376418857106) (lf 131949717749824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912791199944) (lf 8707908114877520871436) (lf 114912791199944) (lf 114912791199944)) (lf 8121114709)) (node (node (lf 1237127) (lf 8322285598) (lf 1237127) (lf 1237127)) (node (lf 103916399648939) (lf 140751649472524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 8560036937906308562980) (lf 1826971) (lf 1826971)) (lf 9445881521099197104318)) (node (node (lf 88858040197222780681601030) (lf 100063880069166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 5239505895649074839560) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1153035865225297962) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 59926403964941) (lf 954863183003811894) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1153052355618258952) (lf 59928820162629) (lf 59928820162629)) (lf 132507057873101) (lf 109964249595934))))))
set_option maxRecDepth 524288 in
private def p23765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17445df816f1c0605c20b7cbf502be085410b8bdf17120a4c144829f17a62f245cf804702ee14f42b685731bea2fcc5f88427056e0ad42018bb517d6068411d8910800f05bc5e4833502de2f243d98007042a0a1a003c7b3055a07145f981b7176a15ec141816f179206545df8e711cd609c43a687150e86060c003881b17ea1554216481b8f6605bc5e4822105122f7a3d9c16f179239b415681c517e606dc5da857b050605bc5e4815f02f2154c2b8857317ea2fc41be867505120a3c5ef8b9f085a2efc0a286168e8b1d5c0c087178e2e1d1230bc15f02f215cc5f8857117ea2e2421384031036185a216ce850ba21d4429b87190f650ab60af81eb055a10b45df42ad83d607145f981b7176a15ec141816f179206540af8e1d1c6e2fdc73781790a76154c2b8857303ce2fd45f882090b9a0df433a8bdf0a6e0bf43d78beb0e2a0ab43a181809cdf05bc5e48e6d808e0a3c5cf4e379c3a07ac0af8e2e9c3b07ac0af800d011e05e45c4857104162fd2141c16f17920a0c2e481b7066b0a145e9428382be0a0c5f5828517a606dc5da823f047a2fdc5ca85e5012a07a417e828797be0a1c0898b9e8507057c121823b04822fdc5da8b950bca06dc04a8bd303ca0a0c10a8bde82df057c0b78b9f008e03947378df902f214f42b685711bea09fc5f98bf50ca239b471b83351cf6079470e809517d609045ca4e3783e608243b4ce37177d0cd60ca826b0ea61d5438987150e961da47428bbf05fe2f7c36e83349d0b17440ec4e6d82de2e7c0af80471cde05e429e8df50546039413f8e8517be0bfc17d8bbf17d639b41bb8bd29d0b0a4c1ba8bd3056a2faa737c16f173e39bc0898bd29d070884740c29317bd39fe3068e7d8bb617742864e6f9cde0a4c19b8bde9cd707ac7354e7b9cf62efa737ce6f177e07ac0b78b9f01ca057c13c82a31ce22f4c1498bdf043e08845c48bf5010617440ee874b0e9a1c4c38a87530e8639e473dc5c9046a0b045f54e7997a603940af827f0cf6153c13c8047032a39e40dd82c117e62fac328837704d539e61518ae115c62ed40bf804f00a6009c5ca8097012605242864e71977e07ac0ca8e709cdf05bc5cf80e502be085410c8bdf17ea39bc13c82930dba2f4c15a8beb06ea286a737c219042a0c247374e7584d639ce3a087db0ea539be5ef8beb06ea2fd414986dd17a606dc5da823b133d05be0b78bbf1cb608547394e5b82be396c29d853d053e2f7c17f827f003a079a72dc15f02f200340078e5b04fe15240f34e5b85fe39ca71ac043171200340af820704162f7c5fa8e2d85fe396a0b7c15f1cea05bc216c1f103e62e245fa8043085905be73782a31cea0a645e981c517e607540db85c9176a06540af8e350a7a15c42b9816f1c5a09f45fa8bf107f6007420180b1171138d62bd815f02f2003c0148043009609f45c48bf10a9238d41fd84030c2a2fd273ac1d5032a07ac14c8bd3036e07145da85c917e615ec73a8bf50ba2155432881d91cef1d2c38987b50f7e16643428e049ceb0884739c29f17bd39be0ea81951cde07ac14c8bd31ce306dc0e28bb50b922fcc2bd81810e861c543a68e6b9cd607645c485d104462fd2737ce6d05322f4a736c1d5032a057c0db81c5176a17245f9857b03021d0c38a874d1cd62e2402181790ae22fd42e881f303b139ae04181f103ad39a63a18e678fba1d32721ce3f17e2057c0b98e4302e139962ef81e49cc7057c0bc471f9cae1c7a730c381009615cc1cd4e5f8702012c2b9839c9cbb0c243204e5b8bbe079a72cc15f0ada05ca72bc7db0e9510b62b88178884f10b427a84269cab0e041cf80270a3a0fcc2144e5389be0f8a728c7910295393e05287c50e471e743914e4d89ae392e28d849a9c930774719ce330e95391e390877b8fa61dea719c7131c65391600b801d0181390e0238b9f00862e24014800d06fa057c29d85530ae22fd42018493071e1dec38b872103ca2efc04181ff014939060af81709c7f057c025857302e938f63e18e3b8fa61cea71cc5e90136079a71bc2ff17bd206e04a881b02f214ec0f24e35810638cc38987410e9606040eb82a304de0bac13c8bc89c671c7c05247b18e2e1ec429b4e31976a206c4a685c9047a08fc5ca8bf7012a38be2f281e49c5b154c2b88bf50ba219440ec8e2b8bf21d2c3ed87be8c2f2e240678b948c27184c29d86169c53056c0298247030503263f4872c818f031c00a80c89c4f01442bd81829c4b026c28645c9976a08cc5df45c78b9214e42e34e238342065c5d54e0f8a4e383a710c3d30792132a70fc5e50c7938760b2830904fe15240f14e1b8bce079270cc5e10c711b5e18e83e58db21b5c2a843df87ca12d41ef45e382be15cc0bc45e18bc617842864e1789be048a3c8c1290256009a2d0c7e30f21167e2d085330b3d38563f187a09c2714a426586ed0a1912a625784a90dc9384629383a707de11dc2254e0f874e113a706c6d50dfd382e1f784228c8317940f4463f8c82150c31f4e098dca381e39987a90fe10c5e0f081e5025a179c2f4850c860b0c1404c81e6862b0c5c28583149c0b17442fb4e03801a0792700c5790baa18926ffc2dd06460dea6fec347080937ee28f84cf0a1e14b2202c0fb029d0246288846d0809023604680910a1937e62a6853b1bef011c0bc4df581ca09f26f9c15702d1) (q (ReplayFast.packedGroup 6 0x39be3f4879e9c2b14b43cf87e90e5a1f9c70a4e6d9bf60dec3d387a90ee139ae26e85b70d8539763648dfb1c6e396e3cf8e4f8fd21f9a724c5230d260d243724e438f3e37ea71bc5230d260d843724e358dca38ce3f387e90ede0dea718c1270d96149407d826f06a60bdc3b287e30e5e053a716c0f301de009a715c3a707c51f863f187e09c3b14941a08127029d38560a784af0dc9380e70a87e09bf31a5c29485a30aa21b4c31586fa9bef0b4c1bd47338f521cca5fbc37b17eb1cb43f4876e97e70e8c1e04169807605a25dac08f1c5d163e2c8858f09952ea636a86a30df92e7e2a6854300b6063a182c163060a38940f247b38ad21702362c5890f65026604c850c82e705cc5e9800717520a445ef800717520a54362481b8bbe078a3e9c5490c1d1df627086970d81092e2ea824b010a076a3b5c05f0995091e042824703b51da604a81e48eab1e743be474b85061cda39dc1650a7a09f2362c13d173d17262c2855086eb191c1ba442d8c8e10b21b2c3ab004d075e1be8493071905ce0038ba903ae065c5da8195056e05940d5817283af0d942e482eb056e05940038ba903ae1d2c0c58193037e16345f98bf70ab61b140b280071752055c0f682390baa07643a787d30e7605a401b8df5173d1d2e15b874182ca005c13e41d785d60adc0b28545032601845ca81d70d8b2efc17f881a83af001c5d4856502ae08dc0f6808503ae1d3c3e9873b0d8a05a43a08bde8b930d9415b81650b9215146fb81928b93059415b827a86cb05945da8365047a172411f823b172a2fdc5f580951cb90d960038ba902ae0d943ed87370d8a2f7c3a587550e8205a23aac0070aca2ea23a5c165000e2ea40f5820303da08145c48bbf17ea023c7164741806e00cc5cf814517111b16003829d17510d965da83650d890dd62e685f686cb1dac3a5874102ca001c5d48157054637e415a817f0aee14cc29a857d17d60004002805317ee2e543b4816903b61ce45df87dd0bca02543aa81e905d60bfc5ef837504d60d9432286e10c751da60b28007175207ac101820103da2e245ef8bbf011e0bfc0f046c5976a05940038ba91c0609e43b4800717520bac0ab8e1d177e0bfc3624e1d8e961d040ec81d70a6a00140c14769840207b43b44e03800e2ea407282a1173d37e60038ba902ae0a8c15b8bb5032e06026fbc01704f12fc632285c09037001c5d486c5853a2f7a35ec6bd096e1b123dcc7d30f711f1e2ec860e8f6701840c947118e9e1c5c71440098e2200223a6c5710c1d1d162bc87198c9a16621cfc381083e0e7a38ac37d0ac6124c1c7471382be37da20ec41d0822143230bc507085110b62e68579085905de0af8176885b17dc29b87bf0fb61eb20bbc56d02ed0cd62b882ad82be05da139c063099509c61c0839e83bb019c265417182be010c10f8170805317440ad8083080600a20bcc061031d05ce0c6858917e505be0af8172805338ac0ed400782f2057c0b78177008e2e7c0218b890052003c13981eb050e2fc40ee800705d60a3c14f8bc917be09e410a82211cf62efc5fa82710106100c71981da82df09cc0f5817903ba001c0af857102de2efc19a8b89043e2f7c178829317920ab45e9433584e607ac0bc857102de2efc2b68bf317ea19441388553050e2fc401a80830806393c2fc42739c8605e60ee800705d6057c19a817917a60a145e482990e2505e619a81dd000e057c0bc8bc9085a2f7c156829f177e185c5cf4179838a2fcc2ab81b7176a15ec19a819503ba001c0af827304de0a3c5cf804702f215c42b98bf517e20df430b8bbf0b9217440c085370e861f743d746179bf2011c0ee800705d6057c0f3808f1c3a185a389cb9f008e03940bc853d04fd10b619a81dd000e0bac19c4335832a0774003815f03d61c645df8335179210b45e981b7038a2ed42e48bf30af60ab45ef821f04422e245fa80830ba215543288e7703b50ab617582ef17d60ad41568278885b10b47418bf4885b0b4419a8bc90e322efc0f581dd000e0bac0af85d1085a2f7c10f8b8901060a645cf80e504f239ec0ed874b0e9a1c4c38a87530e8639e219ac719177e07ac0ee800704de0bc45ef821f04422e245fa80830ba20cd45df8195036e07145da85c917e615ec0c08e6903b51c660f58219042a2fd45ef842d05122f222e5c7190f8d10b621682ad81ca0ab2216c1dd000e0c8c0ca82eb02be09e4151829317a606dc0e282b5176a2fcc5f5857b0ca208ec3a2826a85071f6c3a041dd82b2056c5da8bbf03ba06dc5e98283042a3a02141c159176a07740db8bd302ba2f240ad8bbf02be396c5cf804701ca05e429e827f05fe3a020eec15b177e057c0ee816f0ae208640b941dd82ba2f240ad8bbf02be07ac71a817082df05bc141400782be001c0ee81eb02e605c42b8804317ea082c5c441dd800e057c0ee857102e605dc110804717be0ab614f8b9e83bb001c1438bf102be2fd4138828302de2efc0ee81770052010c5c48083080639220eec007050605bc5df827117ea15741438bf102be14f42b68bf30ca207745c4821f17be0a2414f86dd17922e7c7028df50f7e39ec389874b1cd5077604184031c560772143c15f009615cc0bb428397ea057c71f817302e22fc429c800b0086011c5c48427173e100c14782991c622f245e982b7032509c65fa815f0b96) (ReplayFast.packedGroup 6 0x1e7c0648ebe9e6b17a404d81e48fdb0d5c0a8475f8ec21d7c39987ed08093856093835b0d9e3852799c0431cc53cc62ec85509e5f003428e80a91ca13bce05c8ef308693cb628e850c9e571dfc39f46358c6e18d42a84f298ade0e6a793c3b109953c96365876c9e4712c43f64f21870e10aa4afc95f02993c7e1f9842a8fb31f6473d852c9e3b1b543814f1b9dda052a4aec95d1cf3136c73c4f19874e112278bc4e908111f963f28e7b0a5d3bf603980ff1df93c5634a867c9e2715d4788c04507313c3e28484289e1b02e40a846c389c216e417386c29e17143c267846507123ae2705c4791c153c261b387029e0f1c1434b86c29e0b1a5c37d4f0384ee19f2780c4b5098e048a77fc6931d5d16d62da85509dfb138417381229df715cc13847a58f1a1e924afc4ad086525764ae868912bd3be61a981271d7d3bde34a827a9deb10dc21a84ad1de713ac0a64ef1874e1202777c5d90c213bb6022839a9dd719ec6fa4ee9811602c2764c47b1d913b9e3c183c09dcb1a5c3854ee38a0e10aa770c1890d4a164a76fc6d50df93b7637e86fb067618640a984351db71e343984ed98166038276bc4ed0a453b5604680b09d2b032472784059d2a1012769c3f50c5a1122768c5cd0aaa166c2fc8ecf8f2a1eda766c3130a193b1e0548ec69d8702547174e3786c23b0c71b4ecb9d2e1bea2f0c68d0a45111e2f0844707f13b261d3844a9d8f0fcc21247978b321e5c3db4ec587e214323edc1050fb53b0e3f88ec18e66054a75cc4870b421e842954eaf8d92148a746c3ef08913a1627584329cab156c6f94e278bc218f2395c56b07350026004872a8bc7012c2f14e2387d210c26fcc40d0a19206e34d86c08fd30e9c1ed47e3820a017602e84ca8fbb0e5424b47db8206009a3ebc0491ca91f3e2908eb88a3f147c746472d8a3e1cb218bc163062d1f263828df8805307fc01447c1853e3aba3bac47b0ee91e9e28f87a682d3159c0b443758aaa0dd23dec1631035091e0ac82468f5f067c71147ad834a389a372c15b1d090546292815082ff05640bf45318a3e14c20c1c159030506060ac818083b7056c0ed41d982b607621c5c37d07150e361be838c871f0df41c744338a4210ca297c51f0a5d148e29186e482ab14940aa414d8a4a05320a9c52502a51b9e29186e68dc7148c37146eb8a461baa21cc521087110de29084368863148421844358a4210d23cbc7dd0f2d1de63ee87788e731f7439c47958fba1f02258c7d709611e163f187848f0f1f8c3c3476d8fd21e523b1c7e90ec50fb63b683ec8f3b1db43e7479b8eda1ef23bfc76d0efd1c9e3ce87268e3b1e7438e45378fb614da004c7db00111e663ed87c88a6f1eb429b47978f5e14da277c79b09dd1e563cb84ee8f0b1e6427744b18f2a12c21f6c78507d906160ac81849d7f03ec0a7c525029d14ae28f852a9cef007413f46e98a461ba26fec5251bf9125627084949c37059473b471580721c52362c1610d89092e0ad824a8ed3058c3b4417982c205e25dac163176938360b18e1a979314a4706464182c619021cbc381072d0e761c0839c8cfb123433e40e9891e03a20bac15f02e906460b08190832705840c941e182c607820c7c161031d06360b0818c831705840c5449d8912127224cc48909310fe61c283f887330e041cc439b87020e6a225c52708950ec61c183b083d3058c0f441e382c6078a0f3c16303cd07960b181e4889b149c22644498a4e1122227c527089d114629384508e0714a438146fb8a521bea37fc5290dfd05ce0b98bc884ff059413f428182ca0a0213ec16504f909e60b2827884f7059413d4df582ca37d237ec5290df91c0629487009d0f1a747434e3982c638e275ec04108493aee23585ef1bcd3ae60a684eb08653ade1f784289d6b149c1d384ca9d671b843858eb18b6e1b02757c2990542345a756c3cb09953aae2b685c29d530404091452d8a3e14b23c1c7d70f053a7629186cf1d391f5635687d50fcf1fa429187e70dc93a9e16886be9d4b1b3c29183550d261b9270ace151d1712942518e08892b1a6c17286c2890f121c24a4e2f82c638ba202c52506c210125d4c52917511dd61d38e8a8e531dd439447898fd21e22732c1631cc93a8e35d8e871bf112e625c84c90d7d3a8634c85a30d753a7e26586bb0b6e0ec2707c47b1c1d2fde2928bf697eb0dec5fa8e1c9c13148c7044e358a4638d272dc3ef0a190b1e28f85130d92396a162c2c509920b1a704ce09029d2ea61b38ba89d3b1a341a18e349d37110c063475d824e1d72726c4891c991d7615982f70eba1d963f187649d3300f4058475b8fd21d6a3c9c7e90f2612c274bc69d0d421542725c4891c953a562768e368ee71dd43b947d18fde1e363e8878c9cb71b9472d852c9d271234286490b89c21afa3d4c6c91c6d1e9e26984710a551cb63b787710fd21ea439687a71216053a39ac7750e693a4614e8d148ebf1f5c3af4e8f8d321a542a84bf797ee053a746c76f0ee21fa43d4872d0f4e053c273852c9c670d247198e489d1718cc2244e6f9cde1cb2744c6d30da21542743c48d0da219f224dc4890a32126a741c489093539e6244851b1cf13a062b4860e892f122424b4e7b8f521e9a73cc0f5093539de07282789bf316b46fc490b894a14b2484c90b04ae2422738c62b0c5e154270ac5231c29))) (q (ReplayFast.packedGroup 6 0x54274ec3231d3927861a3834113c1231680488c511a141be005800d01813c5e1328261121138d61a78bf709da38d207bc4e51e2d03c607880f7004d41b60648e4f02a213b42f0506b8b4a16c474450698d0a1a1c53850678d563582832c1e70a76398a831c3830916132a830c20b03e235e282fc0fd01d10fde09583f70139417660d82051819416e0b2816105953ece0f88fb2918b0d044624f2580b200f403f47f9824e3c923fbc7f70ff2009a80bc80d101e009a462c33d068623127ebc2111fad3dde28b8f76812f13d404b4e3781f638da585c0d316150d561a483549f9f0d8c80b4f3b83e23f3a1f6c0fb1e750dfe1bf83eca0b314a482c50538d9239223d9c5830f653b1e04a81e08eeb147476341698a521dd20abc15702d13ae633c85490a8a18f433d87028fd7133c2878eb88edb1b3c1a185e08ecf0bdc3b387650e661fac82944a78d421a747448e710dfd111e06485250d96387409384a70ed9025e04b8446a0b3122c1c184e10d2e132a82bc3251eed4156343868510f9411626c8f969bc3146c8224ddf9bbe192c6f04ba38c7611423d7cba30f5e33fc0d48bb6a0a7049c828c35b209f148c0a7c4af029d41360b381f7041e07ea186c30d0a19412e0f682051ac141267df8228a08f14a4245838320831a8c8204f0d86b63c32822c4db092d310662d81f318810f6e1c0838307b5126626c8498a087138424583830d36410608084caa07f1c147824b2f9f9618342ed86fa8fd311ec3f445b58b5216d2591cb23040208245974933926622641b0891c873f01142b7839e9f7724bc4958683126120be2938fba905720ac4178550a07b07840f1800d20652df65be8b71041e2cca81dc16502c60c727afc08f1ebd40e633e85508f5b05643d650379f0a1662591cb67040a2c8a81ac5111c293ee60218fb8a06714ec0ba5031811e0782817c56d205b010c0ba502b8baa0762814d02915f6080457850298406081c5914b4d960207c45a650278ada071c810c03f02e92cae0e0902095cf1e643da4ad595aa2b9c0d48b2a95ab06ac56a502587ae01fa420c5291082219c1ad87fca0034004470502386b62762014c55f005140862c4901f80b6064280ec5d103b52b560da8ad4a0370d8c50e50198b9a17e280bc34f06c225d280ac05b031d404e02d818aa023016c807c589031d3f968078fe4912f225c451835d1241225e1b1835f112d403e29380bb016e226a806c64d04d5402e2698a46a0130d3c1a483431175401e294870aa00b134c7a4435586c20d54463500386de0b227f7c0511fdd40061a98a1c9fff016c7fec58d031d3fee15381809ff314a41b7418580a20612585c52701be2c2a7fbc5d503b53fd63268ff38af2166a7f8c053049a3fbe2be81829fdb19147e54feb8c0615427f4c0950c812c2e0638b0a9e83133c7a04fe79cde054a7f2c527112a02e44894fe38b363f863cd87489fbf149c294863f8c8a18fa7eec58d02f13f6e04a80cb80c2032a7ecc02d1be53f5e2b08fd31fab38f42fc4fd3806637ca7e8c3d11cc114ce29985350bf13f3e041823303b53f3631086e69f9717643064fc98c620eb42244fc78a320fbc23c8605072a108a7e2c3d50ad601041ce4fc38ad21aea7e0c4d30a6110b62aa842c8fdf1474057814a88631fbc3f8878d1cf610c4250852a9f7f078c0f4808f04613ef6020856b07aa0e6a7dac1e9044d16fe1d985be974706ac0d081b5174508361068d2d040631a2106c201040e30c20ffc63308fe19ca0fbc1f703fe310c0fc8c2483ff07fc7da41f798ca34a40fb8d6a83f73ef40fd820d1a113ef662681f5185d1ece32b87b29f77106c2404d318032006c74b4d219f7634c41048d209f7708041028dac9f7315c40ba4c19806e00ec0198c1885e30bc46b94fb79a4a080c6304fb5842234127d9c20b1ae13ec60f681f303e234346c58f6518a13ebe618820b1a713eb62f281e29f5715c43894ccf999e0a5c14c8cae999f333c1508d0c9f5307c40f68c209a0330fc1018d009f4f15c40b74fa589aa14b27d1c4351f43138c2954f9f8dfe1c043508e889f3b11fc7cdc673088619aa7ccc53b0c793e5e28d84969e933d242964f5b89ae3d6a7cac58f03253e4e26b83e29f2303a40134eeb86363bac18a4f8f9d2e1c027b2c0431ec93e3604580c49ea311bc7a84f8b88f618cc3384f8981b231f27c3c53d04f53e163cd873e9f07141c2114f818ab637cc3a581829c630ca47184f7f8d260aca7becf2b07153dee22184809ef30fa421a4f778bde1b2c36f4f4d825209e20aacf4d02a93dd636987029ee707847b64f718bea1b7a7b6cf6d03da080c1008c429edb3db460f82071a093dbe0f68205040235aa7b6c1f103de30927b5c4e50a593da62c3858509953d9e0ad81ed02d13a467b38e911b213d9e144828d1a591f9e3f3852a9ecb15c41118e6286e714a41b94f63940623dc1b08ac69ec300340f24f5f843a39927aec4e709ca38227adc3a708f60f8a7acc4750a5d3d5e1a380fb0a3e0dea7aac5cb0bf11f9e3f3879e87b713742db83da9ea702540134f518bde10227a7c44309051d362ef874c9e9b3b6c21b4f4b9bf63d2674a879e9e8f11e42264f45870a14327a1c38708493ce61b18f389e83143c2954f3f8c66112279ec5831d113cee1ae8f39816e054a79bce890df53afe6fd8353024e) (q (ReplayFast.packedGroup 6 0x140421449498eda44dc89c895b129214740a583210f561dcc8af907106964562838c6870d0a27124a4c79f019214740928509025a2524304842908f241c41a581510d0a456a838c685131925263cf80c912920d2c838495b815e458c127c949049e1a144ad494984c225228b1c6a306ce1b548688f1ca2bf136c725498984d2095c4c44f4589163d128aec5130dbd43ee3198f468edb39e489b90fb22be147426a868d069e0b1c8b1879f1c9e41b42f0876d0dd202cc3638619214a186c8ae852707de114425d850d025a45963438a38a2c737ec2988475157d43ee73c913721f6457e3428687158d43ee26a868d069e0b1c87d915f22c311c429850fb89aa1a341a782c722c214b46fd853109ce139454c84610a462ab43f883ef21f63b228b0c34f09aa1a34163915f8f3e393c83686e9016618647a380b922bb1a1c556515b817228ba87dc73321f5456616e837aa2af1184522515594e211c48a9cde10722293a8a8c47514d9453e23884751495453623a8a7ea297118452f51498856109c1f78482a28f0c9c50d5143a286284a82fc27520bd4346096813f015e4342884c5ed0c12442436f51458fda267a8a1c7ed132d436609690d8865727a44ae89d913da0cac2f886cb0a2643c48a0ce030dbd25ce1a08972a27f0fbc6fe8450a27b39e44f350bf9bf61e7c06490bea2731a1489c868f8d1e44e489dc25712fd44e63438e7914e144de73c9068a26b0fb44cb4ebf93da29c475f8a1aa26721845278e5b08b6299a7e3c0b31e8f0fbc7a34e5b8912149c1f784791f923f1a4afc5271cb513a623080b90f12032427684e912bd44c629383ef08f23f2470586050bfe3a4a6f3cdc30dba379a897c3ed13ad44a628e8509026610aa790c51d01d604ec79087ea9e871474075813b1e86121a779d1291de544b63bc87b69de71184779512b81723bd2894c4ad086d3af675e814a8fdb049c3f6512787de11dc78c4fa18e6203243c6879f1f4210ca892c5271f923a4a840d0810f3d448637d86fd0c320cec7d1815109ce13ac29587a50869431e23085110a561e7c064878922413f1e7e390c69da711e41f78fc90a4e0e9c7698e930c0a0e4c7054e938aa20f94749512389ce14aa890c3e90172257a7d1c73101921e343cf8fa29e7f0fbc23c8f3e8fdb02dc3f650b1a162109288fce871ce1441688289e6894f129c37e511d8ade09c288dc12d20753c263518f08830f061c03447d98f3e3f023eac79d0e911ab634687d50d5a13943ec47d58d1a1f5288cc0471c81445e3ca87caa22b05940b082ce92e70d1c4b949e1869e2782510ce791441444e0cf8fee9c9b03c47264dff8f561dcc6ff468f85ba13541a38f5705121a3a708c0b31c2144460b2816306291e3e2b784968e6b1e3c39a814ca21f29441b18990a21b115c05e8f78a2171a8c1b38e711e39150e2a1860ea2130ccc4ae4ebd8a3a142475e8790a20f1534307476b8bda082c620406380c61daa882c35d132d440e02c8026a203095c4e250bb84ae42ea788c4151e2143fe05b897ea067010c04782172066079287ec53f004d25ce1a589729e1b049c78650fb816605421fcc34b138d023604683f8a1f3018406050f789aa43c287ac3911bc13b9e1918a3c9bfb12ec28647619dce1e8a347c68f01f60acc3b08e7b0e6637f4273852ca1e718240578428a1e3144c29650ef8f3a1cfa86bcba921ae1c3a876c34b068e25fa875c43f099543a61a782c69ee317d405180f71ee1439e1a589d69bff0d046ff50e589aa0b647ab50e38c664352811c361204526d64e486331369438673c90caa1bf09a44e450dd842e420a86dc25704ca245286cc3370295435e384866121ab1a8c1b38f1ca1a715bc1cb50d1976a0c6a867c3690df94336080807d05c2385a7b8c51706623dc2865c6850d0e2ae274ec2dd1d39381e70385e0a19317a41fc50c787ca1432862c6191e390d961c18364a1870d744d050c193de42fe1f689a0a17b095c4c650bb84d2274285cc34f0696263a85bc6a30df542d61ab89a08c3f187c4c150b383da34b2712ce25062d25ee12b897aa14f13dc85349cf869e273a858c509029542be1a5834712f5273e1a589cea15b29ec1b18998a15704ac28650a98e061b4408150a78a16052a852c6850d0e2afa851c193075a163422850918a724242362c1cb0d8a074a5d1c5470706152c1c28ba2a1431144330844a9df7022c5a8c05901812c5e16682c50d3e09fa145cb33162e0a2c5a844ef80963bea258c4b109dd170629d85430b81427e0948280a13b022c0604f1b81ca09fa24ec51b093a39348448f1aa137062c0c680650b1d04de09b850ca133026c0f450978bbe079a205c15f02c6089a203c40709c6102a395c3cf0e55425609686d50635424e2ef860ca123150c306508f8bbe07a2846c6dd1bd9422e05c843282070b14166810304fd41ce0e6907303a542262b7849ca10f14f42a4860c8ff314943fc50858ae2398a841c08f01613b2e29c82ac930f3b2c1ad8363130d3b2e7658a3ea10303241f645af8c6616ba83fcd6f0402342a83ec3af08a13e2e28d850c9d970d5c4e745af82d23e2c28383f50b5e3b2a83dc29b1a6d41e6300855083ff07fc3355067a0ce3602778c3e11de20f7a83bc05b00fd41d629486d51c4a0c6a048c3e7012141ce02d8192a0e302dc0a8500989da) (ReplayFast.packedGroup 6 0x20a2243c12d0a3a378407a90f5070245a441b848710ae3a543cf897112ae21a24b8ca9112af11c47e04857907a396c4fd4837950e2a8c4b88a0d05a60cb42698f56890f121c1a791670f3e1f6654d84e50172118471b8fc113e5121e4f68a4f22663a543ec43f98e121384096851d106e040434d82e520b639e41fc84870d1222047538aae890f215c384883707f239e4172869b0a26138476480eb0276121c1a786c90a26147476090f10a5e129425184d308a6148c3f8873302a602cc41c860908520fbc83e483990720fbc4ab4ec1869e1b243cf80c91c9e12a43738ec120f93b268b48689069e1b2476490f1094a128c26985230fe21ccc83e815307de02cc4ab4ec9869e1b243cf80c91c9e12a437388391d83054c30c8fc690af1c2441b83f91cf20b9434d810120b61384096851d0d12215c52f8ea78a4e0fbc23c89bd1f923a4c4b4c5ad0d810fe673c82e50d36144c27089691d4e3b04075813b07f2121e2678dfb0f42168424343f98a260fe454d4ec185ca1a6c27091691e2e16e43604ea78a263a161a78a9b88c214bc414879e92d339e44b4868914e525a6289842f1d4e1eac39487a30f061e843f085a10f3e1e24172869b09c23b044cb84cf12d203ac09d8487890e0e1c4d9c6c112df19a4331842692d33b0436482e50d36040427081231d0a01ac289851d132211c41d180b901c20f04219809f070e0f9c884842a906f04b428e89b30d8e141c36c8e7915363dac41b868912c704b428e887f11022abc23c91250c0a10a413080af12dd20de289851d106e39747a48e951c6e134c3cf80b30a5e114c879895790723b241308962907309844b44837869e20dc2678dfb21d21e7c25780c91c9e054c37380b30c323d1c4bb4837825a147441c883713ee11e489286050852098405789569ed7291c4f790bf14e5291e2898f6b22ca397442a88571da6291a8b2c9e71bf6458e3cf915912e92a6e4d98e790a0e144c28e9163154a45ac09d868922ca2a6c304847d085145ae8b29169825a0cdc3f74a058d1228128b1c51322d526ce73c837122da031c8b1898112ee27f4557882d1c8525de36489b31bf639743cf915912ed26ce4fb89b3016e38da4c0c3710a262a948b48dfb0f3e11844148347069626028b4ca05153602e4230834708fa328a552c6c91f9e3b0455291691bf52a965528978a2db04b428e83ef08f214b432c90d108513dae7b58a5ea2d7430c2178ea722d31e7c8b3c4611051430e7e790c313dd45968b2868904c225ba8b2d1610d1209844ab51638a263a9c3cf8689200b29cc74a89e69d4f37ec8a5852e953728147538a9a9ed739744f24a4793ce4014523486990d221ac72d4ea781f61f3e23080b909a61e9c1d1879f1f421e243e746e985a63d5a0a7c0c91c9e1b9c37484ed029d0b1e1a782c70a3e1a2c753837a8a3f0d3c3b787710a3e393c73d8f6b09514586364832f22b70b4c7194eb386663aca8acce4f01920d8c2548f38984b082c612513986c244de05c84611c6e20a427291358f3e14ba737c3ed1cde14ba886c39d084d1c4e2b68712a2170a54675510185f60b3242fc85f14de396c5325081a22237f283ec9b31e722aba604c0d918113b061b18ec0a0f7123c246827ca0db41ec6e14fcd8a521b547a28429084a15bc7494ec18d923f3476087f1094a39ec8784ec19f9a1fc405e8ec0a08f42047a0503b87de41f2781c5130a1e2b0a704c6931c113ace2f886de9d0b39ac26e8eb28937136424d4dff93d62a145418e5d14dd37f629383ef08f23f244de89891d2616b435e4aa5817238da4ecced31cb62a5a4dec6d90c5a14b24c4c01b00420e0c060844a905b393c064840507da26f2414c789019202e43f3c15302a212b4742468f9c9e032420283ed13a914b629383ef08f237f474644d584b625d2127c04321b9024612784d501221a14347913701ea14b46ff91648d1f1a14048813b049e13543549137022203d4089868f0a5a1e7c3c487e70daa2ea4784870f0c3218cc3438aa5138a443455647e78d521c243f3452d8a5a37ec2888aa48fcf0b7462e80d917b51ab61ab89d88d1b1b540968529063638945da84bd1e390246127913704ae44dc34284d5136220a4416851105ba14b43d08dff0f0e263413089510d1a275c048868713891a3626a85110a5a1e843c3879f1c9e11b4346834f20da1f9c35686e90d9a10b406780f681231b54294812d0912146c6f0809121b1256e89a89e6812314341c3809f01211db607f812287271b5481d8392872b1224294851d17520d9c78490d90cb23894213831f072a059413b910a849f44dc12786851bfe37ec182ce792201093e3b6913909aa1aa412790f11bf614c44ad8ba9060a1c3a4adca3908e243d451243058a62114c08086a30a3a04b45d4836722c63c7488a865908520e14182813d07273c0c4ad43058a3a14c42298ba90d460d9c78e865908520e1428084270c56040488a86d5025a37ec878852902964364182831f04ee442c8af839322c22a62127d1390eda44dc354824f0e1e2ea44c449498a3a02bc305842908560e4c241424fa27204043b686a3226e1aa44a4813b01ea04f40898131022a416c823824f1e061a1c3428a389e07182435186d521ae3c0c213910b0ae608c2127c6a9049e256e35185290a3a2ea41b386d521ae3c7418d86591c4a)))) (q (q (ReplayFast.packedGroup 6 0x5f40aa852282fb0b1c0aa851d025a1b541c9817d12be122412b8269072b1a244e0417d858e02440aa817d072609a436a86970a260cc412b89b68727144c163809102aa05f434b851d025a1b54198839502020d9c784911509aa257c1c9825b091218d63448a6c8727147409686d512be12244cb83931335135653183f984b626521cac513058e02440aa817d0d2e1b54096851d072a18d44af848907f203243cf852f1bf645421fcc2c702aa02440be8697072a18d428e812d0a521b5428980fb09aa1a3c4af848907da0fe44ad468fa24e44fc8a780b31fce14ba31ac6d50a260cc453184750a5e1e7c06483ed132913561ca82c70daa02440aa817d0d2e144c198812d0a3a0cec1ae8703132a257c244910507f3266c40f8392872b055426a89e8872711d428e812d0daa257c24683ef0a523d1431a826312ba45a43058f20866302e42308a9b0a5e0cec3cf870301921e2430c8ef282fb1c3c5d4817d159a282423a88570f3e03241f689d282fb144c416870f175229f44f5847507f214ba0aac2c70daa04b428e80910d1e05f41c986970e0a3c14361861902aa0cc412b89ba8727147409686d50d1e2ac4541846110720d2c4e9433182aa265412a892882ab1bf419d80b908c2448425284a11dba13ac0aa417d8a260b1c0be83310daa1a5c3828f050d86138473c8f17015e18248b480f302263c1c73585ad0cbe4432198c51302fa147409682c70daa1a3c2948f4501220cc41b38f0921ae43441c9813d072a1fac2898a9b06961b1e34489c28663144c28e812d0daa1a3c1988e7913f220dc3cf80c907da26e2347c6330a590cc654d8347069625f20bec2c70daa0cc434b87051e0a3b7c3618ba90c5e18cc0c680c706762a6c4ca892913ca02dc0be8c8c8663147409682c70a521b547a28091066227ac1b38f0921a226741c98337092309444ae43318122147409682c70a521b547a280fb066229bc6fd83f98f3e03241f6899c866304b428e849121ea217c3e78a4c858f024419882c707f242ec54343f981220cc41fc84e1058e1c2c363868f1cf2144c43187ab0ee60cbc50283471bed218e6fd8f5915811a3e2708a810d8e144c23a852f0f3e032486043f9858e2b3c1348a84858f0fe43ec82c72176148e53f825b133d0b1e270870b0d8e218c73c86890d92144c34782c71eb21e9c5008a951c2238da163c34f0d9213843cf8e4f0a46128c19782c68d1f144c554868f13ed218e43186c90a2621a46fd8e5d22c521a6536900508ea44d2431c6c90a2603d487a9169229e2574297879f0f423a543f08eb313d11f663ec8acd04d22a0a42bcdfb1f822b0c87a8aa08fb31f64416ce790d1209a455e47eb8d122aaa3ecce7909d11a3e23a84879d2a44d21fcc70b07f2121c373885710d21e7c87a868f069e1f62347d14d1f82293a243c48709531c2c37344878a263a1425443f98d1e218a198c09107f20cc43f5889111262b44416848715691d861d18fa0890f2b442708a87090e0b943b047eb92a621dc19883f9025a1474048888b11122ac41f78479137a396c7699131224a2b0c55083870c0a15cc23887eb085204fc836495386620244431887789c20cc41fc86c7090d2196304842a90c72a0c230834f10732a6c8b38f030f3e43d47e08aa0905b04b428e83ef08f226f489285ad0c0a19ca198c3f901220cc441688390dce04b428e888f111a2acc72d8689158920e63738513150a2a6c1a589d4905b0cc41fc86e701220fe4198882d025a147473c883710c613a2416c68f0dcf1384363c69b05ca1afa347c5131cf23a14274c68914dd0cc61fc812d0a3a024419884e90d1e39e436388390f3e1b9c19b916906e2044c8888dfd105a27f241cc12d0a3a37ec55783ef137a258a373c79f019209844ac83ed12a51b1e534886710ca11e47698f6b14a21b1c2388b7912bd1a3e447888d14162acc72d88370d1e1e7a274c42f095239e406389808953144c8618a9a86630fe4096851d012213a443b84e11cf22594198833722d20dc44bb811321010cc61a786c9066237ec87884a50946134c29187f10e66054c059883886630d3c364879f1d8203247278e95099e1b9c25482c70c32054c19880b31e8e25524b2c6c9148d21de274812d0a3a39e46ff883710c71a2476048379bf643c443c88771556134c4ec44e99cf22a921fcc12d0a3a1c2427083f9090e040434d82e520b613a44498a870ec23a9c55a4761820211843b08ac70a1e439c54d47619bc203d487a838702462a8c03584d307461d847e044e985ca1a6c080905b09c204b428e896509d220dc43184e1027603cc4d98eb112d20e72431c4e102020b94091869b17e6218c4b54bf3a0c6149c439496ba2d2416c096851d226209844b548639f8a1b0241bc8631d4e299a274c96509d237ec5388461069e14c429784a509463d72274c79f106e1e7c2749159133d2596172869b0202416c270812d0a3a378407a90f507020e1c8b481231cb601ac4b2896b04c2299a4b2cbf31d9211847e0826112c93b2652791331f812fce3cf87a30f0620dc527913309a62fca243c12d0a3a121c7648ac7141a37ec3cf80c9225d3b264348ec90f3e37ec43d887d155a3b4c4ab8a989d9303247278e9513da43fc1a78a9182a2054c27684a890d3215c3cf8dfb14063d8c89b48579d2a27b441bc461069e) (q (ReplayFast.packedGroup 6 0xe7426c85c6937b3dbc69481f31a091f063558dc887271f041c949bb853a34324dcc9b9050a0a5c68749b99a2e0a346c2410d823e043426549b7847e1892255c7891c9e388c25586e293670404164452f88d614ba4c5c6951be91d9e367812706b61d9a4c0cec50aa125f6033818e92ef070403f49718f921b4481f47cf86462fd228fc76f0a3e1cb472784a31dad07e66e68d2d03f235ba298c5310f9e1e7a302c6050aa11c46388824692d71a5c38049698b1205e24aac00b0559084e1ea895483f7084c14e81fa8427084c14f828f1a1d084e6578289196507ee150828d19a107de0fb81fb042607f460f49658c964062324c6492031258e4b180370076338a4b1ccb30072348a4adc2bf16551d463a4875112b3060c00281da92ab15ac2e2495380b23e324a4c2b504f124a65f383bd1b75249626e848492470fd422848c584ca099c4cd4877802e007406248698c9a19446f84865866a08b4720483382be43f415648299aa606840cf81971bb22fbc3618d32903f193c3268de28fd714741f7847921e51f462ac87ad07161de43a14769812a07a2257c461078112b625784ac8ec306747fd47318bce079a375c449089a0ebc06046df842a0bfc291827f003a4192361c03f02ed187e0d58fd28b9f014c11e8182806330640188c0d007230a2018c031006a32da276cd1b034233e2275c28f196112be102820104063192256c4ad04123092256cc2f040e34a221cc58f1e4d03b62f381e28013002407644358a2211b4297417d88c21e343cf817d0869054e0a98151095a12bc27584ed08721f4437545a188c2459c250879f0fd5149636a86fa8323003c005827d0a8a0642291c00f001a0bfc10a81e70a9209fa271c3bd0715126e1848640888f0864842443384f209ec00b854503250e868a78a4908e629d21c9ccd9053a32c21bfc6970e0a1b0a195c5df0ed10be61a7882880df01bc0aa89571bf60be41bf8e150a2637ec8aa832a86ff294487a8a7285f3283c87a8a1280df1e7c064806f0fda267c73c81698d12265a0a6c1010d36111a037c1550a3a02d40a682f900de285c12d898280df1a5c1f78f3f21f605a438286c3074202cc507847109a601ba17cc155143a1cc43cf414d8f3e03240aa8091143203863f6899c816b055407080b508c211c423a814d0866126c1fd8dfb07260d0409385250a261b2c192825721e2129424f82611c3a1cbc3b2878505f202242eb837e8937118440f90f51bf628a2219c0b501c211842388475029a10cc1a0879f0192049c06b81508867055405a8461093505360aa8a11148a298c87a85b72296390c27080c91df227941728f0710d102d60a680b507823d041c940b58866138c0a683fb0f3e03243f680b51375111e172905a816b049c1a0879f0192054405a87ed0f421f84130844689c710cc0a684e30f3e3d0443244e381921fb44ca443382aa053450880e10a461a5c21987050d860994492443384d228aa0a6c14d08660d0442f443382aa10cc7a0852f12ae144c51290f5147110ce0708523029a1a5c0aa879f06ae1c142198269148110ce0aa80e10a46053434b879f06ae39e4344870504d228d20a6c85f029a0cae7a0852f12ae144c8a98a70829b0384291833b0c3e0d4c09380b90d2e13840aa851d0f3e1e8406487890f1a0d5c2d0814d0c321c1407c84a5095a1c0c82c84330a06141c28584e31c2639e48a186df07520cac172905b0b9e1b02195c50710660cac4a48e888dbf0cec0aa84831e861b7c3448ebe8dbf1a5c29484e105ca0b34091805b0b1e0ec230fc1550c3e3d0450990f5143620b4507461f82aa038429186970f3e1e341ab87050c3e285a2e7c5b30b4e3a22291c1550a461d842e78f410dbe14c455790f5156a20b45494531824e1b3c745853090cb297c87a8a67105a291236fca2921ea255c50f45cf82aa148c3b0879f0f421f84432886901921f3c0938151016a1fb41fd8261156a111e09387630a261b2c19284470dbe0be42e7837f86fe1d440ed48698f9e29a2432c1550a46126e24d8a2e9053393c0648a9089370554070849b0d1228a224dc0f509351d863b0835b068229a23b0ca11069e28c2291c7611e8220a4291835b068239e453948298ec23d040aa85231cf228ec1a78a128fd7054c0a884a522451d863cf80c910521d843f68f0d068226823b0c1550f3e1d84414478d8f1203248954761a1722874398c2c7130501be3d587290f461e0c037892289431cc47d1878d094210da21ac52f0a62138c21a43c18a2614ba1abc0b901921e24414833b0e02186477a40e181220384230847115622a3c87a87ea81c302440708a6504ae26e2070c85f0ec202441a08357133901be03780e10782097c04f838710ca25723b0c155012228645168461017221a4414879f1e8228dc87a8a230f4e1d84273815090d30d2c4c54863869e118442fc8290f3e148a3eec4d90fb9215e4f088c4812f142404b45e98bd2426241ccea11d3d20de28b9056905b144c3d3476189a611c405c8760858f0d8c163481f88c211c450f47cf824e393c06486cf20a11cd605c80b713711a3e07d8e08858f032416391588a4702e42308a9b0a62139c27184a102a23b6c84544d5812a43e221ac4a508690b1e05b900882fb139c297415582aa05f485d82c6886b02e439a8434872725c487a8aac858f) (ReplayFast.packedGroup 6 0x76234fce1709090c3e2ea82491fde39a40ed430d861e0c322e4c69f0b9110ce1608432900f095c86f4805876e14aa3c6c01b004203043c648019002217412d8820900309a412b88248fff0ef41c640cb8116110c06547fd8aaa15e41ba8ecf0b35147e1a7851e8ff725cc4ea47d1805e1f42295c03b0a551fde04a8b508feb00ec518461f8406187a3b1c0210ec516862b385a0895707cc255474d84321d323eec5d915611e9615a8aae83af158c0eb46e3870a1b8a3c6cba30179025e28080968f17088c7dc409b813643223c4c5190fb9124612b84908f0b02f441c4773825e41d23b1c01f1e5d1b8e4c480bc8c430d3c81145a180760e3a2a7c1cd0236073a2a5c1c1202914fe28e851b04e114ae2b38f7d02ad1486270870e89db01141cf841f1f263ca2257c5611be512ae11b80852039128625084ab036606c45db44ab89422ec40da8d42894306740cf81a117a910c62188197033a13b2218c431034e25aa218ccf9036633fa1f4c28d19790f6e609828518210e8e2b08fd886af09ac7398180867b237c46b868311b902f619e80bd0d0a221219ec0bd012202f41c08de10d0e201205ec0bd067903e67e08a410f3d02f61d1877301f221c41ed8763017a18641ab817d0ff50d5e30c887108c20d5c34b87051dbe0cec2d08801101e3de43d284ae86af1864438846102fa200440788110d920fa205ec4610a96153c2a3853f06ae203c426845f112602f4415435788620d5c3fd845f10210d5e1ab845f10621184433834b10bd117e34b87050a490d5e230884f0d2e1c141ab879f0f1510c6230843110be02f41a7882088631b24230880107d218843fa43e98a220fa421884ab0dc61e7c251852a87b7120400d8021018621c423080f90a9614fc30684a107b61a5c36a87631952117c403886d0a220cc222fc46108be217c0be833b2189117e40085ef101d0f6e29f854b0c1a120400d8021018621c423083db08be1c2c75d8cab0172201a250c53f0a961834421884d0ff6211c05c85ef1951117e449870b0a42221a1edc86d0e161484437415389ba0f8205ec0bd0c420d8c250815287471dcc3c681550f1a1e1443888110746201c13487fc87470f6c3ff84d30ec61fd431083a30f121e7c878845e8ec702e43b1478d81f202d43fd478b895e21321edc47d07b51e1636a8529070a122c0968f2c8ee703e442488710702202c44184611bc221e47a0879f0f1a459c3b9883b06ba209a3b9c61921aa223c31088268ecb359c1008d068ec702ec3fa472f89ae3e5a340c4df13c103e607c8531111518e66b781f31b9914c61c08de0885b1a04216452190e2152c2a386450c3618e42408de889d7333c142828d09d507de82681f6893f127c4dd89b8893f0a4c4dc40f9893e03e443887fd10b611841a9885e893f138407c82eb10e2122c1c1885b106a04044f0904313f221043fe86cf093e01bc428449f8a220fa42308521024e02e43c590c7093e1e1222fc013004a008400d901681f303e419ec88507023784344887481f321c419e80f9101d116e1698e6c81f321c419e845b1126416407c8e1d01921e7c6fd83811bc221f222dc34110e20cf4298845f08b6221a19ec6cb064a144c19e8341024e0bde396872f06f61294878879f0ec60bda19ec33d09c20e0400980250042006c25788110f3e393c75287f7208613c424b868910090cf682c80f90706122c27089e1064a004c012802100361cbc3fb833d095e1eac3b98df68e5f0c943658341024e2fdc70e872f0eca0bde14282f688b721c422d845307b621aa438c8730702378434488708d87071c36146298a0613f426546278c4e14d43144bf58c0e41e25f9c69b0d461c325f7ce7d1d012efe2ab83bd03ad2e562e88f3a96f3033c6504ad1a1e2128c7574acf9f0e0ab2566cba7033e33ea562c50d081e3b52561c509084525464ae825712a12b0626c8e4a8873077421c4abd8d36132a55ac3d709091a960e0901085931514352827f05912ace71e815689c700bc271496b8356350a3aec69712d63cf437e4119835633f2084c1190212132a137c26f0eb92ac62b486570c1d2abe17d827a955b1bac063472b882a1caa2b5c56b1dd900ae0158070955715ec2cd8fe11c512aa60f58a90954b1e643124aa3834a15ec1de802f0abe1f443d685f31fc52a6e0218a9583d639020ebc03903ad2a4e0f585e2952315b47994a8f83d600fc7204a818e3a01c2508c57b142129f60208f2894d3131435d4a47a25a167a520c34f029d1f9e73c83988f171e2c39787e69463159c1c68a2f9e56055a21bc0f509b6048a1d1c3a308ba10da516c6971d4528ae27086970e0a25c435d4a298d2e3b7a188c3111d99288e05b836302a1287e7b485c2942f13741f142c582ca058416244e38ab2138a4acc57d0baa09244ac42478506395c7148535048d28460c18fe10b31282e6538b95077a3292504cd75077a2efa502c09121c128062b4860c93fb373c6b782491aa127e682c886685b30b6471949f786460cbc46749e9891a09fa445d055111523d64f489050d1223d24f4c6850d0e23da4b9c97313d222ec19f88a493d30cf41a288a693cb391c05249e18a52410202ec0ff00b9150e29c854289d341a42748a82911721e4344888a93b342945668689157927564c188a906a625d24e0c10106d116162c28f691c42))) (q (q (ReplayFast.packedGroup 6 0x190a5d1cc0b01ae31f2443c6971f862cba18cc5070a120c62253c887094d2dce23a8e6e9697138417286c102461a941664b4989ee141c2124881910221fc01346058bfe18125a3c56d0d812b461068a539ebe2ce24d6c4150461053e1b1861d029d1cce529825713591296163879f15a243c43f884a50e663ce259ec09b061928be81884ac8b4328bc2d043358862128401f83349677010c0bb47658eca2cf40fa8b3a967b2cf46924b1d850a0a5c5a24b0f961e0a3c58e4b459842082c6894b439f5234025a0c28f18a52cd659a8d6f040e313a59fcb3f1aa608d469f4b3f846608ec6b94b3d83de1d9259dc1ed1acd2ce683f81ef216526f64de8f6f03de08246844a69838a40ba225c08f03cd11262258448930f12d4534444b9d863cd422548cb9196261c458835912012cd60f881ef18d12bee57d8b3f040e2bd257dc1f103de2bea421cb35167207c44214b39966a35ac1038c4c966b082410581f318852ca601f9084963334341028d8a9197261c4654b1587de3f22588c03f03723902581cb03198a0a3c6ab4b0385320a146614af383e207cc60d4a899512148c7314ae783da080c6274ae5a096340c0f98d1c95af24fc0f98cba8b8b3da42e24ad3850a2c72558cc3103e2342a557c20b1a392a2e5458297053232f2545cce10542347a544c53b0a7a39dc0f349739f122fe249fcccb040a32b244bc0df01a63022441cfaf040a080c6414837825a0c6a3fdc58f20291f9623a846d127d146644b88831219125e28c84d9092d1ab60d881a91a350d76289883708d61f9218fc79f0869078e36a831e825f079479a81e3025e14321a8c9730ff61ab41a8835d118d1ab635688bc8ee7078c3b981e48e5b049c1a0872d06f5293602c844311cd290632390189463157c01a838a93f3191c76848e7812a0312455c8e7069a0d3c45548e793560d2c47349e98ab606bc6f949d5891611224ddc4d9073926360b1849b2071262628e8eb692db1b2471b496b80be0302179cdb105e63642443c6d10da639c47c742f385e635ba21cc88717650b3e0808439059d25064a0849e92cf0e0c05e88270c6611424a0c11303f520f60a6883c927715542e6859912372b9c3114887910e352a48cc6c10d860e4a46ec04702ed224e1328918911f0d144c64887835e33ea442c48f13d1220e48d83611129217611f885c90fb2c542498b72854b08fc15248798abe21d632585cd080617e2438c871035606a4572487195a606d4594486b83420a5238cc2150e311d8611d87608e330bf47d645578af2155c0d986ab0e31217e0dc9014854b0674152885d8afa0602427c1b320190d5e11c8ff682cf059c58c884f0d86059c58c884f007e14042468489091e13cc5a2885d1682217c5798357022e070c588833509262d1c2158403127606841478b3516720adc13e435786ae059c58c8b4516761aac0d984b3097a1b0442f8af310ba2d0428084f30ae22d1c215820b080625040b6896686af059c58c8357109e2cec01f82ad037221ac1428b3890bf04fc1ab485d82ce2c641ab857310ba12240b38b191cbe213c1e884ef06ae140427984290442178a427c16716320d5c4388b3b15ae213c0e2817110bd213e56b8b45109e217a439c7550f8a1eec299859a909f2b5c0da816716320d5c4388b3b0086087c42781711eca051473185e3036e2d1c588855316822cd43288bbf0af644b42cd487186ae04f414c8b1090d7123424784bd097e09fc880827c90bb010c10f8e6286af2cf42828503091a123c435831b063a09f415182c1056a2cd41ab8af310ba044406c8ad690bb2cf4247848d0a061414435831d04fa0a8c18d82b505822cd442e835796760de40ce81671632057c7b28b47041221c4361884d168a2c0c328857b047a0d5a438c4bf096604ec091486b891a123c13f8b3905122cf242dc1c502ed0a562bd85ce82cf0a5459d811b02cd15962ad819b0af6166a0b3cad710d62b5c0b380d31605059e56b885b02ce2d142b2865f10df0ecc7a7456595ae216c0b380d30aca2c0a42dcad710b6217e06c8af290b72b5c0d480d31606217c5a2885b0aca219e32f8f7a8acb2d1456b802d0352159439b8283052a2cec5a4886d10cd216e42d81eb10dd217e0d4802d0aca034c581873f0f361cdc141855b1fea2d240658b350af61eb412d859a82cf216c0b3884f10be08aa437c3fb082a14ac5a0486d847e444a435c0df1685219e59a81bf12d1217e24483b3077a2d0420990d28acb216c0f585651be5122e2c1848a909f122442747d1877a1f4242ec4f30295216e42e820315e604fc42d485d92a2122442e86890d0a25b242ec29516762d2c246848f0d6e2d140d5890905c609f41468b3890b70a7459e448b891a122c2b48f3090a3176431e484f87660ef41df8b411e222d0a14ac291052a2cf409e8b10909b00f4245848f0116440a424c57d1fe2211e3ea8624908707bc632476b8ed631040f88d6090832104101820b03e23422420c841185e07b4626484183e6081460f483b8406082c5964839811643e241ac9af04ae2952418c47108ea2a2a415c4891f15209e00d8021018120965248a4d0122234a410c46f08ea2a22408c1430a19111629384bb088a1432407c369216e0dba405c51d08510e4e1c9880b05320a5c659449f93720a2424f480b85260e4a0ecc5d50492) (ReplayFast.packedGroup 6 0x1944021808b0162085c6b785d10f8a35440658dcf0cd63fd42bc823909021ed42178aa48f8b08cc2bd859b0f361d42392c72517cd1f067ce84848f632f9c6e688b117ce24045f387c107660d4c6dd802f10ce373c3d8805110da2a043a347c19202121423f88670c8a10bc6e785cd0efe1ec66a88589037605e23bfc86d0faa26da0dfcbe71b9a00246968561035208141d1873f0f3606fc1d980d319421dfc6e486511fea15946e78d51019622c23bfc8b101a6328404588671b9e08140d483a301a6328439b828310da43e46a841bf97ce22c40df8725890a11fc7cd89008cff368c33f8d2c837f34b46e688b1001208140d483a30e6e0a0c242865f1b9e21b46a880d3194225a40df8da30cff04ec885438d8c8e3fca108c237046632846a881b91fb900261088dbb001231a447d83d1106908460048c6911f6084401f80e31b9a028400488fb0766084463480e31b9a21241eb8dc90ab200d41be84011ade056c04180cf1942174c6e7864d0baa15e41ab874f0f721dec3d885970cfe0e32200c03f088d038e1d984010abe1cac105875501ba0e9406787c51b86020c65080e31add084647d8c6900120ecc69685670422373406e8dc307ae372430f81ab0e7e1e6c067868b9fea32846e785d38cb63dea1d2c03513ca0e2a108cd2d006a0ecc200872b04221dfc3928c5281c70f5c5268dc913d2373a020c1791941002647d804111f631a41d28c21185e00fc00480a183d64212004c64501ba370c332865b1b92373c2ac80090e421ee46e48579007e033c650805900fe046c0ca8da30f821662004c03f019e328402c807f08fe06540dc81c3085e11046a8823f1b4600d40678ca100b215641a28b6d16d62dbc5b88111023a042c67584cb0d16329405084350f3e393c0048ff50f6a1e6c14187990eb221744db8627109e174c724400982b20df426983b507121e4c02a80e3001132960678ca1014a02040604c2f98420e9463488fb041a2cac39b873d1cae1c8c06e8dc30cb6373c0678ca1194a02841ab8c2e994b00d4629c0cf194202940418c2f8fee35ba595cd2d02ae187c0d38961832e37246d18d5116560adc74843a598d223ec46c8dc318420e9423f8b7910eb00fc02c8f9b038e01fa1d2cc2111b231a447d806b068a34b41188dcd0806082c4b084d30c8a370c2af847f019e255c2178ca10f46110c7cd87831b9e16542e6887507863f5c3df83a504aa2a92610c8d9090a370a597c1b91ffd29ee2c18a7a92a31a244a84a7b838e3aaa47dc8fb18d101066dd80410fcd29de08d8da294eb07ac30949cd9b86373433983ff139928a62b78eec939b15ac6dd46118c22177c59c44018802100c6e189cb87a236ea4dacdcf149a32824d7cb6d16e2373431c820b062e023c634490181a6328247ec0d918d1236606e8c689163037c6e1484998d220d606e8dc28b5f35442e688488b03443c469445f876611fa02bc58100ae060a1fec86b1aa10d161fe88b1068a23f422f83710dce20d222fc8fd12ce1b5446c911b194241bc06385af0c6639e43f3845f1b76272412b89ae91b302dc32290e1136a117c4e548c18886387a458c80714ea096c4cc43459b620d144588ba9120242b2458d0af1f9e27245148a7a868b22c446c8901068a2ea446049bf83d602c24d7c9af13460e244df47699252372230ec5e70ed10ff61fe89cd0c3a0dfc86d837f125a09544cc4945a1c225124e6c83511f927268708a7691fb236412b88b091d3177c2f4809903d120d65028a770ff3095c4e543fd87fa187447f88e91b9a1fe434288fc87fb187441a90e107fa221e53a825713910ff613483fc8ff3138444347df84ae27321feca79142a29dc5b585170bde3ddc6e687df0ff21a5c5978fc30ade24946dd83fd1b8523ee06c8be691d323ec2f788e88e3f1c7c1ab4b178ca22b5e2aa8a108c3b0dbc30e47d38a7a1f4a36dc5e70db524fe56b81ed127d2abe1018aae86bf0d7c77f49cf985e0a346294995932a17c42f98a5a932b29fc2fa8a5685932c5c164818e8d1f0d8434748cb858e267a30ec8cb1b61186e30e861b132924064e78c211201307e0cb8d2c8dff05b437f49b5816e02e44da41898312153a124c5d500a215f41248a4183061f543114a319e5208c2302c60508451ff632387fc936f15f44db49e98aaa29023ffc5590ffd1d8e01689e88e57100c518461f8ab6187a00ac0150ec50d4e022872a812f13ec04b426f86a609ba5cbc0a70c25161629c8584945b1c145164829832a20a24fcc57913f122ce13488b286cb0d941f148f1a1da307c4834735819e2e5a1fac735116a02ec47841df8c5a077c1fa4c8d92be389a449c257112531f6319903e93030f944c0478f89121e3c73f4c438c063ed2620ce7d0c1d30961a68343114d1a5634c869517e930861a6834f1161307e1a68c1e8fd316dc3f44c1f86923f3c45249b38d3626ca5a5c69b02022d2a165c97d0595306e34d8101200525f6265858f12f930663448ac8982718cc7074bf78c163faa37fc5390b6241ca1bbcdb106ee368a369c6ff0da61da2380c70f0e011f2617280bd09c21c1434b85290b6e1f24516848d17ee09e2608c40f08321432604c229167608b25fbc01701fa3c9a4b3c38512cd17ae2a285ea976f3a2478248b384ae22ca31ec689119d17ae2a4863c87eb0fd42f546438752)) (q (ReplayFast.packedGroup 6 0x373c0588d5100aa07ac4d74055847e06840ac85790b9a0df42aa865113f227a41dd83b50f7e1f0c2e582830f3214dc3dc875910ba060c31186910d9a1664135834900aa3c8c2f040b1807e373402d81b900fe0ecc54a80398aaa27e44f481b30f86368c3bd81170071022601980878d86010202bc3d7016100ce0198dc300ae2362040c5d104663d543a840578066370c3e08040807719fc6e140339b9a34b4102800907f600ec63482310066015c6a880871b9219440d5861f1fae1cf42e685d10e46373c6b780a5010238ba02bc033040a1584020800907f6065c25787370e7e395c2e58b9500ad021e352804080af033c4b289b51add00ee6e68d2d040a1584020800907f610546dd803b00ae372432881ab095e168439f85cb0f3614cc2fe86830b31015e696803b1b9a08142b08b6b16de16540448d51032e12bc29585a10e6e1cfc26882831cae172c4b28dcf02fe35bc11482331212407402b81c9000a021c6d1417f88a601ac5b58b6f011e2934650823d00a6173c02b817f0afe0f0c3c0879305620abc6d8849b1b21022602d81c10c5901060208be7011222c20edc23303050226004841b11f901065f388fd1b9a076c02081eb0c722ed46e785e31b76157c5f3800907f62a446e481b51252138c896838c80832f9c4588dcd03b62f9c00483fb082a36ec2af80411b9219440da892910e6138a020cdcd0082373c0af856d0cbe160c04442a986ee2572044c40f082a10645b68b7101a6328422180bd225214347448e18810f17442af87370e7a1cfc1418e570eaa172c0bf901d0dca0e3c2fd82ab0552021c04485150d9612c2020c4151b76157c1fd89650f7e1f0c1418e570ef621b42718d511b9216240dd902f042e35bc255804083b72f9c00481db11fa34b40d483fb0836107c6e18dbb077214d429541db97ce23f400483fb1b9a34b42b0820517ce00b40d484af0e7e172c4b28dcf03b6370c32985f90ba235bc0578bb483b700241fd8dcd1a5a15841028be7005a06a4257873f0b9625946e7873d0eaa1cdc72b84151b760e2c27183b31b92076c1a28f4f194212ac5da8d6e868b02bc00441db8c8a197c2fc85cd1b9d06fe1958b348163197c53d4009868a00240df83eb03b6088c8138dc90f1606e46a88195007a43740588d6f01162e5c1198ca10c8a21ac3a4879d07b2035c6e143d9a04e37242b88fd10ace36ec6e785591c022aac10ec42f08bd076e1f581db1b8600f410e80b1011619fa10ec3eb03b6370c69681eb043a029c6b783d91b9219540d585af0766174c6dd8381073e18442eb8d508c2306ac11985648baf016c2eb45658ab615ec2b287b50f6e0a0c39c8183000237ca2ebc1611c9916be0d58a7d1b760edc2e943d9843a35bc0f58b6d16e23ef46dd85af1b9e195c3d883cb07b218440ca81a70f66368c35985d68c231ec41d98fbd0ba636ea2d7cb6d16e216bc1d983cb07b2174c0d381971b4635444ad85d7821e132a2e9c46d0a5516be01e8409032a065c03f805b1aa110267b387370506395c4ac824b1aa232840e08f2483b734b401e81db210635bc2e98dcf0cb6184a0edc5af1b9206ac22985ed013e07ac10e8d6f0ba6373c32d8f7b090a32841d983d1046e02146dd8f670fea14ac39b850f1e82395c3d081db0f0e175c20445d38b5e37242ad81ab0ba60ecc1e88ff51b761edc39c8f668ba708e42d78dc90c9a06ac23f8a7d085e36ec70090ef1ecd16be3328ab487d73d941f545678cb63bba1f5cbe711622f9c69683eb1b92159c1d985af14a61d8a2d7c55b03521cfc3cd80d30d15159e696855b17ce06a4242865b1b9e28a46dd89291fea1edc39c81570a6b034c0f58b39065632821f5cd2d0ad219941f581eb0c210fae1a98dbb0ace199424283b308a606a42f6809f1fb21fd429587370a1e3d0472b87a101a61e1c65084090ba60fac6e783571ebe35ba15fc2bf09950ff677d8ca0837f00240df83450a6a0ff43618dc9036629da01cc38b007233aa1fecdcd07fa370c329803d21ba35bc31c85d10b5e0ecc3188dc90ce615543e287e503723542318cdc31b9a3ef40e38dbb0fca0ffc3378211122116be1fe8dc30f6219cc4e681c708e224d21fec03d1b9a3f446dd855f21ba35bc31c83fd07660f5c3ea8dc9194219442558aab0e9e35443dc859b0aee217a1fec03d21ba35bc6e6848508fe10bc43a8ca10b5e12ac6e4866b0e9e18c438b885f07f916be32281c7204e18b432f821700b6373c4fe85ae8a6b06fc6968535034e06ac4b0462d807a409229acdcd1a5a06fc00483450c5a14d46e187c19df619fe06b8ca08a6b0ecc102856107a20f5c6dd8dc902ae1fd4328873f0b961e6c2cd859f0a6a1a0c2fb462d9b9a34b4102862d1b8619fc33987b188da20c233fcfbd1b760ffc238852a8c5b37346968205007a121423f842f0f621f04650862d210635bc3f38de1046e36ec4a7894b07122532316c48508fe373401e8d2d085e1ec4335862d087618c43e08b7104524124096867f1b760e6441583131d2119fe6508dc91b9a34b410281570e6e0a0c4358d51202a06f433f47b18c8a08147de865f1b76373c0ab85cd0e6e1e644db8d5100b625da392c539031d06fe00481bf00862f9c3928195036a05dc6e4472580861c940f590830c711c965f387b111622f9c39283b312021f566e68dc90aaa) (ReplayFast.packedGroup 6 0x1b02413c383070a02f441390a08d9f20d450f450f8a22143c39946438c862b3a137c6cf0d2609ba178c2f11b29142628484f9084a088c211418d882626b20c5c18d031615143a048678dba320a18fc2c7063d217e2118f5f08492126133884890bb098c4cd485788e2455a424c25b121d211e2308a62906b1abc7564763807e20ca36cce611461191e2898762881b066c2064211833e08422b2c19b0ac90f0e2bc8646871b07ac1e141878aaa0e32082c105030d077e36c81de9063082c43c482185ca26ca3e4c41f1451168e2d187c8900b17944c646478c8e24ea19ac1950669147e1a7851e8a5b147429647ff95ce2ac21acc34306b1147e3b7851f0192393c27384e5209d1ace359879e8fcf133c80547dd827e21023eac51d19191f0621a8e03086a11b43d087871ee11e4e73c8a328f0339e45354763a28243da39ecb7516f6100c57f47358e6a2e32391c13512bd1c8606780dd19550d5642b83548e3f31c406e8dd68be317c42fa88ea8dcb0d3c61246d38d92456a359c0c92289188667782a11a5d0d865a38f3286ab0d5480089ee86b7237c1b089ec86b30d6c1ac43558c420d5445e46a785ca3aa2352c33f11710ce60f5833886b30d64454467781ae03745bf449b8936312406a8c008937033406d8c9088cb126c33b42bf814e1e4409d8f90857b0af415f44578836121222aca5508aa119422b8a44805f00bc3ff40e781ce09e233bcdbd17be0ef46d946318c6219da348c03f05591a2e0f88c608cff14748584677980a035c6304643801e09e221ec43d013518c606e80cf193118b628e8ebc8c3f023c74c46179642080c57c461392ce25c2308cc150926317a22aca4908aa29822fec18d031614e44aa45fb83760f5c01f90768bc709145c841e583d607922d7c65f0b5d093612685cd0769178664e81f3191d175e1de8a4709c5174e1d984848b5f160c46045938242043c7b441838002060a155c6b30d72043c75682aa8aff13e456145678ef61c522a5c16f1c8214ec7b0453589ee185a299c4f71dc5145627c8f0e89a3124c67444bd89ba285c715864289630eac7c644ab88e6208224dc49b1b6a0efc5ee449b876e0ee45f0449188d211b449c4439856a0daa206c57b0ab616647c28fd28333066421c440997921b4a0ccc199033606945d341af8ab606bc81b87628333349c5f081991a9510061d483ad08fd0ff65ae803a87d719dc35343d9823a042c26543c39e2e124412f890e877700548b481e8811b0504046803a83af1dec0eb405580aa2f7c06b8b90876b15f4520439b808602bc72042738186017c139438f897a140c37d426f81f609ba1bbc4b5096e164c79b4345812a25aa158c2b1170a033c5c842b181a6036460242af81b23192155c07f09c2017202fc05f01850aa65ad8493162508ce72b8958842321b411f8e74837f06fc5d381b51a4d06fe0d581a917c105fe56681a9032e2eca044cab3011105d63ce875881c715e42be8d4a814b15847ea83a2811315844b2408787660e6a02ac0df01a63262020c57d108e3fba01dc1410266143201cc51d12bd00ce28e8316801300ec6e180871b92015401c80330082002446c865507f6107c3c58dbb032a06e42ac83b71aa202c42bd8d6f0b3608443da87b705061de40c180010715021e043805580662b4469680891b9206ac01d8dc3006600241fd8054811334b40198039011207ac3ee40898012010401980390076370c0528d6f11b202246a88197083e36ec0ab8737048e0ff2052c03b1b8600cc7af88d88113160c2a540398066010401c81eb16522b4201cc03b1b86373c32780330082002401c80871b9202246b785d511b2107c3c58dbb032a06e41db85590f8a3542044c0390066100402040398076370c019800907f634b401c8dc90356015606e8c69083e20146dd40399a5a00ec6e1867f0076370c6e78033008200241fd80391aa2065c06e8c69083e3d7c6dd8d6f0a560ecc20440398072010201dc0330012106c6348b79006600ec0f58009083606fa01dc03300760104004841b18d2104c6dd803507f601546e7865b00ae37242ac80891ade020c05283a50e420ecc38b8b2f1aa221ac7a78ca08113010402a8dcf0066002420d817f18d10156019803b0ae2010401f8009083631a42098dbb006a105c20683fb16da2dc402a8d6f043205d40e182a9061a3b1c5bc405581061c7c052403b8066002420d820d18d2104c6dd803500820fec595873d0e46314a01cc1c112d100ce02a8dc311b201546e18dcd011237242aa86510066010400483fb00722cbc6a881a10af608cc06b8081194235bc10b8ec28073002401c81eb0a3a26ba01ccdcd1b9e173402a80891b8637243288041006600241fd803b13d21efc3cc80391aa206844db845d13f100e602c8dcf007e0fec0dc807f076600e41438dba80ab37340448dc90aaa1944019804100120fec02a8c690416038c6e78b2f1aa206842bd80811ade05fe5268b7881c7373400480410066022402a8c6901c6082c6e4865107f617342bc89e90f7e0a0c72b879902fe35440d0823f10d625644db8183194235bc217804f11cd05fe01f805b037201fa071c04101c6272a02acdcd1b920fec20c841500aa05fc119c1eb176a18e20bfc5550ca20fec5978d51034215ec0408d6f0163085c5da40559b7637346e48b6b16de))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c19087cf1cda39e451d472d8e5a3c724fec4e113d304f409149cf952610aa074c0e9004d273673c88f493971c1437349b98ada250400d49b58ae2183a4d9c9b3041207bc6b849b39b5a07cc6b149af906610aa4d6c5710f8d194e21384250ae20fc430745b5896612342da46398c721944329498f98aa0a3c60e498d94ce1a2452f49859a0e07c4615498189b21e3a225c4e10b02206c77b41eb83d6112a4bbc1eb15111f1e0f587c685bf07ac16f40f983d603e243cc1eb10f123ae0f58f728f631ec447546ff8dfe23aa284c50911d5145628a88ea831b063447546d98db223aa4b8c1eb1dd10d860f583608a8707ac2a14013802623aa2a5c1eb0a95187e0f5861e92d707ac810496783d640b23e9c1eb0fa500ce0f5803287770eec47541df83be23aa34ac69511d520ce41988ea92cb07ac620496183d639924aecc0911d5256e0f58a68889307ac224471383d61c4a097c1eb025d25660f58b108ee707ac3b9495583d63a024a8c1eb212d253e0f58bee903b2074475494d83d644624a5c1eb1cb10cae0f5832a928f07ac562494183d63cca398c1eb0e6103b60f580ec8fd71fac475493b83d63cd2346c1eb0d1924a68b488ea924f4364475491183d63892484c1eb1f551ef60f587bc920707ac84148fd83d6419247dc1eb204d23b60f5902e91cf07ac81e47ef8fde23aa468c1eb1d8522ae0f58e2e914f07ac7d3489f83d63b1a448c1eb176922360f58e3e911707ac71c488983d63832301c60311d5088611088ea8447088c475416b82d623aa440c1eb1cc5089611288ea843f087c4754217842e23aa057c0af11d502ae05588ea8437086c4754219843223aa10ac21511d5029e05388ea82df07ac0b741e183d60782300c60111d5182630488ea8c2b07ac30a41e783d6079a118c23111d508ae11588ea8c17182c475416d82da23aa303c60711d5089e11388ea8c1f07ac307431783d60c5a43fce0714450d261a48f7e8c6b29fc73c86348b6b16d441186c090f7059c0f781ed1641218611d8aa290ab251444f850f128e385449346ab9b421aac6e2484b83de08246c04611909618440f88cc709263592425c20711cd0b2e25a84c7098a0b2a119c283046504de0a3813683c7080c0f148458bca1542421c69b057f1f6c166401380260afa316c0130c590dde0098376907f004c7cf483d80262eda41dc0131301181600986048d2b004c34a483380262fda413c013223d208e0098e8e900b004c40244a78026129a2e4c0130b9120760098bf48ebb004c3ae4819802628aa40bc013145920560098ed29027004c749480d802641aa078c01301e11f6e00987da8b6b004c2da4809802638b2401c0131d2d20060098e888fe7004c728479180261e421f2c01307c91b5e00986d68aa3004c2a840278026009a3f4c1ef20cd0b7e2a0910685ab0b5416f89ea8f1b0a4c14b8d248b870ecc2e1477186b242d4470472d97921a5c38746e38dc62c7c1468b4e8dc70a5c569465f83e22bc22c0c4e10d81151e58185810a8d17ce09e8a8a8be3059c0f88afe8b030a641478fb08a8f07c41ed45319156160228fcaf504062c6a22dccad03e230321a5c5f10695102e205845b051e362a22dc299081733541428cde87d320ec577434b920617cc47641e3840a273a0a6c4eb028a2c7458c8aaf051a308a00fc20b186500668308c468023004443086891cf22152008c53100220064342868910122b0440140118032007c19083e902be059422d915f09d60b44008814d06760d2c40e816302ca04b40f1414d9cda0dec42287711cf623ea008c15f02ca102c0a6801088170d3c344887e829b147c1bd82d109d500463428011111a0b4c0a640198816212c298880d0a8e457c00c4547825a058c0b2833b069e078c448440b8816203200cc01f06420fa40af816510f600642754531827a007e0af8165128100661688e6c8023008c008801f003239b473c888088b71cb416883251372114609e84ea88170d041f48091111220f407d88fc829b053441f43e990b2095c41143858daa446a1c1c28f07d10e060b1815f08163db44754229845226f4475432786660c9c42543378a723e62117c4f71f0508b600981631ea503e67d38e410086006a05ec33711d5004e2988013111500961a4845a80430edc5f6401b908608b447540138026259c40040138026209c3c640138036004c371401b8f1a0b9c2dc86bc802702f427083810042004c3c687e90a8e006c293904303260094419801b002601fc22980bd070a0e0c01080c108a2186432f87af1026205c3f9881901f220520fbc22f03ee23aa1a6c34d114e263c1a78982869b0d341a5901a869b23441a688c68d4b0d0435249018a3e0d3c1bd48eb92a239e447548fd85a61f3a396c513064a1cb247dc155086a1cca475c95d04ae253a31cc8eb0ca507f610481f31ad21aac6ae41f98c7207bc1048d8283eb07e40fa8d3903fa342a0fac1f5041e360a40fc81f1bde19546f446539bbe193c3298dea91d7193432a8de490af215c06780d718b1215e64980dd1805115642b845491cf07bc6078493188d23661f8842891633a6c39a4879945e26f23d8cc4304611a3e272868e89571ec42558a9d08d22a9a43ac689130921ce10e86248e6b1cd406980d91815145605787ef0c12145234cd0cb18322ada2d4c5a90d32) (q (ReplayFast.packedGroup 6 0x224a225c3711dd510ce2a0815f0a9a18544de443184ae269a214c16703de07cc5b2409d81520272206c069004d007e43b801e88030c4c36d43b187622cb41048b20876308041028b6486ef2f9c36e8bfc86d724ec45586ea86b302ac0b5823085eb035c5c742e985d208141048ba685d32eb41008be28583254410c401f811601840134007803e225c00342778f5a1d243cd857b0ab20ef4131859a844b2a8c61e4221989e07cc641401f912e19da00cc1f3003e00646228c4b10c22e0210dc5831089076e0e18a8e839b286450a8091118d062e34d8580831324ec214411f9c7612ba081c451093d005e00b8377023e0bd430386010442040c05e813d039a06240c541cd85ce112a0c4c0111006129c32c87030cf620040c4827a83170c04384837a82330b9c2c04103817a005c1bb811f05ea181c30082210022073433386590232200c381867b04f639e408182b70fc5040e17a811f002e0044303860110061c0c33d827b1002141c7e48e791e360b3c44286090442040c44e85910d0211540e088f4823307343848377023e04640c582b70895046618082f5039a199c00b8377044a04646ea80dd18d9046618082f50022073438486950d52199c00b8377023e1824322821b0442089408c858105ca39e470d82790c42003c88e80310582156c0ed827706d50b0606e8c2684ef10341ac4119834204620e6c22104360bd4304811f002e181c00884a706ee073424a83b10be60adc13b8e7910aa2cfc83841cd84f6386c33c81cd05d22a2a0e6c4e10d75005e08f82f50c0e180400882fb110a10042948803039a1e9415a89490cf6039c00b82c105d21c1463e84e10f090b0608f822105f610cc1bb854e839b047c17d843306ee08840e6811f08620b040c54439925e1a1449844319cf20ddc11084308803047c17d836e86ef047c1bb8401099a0bec21c44cd85ea198c11283770cca1c7c05e830084ef0adc13b83011051100611082f50cc617ca1d8cf1b04f62a2c15a830106f50dde17a86630cae047c30386010442004440184a706e61bec33d8f1b0f4a2a2a1b9c8030a490dae3a286670cb2355406e8c3a83b7156c3da87b705061ce40ab8fd31be630dc62380010af6076a08fc13d023d0d662ad8df30e7e1e6c2cc859f0af60edc61b433f80ce3e52167c705094d047e11082f500220cfc1ac8e87103a181c3008803104e14a42758609017a0dac16782bb0572047c73c8373071e10047b4867086e7198c3f142cf8a52004425387030cce140c2838fc9021a047c1d482ce86d70da41a8836a86b31c241a5433f84420bd430380bd09d6004419f88270e0a129c40b861306d20ae41bb433f86de0dac180c34d0ee20d6419f81c111710bd61d880bd06021c3c17a82e506d10bd618083b105ea0b9438742f5844204f417a836b017a0d421b5c7df09990c06110882105eb02f409e83b1043608844428723060204d417a82b50f4a0dac1b985450cf219ec84387d50df50bd62f683210e2a0dec11a87d90ff2201c4c182f50c8d201e34290ba8ff3201c4cc4647933e191c4ce430184420ec409e80bd0e460b94442830104f619ec843851d12be17ac782836b06a20dea391c0bd07621c3c385813502860b9439147e3823621d2391c27b0fc6421a38acd0b05423332218c1cd08621fe21d8c13d0e4602f438a89c3110a1c2c34b85290b0213842b48135028639fc3f181010f9e27845a58f6907961bc41d847e3910a0da413d8eb90da2257a391c13d044213aa1d8c51d0d2e14a43e789e10fc61c8c1d849c3844217ca38ac2210e1e17ca01ac03513ca1c524cac9d904b313a412c907113861a244e9497d8a4e43aa4bdce871065228620b8df886030c047a64875839e21d244ec89d19720a6468c489d85420a5c66e462186aa0db43104401802214a440186fb071e0434200880090eb1ebc3fc48478d6e1c3a410c13d06951fe61c181c112621a24495438391421a2444e434b87060d2c68a47df85420a3c68844cd99a60a3465a43a1836a1ab21bdcd33054233d21a5c2a119ad0c161a5830507410d2e236846f110d0c161a58305224e11d452b4305860a211a1a5c88714aa449c182c47508c6298217bc9950696070617b81c1099a0d0419083051cda0b741bd86cf84ae274a1bdc6cf06f60bdc4e590ba860b0bdc18246cf85ee1b3c3b7c25713ad1b3e26682eb06de0dec17b83211d3a1d9c13682571042274a1bdc6cf05ef0704266812706820c84365851305ed09be1b4875c83830704137897a8593198c38541c183821334175836f0ede272c403427f910a138413f837b121507063b787cf05ca040434d84e1099a0d041758821059a221402d81c112fa0b245a98e4505b63f9458341c182021dbc172869b059a1f3c27081c110351f3e172810113f91dbe3fc86850fbd1d6e01f8b4711011b3e137913a899b133413080bc899b42f473c84a384ae21d21bdc5810a7a1b3a159ce7d0ade1852137ca1f0f9e0c8450b90e504de098405e82d301f60d1c00886e91cda0dec26684a30ede1d6c159826d1cf2205c51b4a1f8f9e285c13080bd05a60d1c1908e6d04d239e451a47cf85a603ec1a387ce942f0b4c07d83470f9e098405e8793947a1a243c9426f84c202f41698321142e09bc48091611479285e13080bd142e28fc7188aca942f098405e82d301f6) (ReplayFast.packedGroup 6 0x263489c8a7282cf43d40a185130c6a2dcc0b4414d82860524344913c829300a4033414394f2237c09e8143150e0524527816713da053403780bd14b640d450d41679e960074538846d21ea296a0a6d0cd04be24c20a4ca8714f205162388fc111961e7a0a1c70511be29e400c80bd143639e453886b31bf504e65ea81ab1749039e7ed81ce80cf0b940c5401d890e139c3474017817a005c13d82790a9200740f480e6805300a435b8034805304f40338029043e13aa033c13f005204e40c2871300ce151c105840b0cc61d3209cc029002204e416485690cc61f4c2a18529108e0ce453a86e3025a147441d4139895a04e40148166827300a40a181e307d21adc0a4813906721c2436a81ec82870534014c029006b39e401a40e7827e08aa01ac9cd038213a2014c0290a521c1401a80bd002e04f444286b70d6a039c361814281cf1f3c073812282871adc09e8143158204fc35a8fc5021620d48a48485047504d61108286806b00a4382801880530b2401482ff017a1c2438586b70b5a16e40b781b6805300a435b8708805304d416480291c36051425687090d861f3a014c30106de04d416487090d6a1abc56082150e16191432e85b70b7204fc25681771cbe002c8078029053200d462b80831abd00a66798cc1182e33c46768cc9047e00a210ac1b706c23ecc63781f3188904d638486b7026a100410a8885044a17a440841b7895a05140db8ae484a70cfc265423b89562272112c36f06022c9414b8b52844316f472f421f843e1b0c0338221044a03645cd4225843e019c361828501b22e62110c299043e019c361828f01b22f1a0dbc299127d019e03383da82bb147433d403599b6369c6d28c57080600d2017c88302ba0884641802f0412321463488d10e32302c6388a9304a608ec1208c77110214f42b686df190231541428c5d03b606dc1128b8c82bb082c10381f11b9a360c0ae80470a461baa0aec20b040e37340f88d83110214f436f8d9b050a36ac0ed80d917f900be44182211906192c2e6820918d22a4c63b855d06fa094c0ca823b110214f42b686df190231542bc815d050a19d462e87970a6e070c3438777005e2e3211dc0470475094e54a894d0477148c4c7423582820c5a018c08f11161cc401d4019827a006401882350fba0bfc19c4235827e059e0f18b45051e41741058cba80cf0a641478c50803300c419c812d027e04f40a1801905fe0c1c033864702ce07b6294891082cf1c2c4c74067806204fc09e81430032019c22382f680cf0ce4018813f027a2a4c00c82ff05fa102c0ed854b081606540e281b700ce03645d04067851e365c6cc8d411b262f2c11d827680330ce4549806700322bcc0f98b4118ea0bec14c8c6f0ed608d40ed8b8b02ce30e40cf827718fe06160e2894a82cf0adc0db85a28033019c5498c4d181e0a3c14c8c3f0ed60bec0ed81671296168c15b801882cf07140db801880cf07c4105818480630ce4018812d027e04f40a1874d136a15c44d6806703da39f432381f102cd07b6294870b1699019e19c812d05f61cb438585f1169a2592018ca7507f60ce4096813f027a050c129828b00ce253c4b285530ade42241468303114204f409f8031040607b41508c0e806304fc09e8031130a03746068c29185a124c1db838b0caa1d5455f8a6d0d0a1eec12e859e851b2d0c146828f08b50a2e19c813f027a0bfc1458b0f0406191a145c339027a04b409f8143060e2444129c3390a52147c38582ff051506160c2813d199506165498d790ac60a641478d611ab2076c5e182531296168c6c082a3056e2efc69e87770af60694141818484a706540e281b71b0234f41de857b04ee138c129859a8f4b025404584ac80cf059c0f681f115dd01960338065157a426a3c2c15f02c608a23bcc41b14e91d6e0dc901e8e77010c4b84723927211b449a435b86b62a1a107cb6d1662083c5bd471f91be2a0c0488a788e2b233c0488a428d17200c37d42d7865a1a2a16ac2d505b60b74169891e85ab0b5449782d71239132626489e88dd7366c1478cf68db71a2446b44e38f6e1de405184e28d2b37143e88db68d170ccc8a346178c2e293c1948a0e8c2f0cbc1918a248c27184c10386168d0313342f285d9045119ee057842a8cef0164013465f8aaa15ec04046158912059c214839f0c2906ee0dd88ec814f029c01342678cbe09941338a6c8cbf24ac13489428c8f2bb41478af68c43059c30ac1f103de2be2309c6130c2d147e28f81ed0cbd184e1008aee893f0e4c072849e8c031a2c6b345f383de059a210c965084229d225fc0ad0152009a223c93b088e273a247c53b128110363f2888708de24f20d1cda1034635320f0c4bf0976123c206409992760c3404c40ed8bbe15c430a4099927603b404c81e08b6b007400789be8b472a540b7800f0e7516662cc8b38888f2584006844689cb252c453866a86c70d8c272459983f23d9459a44e5858e1e7c7d284e709ca21fa297c08f03c90586288852e803f058400f459183422c5a2adc0110b69153e0ed875a8597130416542c5858a210a2a2c865044d13367df8228880319ec200421b82c6086a0efc60103bd08564bb8214895b210411542279eda089a253c0110fad02060f98080892b06843e244558022168a009c0ab00250aae0e482aa846312b411844518dba))) (q (ReplayFast.packedGroup 6 0x98c130888714c605f446d40cb802e36fc06e8c6501ae327406f8efb17c501fe377870a80bf14ac6db4041802e163406588c103ed00f600b8041007a36fc0a6861901be09845f188fb0cda0c12020c017007a36fc02080dd18c9010600b814d042e35ac11c85d5007a36fc327807f0c3201045f1805f1b8a19b42bc810f038606e46d08d4d04661d443a987b50f3a213c70082dd08ba167a087c0af0819017e361814c8083005c13d803d802e00f45f180d3193a01040878d4c8083005c01e8be301b231940698c9d029a08fc020873b05020fec55486948083005c01e8be310da1d0c7338121029a03646328619042e35ac0ec82eb033a01041088645036e07144e0813b015e1a7a020c017007a2f8c0698c9d033a21b43a18e67029a036463282171ad6076417585d5047e048403f826904920104370842f06da022c02f82e1027602bc70b847e833b005c01e8be310da1d0c733814d01b2319410b8d6b03b201fc6d6819d04d20d0c124419d802e00f45f1886d1b5a37340bd8619029a036463282170e86399c6b581d905d6048411f80d3193a022c02182110c8a06dc0e28da1054e25d41628bf321521c32090c017007a2f8c0908d4d047e034c64e80d918ca01fc0a6890f206609a46b585d5008210bc0634121802e053401e8be301b2319402180d3193a3b2c0bc410f802e20e426a801a807b005c0a6815f021e006c0908e450079048600b810f1ad6053401f807f193a02140908d4d037241dc2fd83b307a237146db85591fea1ed472b895906ad048600b8c9d1ad6175403f814d0afa173c3888749071a23ec3cd81c31b8a155c6d0410f802e0534087821718ca1fdc0678c9c821f005c0a688fb1b8a15e408781c3037236846a68121193a155c3da82830ec20a946d68d8f0612227a090c86b0e921e6c2ab410f951e053203fc017032a05340cf807f17c606d41378dc5042e257203fc14d033e06548198017033a36840908195021e2d945b38d6b00fe37140d087fb1a9901fe00b819d1b42045c6738121032a05340cf8043021e01fc64e8b6516ce15b447685930556092c10985c50e9e36dc1d981d6833b005c0ca81b3036206746e28be3202235320cfc01700fe32740678c6480ff005c0ca807f033e2f8a03fc017032a053402c803f00fe0a146e283d7002e05340ca822d050a371413b8d6b047218641454285802e06cc142428b832a231459d866c845b053400b8195007e016403f84df16ca2d9c00d822d01fa1fec6a681a10d863712142c11b1b4100c601d831300610a0620a804512e109ee06f8dbe829b005c0f3813b029a339a13bc8ed042d09be00b81b5035237144768d28833f005c0cf81b51a9a25a46e2425d802e09747db420d802e083212ec201040e30aa11dc017091a21ec0b185df0aa108d60088550841f12443918471127907e600b85e082cf005c55481671b7a010c09d8017152a339414c8d9f0386037c5f04167802e2aa47b28dc503e635a4047804311fa2d845b189bf0a3a04b44a386d50802363409d828f19c9051e00b81f8827f079c0a08017027e079c107822916460ec40c887090d1a005c096808f02ce0c24488814703f5083e00b88788323005c0f38191011e222449d820f0076005c5be41f5811e0c5a09fc017027e079c114823b112219b20f3c017046104fe00b813f0461064600b81f4827f04ec00b839305ce005c0fd823b046a16d4114813f0aea1e141c9808f03ce0b3c690861f137e411403381910f5e0e0c4998347069e248211ac0170469079e15a8309050215240f3423b8b7223b40a4c0170452023c0a442358452023c0fe4139874204e2115cbd717a2100c5c1403d807a022c33b403583861a4200bc017006908964348def0c9637b20e3c51d088d05c6023885a827f10540228902827b0cb41998a70817b177c307402587260094545401981861cd200bc025038e005c05e813d02e208ac45381db030a006427288b10ce504f609e8235002e02f401282ff027e1ffa00bc0250dce0ce41128017027a089411ac025069508961158113044908ae270802512161af436184c8844b009437381c70c861384008822b0d7615b413782248457009437381c70c861a5c112c35506da00946ca828f19e9071e270802505ce04f435e84b90246071c545402180422fac6e883bd1ba900860108be9077e374a010c3b9004108860b18432843f070c4b54215811e00ca0fecb23076200ca0f6c6690905064e11489b90325078e0f78bc2838307bc66541b79b8a19346e5419383fa1fa4355418b8a3a217a0bbc72512cd059e36a8730829b0a7c1508d2882930ec45918234823307a43208f7481ef1d040c940298ba21252012c0f7006a0704459811900521c1403381c1004a1a24483402583820c8434488ff004a230a0a1c68911fd04660e088b30382046473c88f682331c1401480671cf2070419088f90da622fa07bc03501ee050c344878081ef050c01480f70e0a1a5c3448e790232099a07bc0f70286052473c85130fce1b6c34489e71e9229ca07bc0f7028639e436d40f78286144c0a68e3102ce05dc382863508ea2dcc1e087a10f0e1f8434484750642264c2f7915d01ee028c73c80bd142505de3448e7914e605be399846d0039059e0a18e3121ea059c382816f143a3d2c509416f8a3a004409688150d12) (q (ReplayFast.packedGroup 6 0x5c6b6419d802e359a0ccc0171a75065e00b8d688307005c5dd417f802e2f320bec01718d105ee00b8dc282af005c6e4414d802e2f9a09bc0171941048600b8598821f0ccc14c810f0079047e00b89b50e9a176c2ee8afb0c421432065c017019600f40f98cc6821f005c0f98d5c81cf08240f140cb8412070205fc0170416318a05dca091af902961f990aa8137005c113841b0451022600b91290fdd02162bd8e3b0e2e060c72a4053802e2b4200fc013003e0ee40f78bc4803f07bc6bd401383de35fa000c01700020024009865d037e014a009c017007a1b8400980850002007c004813f0c8a02242b0809b193e2e442e681a91fb21cdc3cc80a50c4601542bc86691935029612b84388137005c000809b01a62f9204dc01700260214000801f0012026c0df82450119026e00b866900a9022600b80ca8013005c004401f802e1c1400440018026000402d8ffd0111000600b801f000202146a88cfb191606ac6a5866901ae352200fc0170002004c00f8d5120262e7c5d484cc803f005c000808500261c140298089003e322a044c01720262e7c86a84cc803f005c04682450482353c6d79013173e0d9c2664001810a004c3708645007a022409f801f0e0a014c04d8001047a023648a891701222252000c017193e17342be8041047e0002029c0170e0a08c409f8085002614a431586330dde02bc4a28053160a0232029c3f50122225405d889a803f005c0bd808500261b84322803d1942014c00f823d0c662454489817d1129026e00b8c87003e34aa044c089013619a40428017032e321c06b8d248137005c60f4089802e06840cb8d26810b005c02f80130f4a2d440428969037d017e02f8633018d017e00b8229013602240bd87a5046214a43708645007a2d44063909d085e0ebc79f804f00822da45f280df017e017a04dc6d50c39022600b87a5046204fc1148013007a2d4426a80170136353c2e68cfb1aa214a4370864501122ecc12180a51a8a0fec3788017166e037c6a480bf887a00ea04dc0170c663f744a98d511766198406f8d48808317340204089802e02143228d511a9e33ec5d985cd0746029439b87990c4e188c07184590cd23522042c01702fd017e00b8dc10b9a017a02bc5cd0afa17e488b86228003188c000811f0f99014e00b8dcf1942354400fc0530499004e00b81e70a52004c114813f003e1a0436a8359015e04b404d882b00ae09c41cc85b1010a198401d807d0976394a042c0170109015e00b81e70452007c3408013027e02bc04d86d50a52015c042cb6d0075015e00b801f0d02004c0f3813f0f0a08a4057809b0cba15d4294812d0c5e18ac0a08812803f005c0f380130452015c05f866d027e023c3c281950dc2191401e8359015e026c23f83b3003e02141e880890197321c0698ba68113005c0448c9b01a62f82044c0170ac217342bc81870f6a1edc3cc87390c463f642f14085802e0ecc3c2803d0aea1cbc00b85cd0dc2022412280851a4e15e448d81868113005c0448c86817f254c0734089802e326c64b87fd0d121fd2042c0170dc2091404281571b6a41c41e14085802e09142e685290dc21cdc39f87990f36188c0c3857716c2200401d401f802e06546e38d2b003e254c03b83d1193e009c6dc849f02ae06f439b8d4f05060a5200fc017039e2f9400f80d3193d015e00b81e7027e08a43c28013032a14a401e85bb101a015c057809b0ad602145b48dc11a5636e409b83ff09a21682042c01703ce16ec09f80af0ad6004c114809b0f0a20340ca85290c8a00f4042808916b600ea044c01707fe0ff2042c0170b9a02145908d251a46157409b86491966159c3e14085802e15842fc87c31c7612bc0ab896316b604da02bc01703da0d4c23f8d2d1b9e36ec1fd80888027005c02b90fb182618cc0f387850452023c04280bf21c6004c78e8bc9096e1314350869d089e428449185510cd213d418c8df51d063c4a009c01703ce015c04282290f0a43ec609863300261314350869d0de6248c2a885b103fd004e04780bf0c6614a42928013089e42843348501021a074a009c633011e02fc292830921c614a425a84c709760ebc12981cf0cd20dac00940bf8c6607a42f485e71246113426283af0df6046433481cf03a60ae48514085802e08a404790fb0c6614a430f808503d217a42f38923097600ea042c01704521e1408d81df0daa438c31986ff10061c0c184810280af005c0f3808b00ae1e14114808516a2438c26a86c5039e077c29485a50b62200c2a8848d213a0ebc0864085802e08a40f3808b0c6618742f48efb10722ab40e78669101e102202fc01717be37043bf8d4880af005c0f38057113e08a202bc08b0c661b5483789bf025a14b2020c23f076900f600b8041193a033c632805f015e005c0208c9d019e31940a6805f042e35ac04282370196034c5f1803d1b96015c6e28dcd0cc22d945b38481090a3f44217843f076636dc2ac810f1a9a014c43587470e4e02fc08d81a30af6091c3da8a050b39043e2c6875b17e60f6202fc017007a372c0658dcd0cc20944130885c8083005c01e8dcb0196373433084431ef6120c1fd83b3021e34a41148231008216bc52688d1082a066402f410f802e032c01e8dcb021e29344688be3042e0aba087c017007a372c0658dcd0cc23dec221801b015e) (ReplayFast.packedGroup 6 0x9aa081c05f0cce00f433081df0156040c0f4c20b03ad040e333803d017e0ef406c81030529077e01e80bf0aaa19141d98103033a15ec2cd87b50f6e0a0c3ca81c104a21eb20e0c28b03ae20c4129419d837a0364157408b8aaa125202fc01700aa084c022808b00be057c0ce8e6109de3d6c26b887706c9067600b82131eca00f432283fb00a6085c0aa80df03be07a432f819c82ab06f40f1865f0305017e02a8213011619140e781550cda08a402f81c1115602ba0e0c1cf0426055411485e500aa005c0228971038206fc10784bd0e11070606f81df03d207042bd81ae8427084c06f80d903b1084e0df80dd03ad06be0d7819b8d521c2204cc099060d046608c801a806f199c385402d83360aa40168037010a1d5c09d82130ca2164413582dd023608c2154c57b03363e020aac133027605040aa86630ad2401c15484210ad2198c16442a98cc612241cf82a904cd116e772870e82ab055409d878b023600920aac15508b6117402a83e31c5612c222ec667105e0504099841b0cce3bc43c7839e88b7055426e84d7073e005c333843c88af200c411870c82ab02ac3e4815508ae005a018c03103f50a36401870882ab0a340aa426f84a609bc1de824c84f706f413d83bd053111661b4835106ad005e1ef8017015511561de80aa889b0b1411483b1122110e627089c1099510c636188dd0245107672980aa8803079c849822680ef01dc05543a7865e00221c1c3a701550c4e0298608859302bc73f413f8fd6031a097c6090e0d014e02984f90a0a13fc285841d083e17fc549812f044d040e54981e680a72a4c09f841d05920e0c02984390f79014e0298313027e0b241c1870508020b9c0814053883a2a4c029441d952604fc0f34313827e2234189841303cd0c4e446813f06260b2616481e707761072202c4dd13750c4e09f8535111a089c3de831303f6044c08143c18cc6014a09fca93083e04fa1bcc3df01550b463878319005e1d34106426d8d62208c2b983c080fb01f4055417387de3c640554161837e2fac176817282ab0d843338016829f074c088802481570554055843102c102ae055814f01f202442024161934a095c0b0414f82c2053c12b89aa829f053c0aace7911c61a24472414f889a02ac0a7816105a60de416881550a261a2470a8a2082ab1b840aa8a250ece09b460d89f2889b0584055814f0c2e2402218c26902c1053e0a7816082ab0554202c43102c10b6e419853282c3058416d80f910490b6e525825b1321058652888d30156293c4c885310949053e0b08689015605846fd879f1c9e03240aa8405154227cc16d814e82c339e454c816122c227c20b0c155152e1b8416d84a882ab1a14055844d11c9053e05588e5153e26a40a7879f02c2055216dc0ab05b623944d4831f02ab055454642db85ca1a6c344845505b639e42c085b9126d115673c832f0d1224044714405a0a61014472444d86c626a2225cba921c61c3a055c44b1491029e05580a68897095c4d144478e16002221ec70f00110b2e25d82ca851b198c332828c88070a2c20181d688731b543848190854304b484f41eb83ce07ac114422d854208b2219c29d062910a628e814a881b03640be428d851a05341dc817a81d31e440744315848e0a7c65e40f986fe0c5427087050d2e004440c86bb102e18cc2d6865701f21d7218ac4e10e0a1a5c35f43098276079a07cc455061208a407c8314856f04b415b440b865e3b9a204c91d04ae24320eec0ff03b90ffe294838f0df639f440143fd853e3c2a1face1f09590646029819087e72b240aa890487d3023c0f2c48f03c9005e00b846487b7005c33f41fd802e07f20c9c0170325088600b822087af005c31043c3802e1e121e0c017093d0eee00b86128763005c1d843a1802e18021c9c0170c290e3600b8afa8717005c2144377802e0dda174c01705d10e1600b844a8707005c7b64381802e1fba1b6c01710f50dae00b89b886cf005c3084361802e1da21acc017106d0d5e00b89b286a7005c1c240f9802e03e21a7c0170f190d2e00b8380868f005c4754343802e1ec219fc01721290ce600b8514831b005c0c6432d802e1b62190c0170c610ac600b82b0863b005c31640e3802e038a02ac01700a90c6e00b83ba8553005c1544319802e2cd218ac01712b90c1e00b8772860b005c2a242f3802e0bca00dc01700350c0e00b89188603005c3b241fb802e07ea17fc01722350bf600b90a685f7005c6f342f7802e4442167c01709390b2600b9028858b005c5914227802e089a00ac01700290ae600b87f2856f005c36b42af802e30d2155c01719f50a9e00b8af8854b005c6314299802e352a14bc0171a4d0a5600b8c5e851f005c64b428d802e36ea145c01717b90a1600b8d648503005c6da427b802e351a13bc017193109be00b8db884a7005c5f2424d802e371a125c01718cd092600b8d4e848f005c6964245802e34aa120c017174d08a600b8228847b005c5af4237802e2d72118c01719b108b600b8cea8427005c5ce4211802e2b720ffc01715bd052e00b814a83ef005c18d41ed802e2d620f4c0171b79078e00b8be083bf005c6a441d9802e31820ebc0171709070600b8d24837f005c5ef41bd802e2eca0dbc017197d06c600b8d9c8357005c64d41a9802e321a0d1c0170639068600b8314833f)))) (q (q (ReplayFast.packedGroup 6 0xb94270830280f301e4039851d0335088607a82208493134c1c483c50b2a019a0d9c1b3047708ec73c8a370122232211dc6890e2906ce270823b07f608b408082e5048a1a6c09d80eb04923c2c2c081c10366063c21884008493040417284370492128c51c422d849208b44ef8249045a1a2473c89dc84770924116823b1176040417284370c7a232211dc24b049208ec05a82690fd60352125c249045a276c513810105ca1a2421b8732849339e450986891435091627086a68483182406a423d834e132a11dc2d7000108ce2798505029508b685e832f0459021e0578086845b39e4116423181f20352116c2d3045a28e43c9888f1cd908b63c9826901aa08b44648091120228dc07c8a3a845b0a8c3c984cf1cda3d5c1aa80f90d062332082c0731e020412110c51b029508561c1844e805712240154211833e0e0c055420f858619e413e420b9ff210e20fec96103f9081e50583788117194404540998a520262011c02304d905f6433817c8293052411b400589ee0012102c23b0761039e0738000814b1474052412b8be608da04ec12b013903b602280ec84070ecc241420187660e5a0ffc3b3073907e61d9839883eb0ecc2e340ab87c602aa0f9c3dd015507c623b80aa83db11ec05541e9879e02aa0f1c3d10155077e1c880aa83b30f4c05541d7879202aa0eac3c7015507362dd80aa838316dc05541bf8b5602aa0dec5a7015506de1e580aa836716cc05541af87aa02aa0d5c3cd015501d603a80aa80f701ec05541a989ae02aa0d3c3ab015506961d480aa833f1374055419d868e0d0a0cdc1110571040e0818bf883331914387418f8b7a02aa032c065031d065e42883f481ab18d473c8257072a2742068c0d5170e03445c940d581aa036c6034183994631ac0668bea830313fc0a5416783da0a74592415580ae0dbc1ab4153909600f40f98196829b0e8410381ef189105261008b26803f007c000413994120edc1df8bbc826f35f46bb83b91781047e2778e5f0826394a08cc4132239040e6f183bd1bb503b620a827081c737b45fe83bd1bb9004e009817a81bf31cc5c48c7907be115205fc4e10d82206c4c54093862a10cc116408586a60c9a040c4df015501c60e683290e3d01b609c81b30d5a069c5d5405f845214bc0f3402180420de202bc0570ee20d3202bc6e50d4a0d32028c1530155010613c8369023220cc78a870e806732545eb80cd18b500ae26c806301e100a60df827701aa03340ec40058a0613f4285896480030004002802b073e12243e4841f008a29d41108033005213b433185bb11da0642014c005000200ac20f8028806715bc29f84c107561e44159403187c202aa015c02b002e00042b48031000200140208001000a08440ff80328083037c11e8237006704cc21040318002198c0bd80df029900ae0008005083600a40028779000100a6333802a800300a40028aa915260002014c149000b00a4206802900ae00c40198213082e0014158832b044e0e34385843d023e1f4c34b8093026214841398441021a27841508546806700a401880570562006c02f80410e1614a4019404180be006c01882b1042611e47ed80408067025401940318052015c15882130062006c028802f05a21204242870b124a1a5c1a28eb480a300c40f3801b007a00a4158821300be19a402080bf1fb611ec028405f881a00a2020c19d007a00a410986690082069405f4031806229d202bc0d9054d00c60148031042501460558e61077a036414a40318cce1032014c21303ae07a410181f1007a09040c180ed0e9a001620986650cce0012000c26304a209844cd8017000208440ff814d0cce00f417481f30086060c10a89028003097c00b80d300120004333803d040a07cc01880290e761354114402988f211f47ed8029015500c614781ab03f206a41de824f005b11f4055402b829a0644069873b026d001623e83610155000e13488488003010402f8667000608a409d813300020e0420782c5076200c2000c05f0006010433381410452023c00082c507620c5a000c05f0cc2199c0018041000200f43228005037a078c12082530af6173411f80850aca1f344394005807a001414c824d052e21b43a583a2800b001412482ab01c606ba002c03d0af600140d7823f048900160288181005a0912001c05f0cc20104001841508fa02ac137827b0832199c3228005005608440ff818303ea085a015c23f007a173403683b50dc200a410b816703362b5a014c197077a0a12002c04100be105423e80ab04f61984137823f01c60fec333803d0c8a075404081550302157c14040038082017c333803d0cc219141278057076600a40018249053206640c381f3047204ec3da87bb036e395c38e901d000a00aa001c0710ba2000a038c197033e08fc0c0400380a207cc045824d061e08cc001871b00e1022e0f9808a805306f40f181830aaa07cc01440578156398423f827b04de10bc2e680e30efe060c11f89b70f3a07cc3a8404180be199c01e86610c8a079c081819d0082015a0c0c5cd0aaa014450881590769010602880d9054a092c2aa823f008228440acc6e10335015e158864503c6015c0258159065a11ec063415988f2031a02bc2530b9a15ec2aa823f02b20a2c20181c106fa015c3df87c30b9614dc14187b90eb21b340c0874505b2) (q (ReplayFast.packedGroup 6 0xec37886ed06ae0d4408d82be81d3052c20d80a9029e23ec13d813b02b2032c099811b023a042c1cd80e903261df408783f281d302a420d838b015a1c24074854f09863042074c0cb078601cc0748027061609d41ab810f008905660a580a903ca053e0fe809a829714740a7812d0222052a0a7c14f02b2006c13b809a82b3239c3de81e6829f0d2c03c414d89f2194c284413f8c1203f209bc01b031203f209ac58310a103e619b85eb0b06086c42880f9084d04be12e874d0299047e27985010849046635b812e81fb03f421340f9810612b207bc2eb13ee0ca446f40ed8cc625bc02980fc81bb12340de823481731474057860311b1008e12d818304d2008a046cb09019e2bf2043c087044101b633880dc808b23c41ad4023817222a200cce79023e07a40f18083003203b429c853d004601140e981cf05c203da011c02300da251407c808d113103e6048891704ae24ba011c019023204ec01180a780060352011c01901da1504053811f023207a4033853d0a7601b40ea81ab0106011407c907b04fa14641b8816706f6008c2654119823e07a404182e7029d03f604181e68033020c00c81e6808b0064041830903f5006607e8413073e047c00c81ed008903f608f801903da104c2b781190a36122429380fc8233047c00c81ed082601162b780830801006608f81e30826120433380190232031c39a813302760b3a00cc00b001a011400c406d823e07a40f180830f5e020c08f81ab03c607540f4819500da2b5443882bd2135047e09a81371cf2020c08f82010c0e079a09cc12d044104de041818c826b020c0c685d2819b2bfc57480cd1619048e07a81fe810f0114043411f808a02bc0fc40dd903e0352060c1230365020e025857302be14fc04180dd015e182406087910572088407781ff005a129a060c15f050e03740578079010615cc025828b0182047a091c32300e1047e01681cd04dd020e04180dd9cf213ba041c5730096020c060ce7903fd025e3b682b88107077c0af8287015e01e406a8573009614fc145809712520ae407f81a71dfa048c38781c50e6a047c041801a812f077c0898097026a025204bc1df1329025635e877d0e15022e063873481073fa4112406190460a32027c04f17a6037417a8b8300c2065412f806d0942088c7ee823a80c3013c0418bd301ba2e0c17a8bd515b605fc56c806117ae08ec1048095011608a4057814102763fa404b831109d5022e0bf8209042e2ee40458839176102561048045049a074c0b6808681072f4c5ea8bd1076e0de2030c04f17a603745c1817f00c204e45d24061809e2f4c06e8f651705013e5ea8297009e09c406a874d04c619345dc822317b22f6c5c18281019e020c5e88b8f0ab2110c142848107f60e92027c29717aa013c0ca8bd70ca203542aa817f04122f6c3308bd90af2018404a83750f861ee43bd8597050e2f441be872b1706085c5dc815b085901865eb865101aa2f6c3308bd90b9a15e412a855502fe0824030845f085e18943e587950bee02565eb86dd02fd018606a817f17ae0824057813f026e2e0a027cbd517ae194406a855502fe08240278257065e2f6c3308bd90af217341ba87bf0f861e643dc862302b21d12027cbd517ae05fc1048297009e07440b6816b17ae194406a8bdb0cc22f640bf820915b62b64030802d0ffa27e40c381ed06521e6c0d9875904d6090c11c8bcf17722cf410b853f045501865eb80611706006c26a813680c3194406a8bdb0cc22f640bf8209042e02bc5dc845f047210bc13581751c01013e5ea829717ae194406a8bdb0cc22f640278061177208e448740618ca203545ed866117b205fc10482171706033c5c7890f047e01845d8404f97ae095c10e8b830036033c5c7809500c2245444a80c1176202440278590843b095c32880d517b619845ec855502fe082410b80af17720a6c3db87cb1fea0874700429b8f2a399c702832520550a5e0bf8ba503a60a5c09c81e6852f000c06a82718cce2f6a0bcc2b7036504e609d829b173504de0678b8e811b095c132808c80c305e429c813700c203040068095060904de02182ac80430de409b801700420d641384137827204da0d0c60f015e18320b0c2f3052e0682068c25b04d20ca44cf402982c200a406882ef093507060e081ed04210a6628385030e161b4438782a304060a6415042a38a062d2429a80490ade20cc0ff84050b0a0a0a150c70f0e16067c709429983aa069416d40db98622ebc06d8d3683e711cc0f9410382060de214bc29705e10a5606c8bfe82cb05940b182f703660bcc14a829785de0bb46ad429582ca058c17b81b305e20bca147c16d03cd02ee05d80168517020426d81fe83bb077411e81d10cd2080a142c66110dd08f607f823c84ef15c44b5421588c6114c2398215030709a41fc40fd826639fa068c0d10305029e07f80fd014d02ee1bc802108e609dc05d4283834a02aa081c47302050a0632d857108263f2a13dc2250cd6035213cc5830b8509de19d82ef067e06ca138c2ef036509be0d380aa84db096c4c94253839a0352127c323065224c2126c46908e224b413080af1279022e2e8808a849743540d9423b8c7219b406a41a1834206ca0c0c4f1030108b60e080d480ef069c03b81f2836706cc3c940eb81d601ac12241b3845a06cc088823b0d36) (ReplayFast.packedGroup 6 0x23401c83210016008c1488c888067147400580c707de257c22289d4804f1474049802d0016057c10c8083008e109408f8b490eea13ec01b80330d8603940038027041e045403140778006002c0478b490136147404980fd0ad201dc0a8858900f2072a03bc00b0eea096407881a900ed023e28e809301fa180c2b4841102460044047800282470124091408f805a147400581bf035e023c5858ae281fb002c07e4043815e03f2005c043015e002a006c6450019016e02d81b2826b191409a413f8c8a053206ac13f01a90586322819681f3191407c412f8c8a04ba076c0ed01a901fe322807e827304e40d9415d8c8a115a04ac6450129056e32281a082b319142e94157838203520aac6450901054e58a80d482a319142df414f8c8a07d20a5c31301a900163228004827b0bac0f5405380a60352099c645087904b622581b2824f0f0406a40bd8c8a02f2092c2eb05ad04763228266821f191419b410d86e606ca085c2eb0581041e3228980820b0d640d940ff8c8a29d207bc353036503ce32287c681df191416f40e98c8a1702073c2eb0339037619c80d4819b0bac47440cb8c0a0352061c6450e0103063228954817f0bac40740b392de0352054c645129d029e175864281431914500409b85fe06ca04cc37f01a9025e7e681b28127249c0d9408f902606ca045cf4701a90226322909080f70bac2f440758c8a421a039ce0b01a901c65d481b280d30bac445406587ca06ca030c2eb0c81017636a81b280af17fc06a404f8cb20352026c65701a9012e2dc80d4808b191431d40418cde035201fc66301a900de0fb81b28067068c0d9402d825a06ca00dc6450e1500568468156801b3da42e1400b802200cc00a801b008602040f8802d0032002c006800f01e6013402580c3011224a417e873508b61c3c38582450c8600dc01881a5008100de0de897a80670054021801903e200cc01b803f008a022201fc0150102006c01980430032069c018803707f6182c301803f1046063c0de82ad1066123411e818115d62ddc59981130a5606b45ab403f802a020400d80ff008600640d38031006e002401f81310226015c0278b0101b22baa027c0430c06182c26588a11ed2172469883ea807f24a406040378086006400a80810036069c018851d010200b4021801908b61c3c38581bd0a5208f42468501135d00ce00a801b0102010c00c8de103e200b428e82b90f22044c08388091e3e182c3018033006e1c3c294804f0532228425d80dd006100ce28e82b9002a07c4022401b8a3a01d403d80110335005628e80430032006c10183ef085600442938015006604c408a81110226041c01f870f014e013e02186030c16156c2d48801114100fe021851d00320fbc215860b0c06200c39a8441088618a41ff40338036080c28e804300320fbc2158011002a182c30188030a4e0e0449482fd046604a4019811b0216047403c83d912fa1bec381870f04fe0b2c1b4403380860e0409482fd1252006c101851d00320fbc2158011002a182c3018803006610fc1d68f010e0620cc4a48e868067010c49481b304660bf428e801907de10ac30580110c06200c293810d0066110c31b803f00960ae404b81050a42433a025c16b009900fe13c873505621c3c290824f00ca0cd2019c2330086147400c83ef0856182c0088603100624a417e86fb0e06082c387401580361474021801904060fbc2158033088e00542218441016600dc02786030c160fbc293851d009604c408a8113020e00fc4098f6900af0a4c5aa404f888e02cc301860b07de149c06a851d009604c4089803f1026000c770838504321b1201fc1b300ae03dc093803e80970e044948125036603dc01f835506820914038403f83660544064879f12ae0ca42058a788067005428e80430032006c10183ef085600dc088805900220ae401f8092802b147402180190036080c1f7842b006e1cd408880151252423c021801b0406147400c83ef085600dc01981650e6a044449481b3046604742938161009640ec02e858b0cf220ca025c0330a3a010c00c801b04060fbc215803702ca1cd408883810252005402540338a3a010c00c801b04060fbc21580370c06182c293836f125204b40198115022203cc077810707ee0044066802710260ebc2c7806880971cd404d80790ec500ce1868aff019e2c3200dc043003218240ae83f109f6140428e8f1f011211e4322834b0036079c2f480450cd2378408a81111012044c06382b100961c2486b804f0bfa0b54250803308a23eea027c34b051e01840ee404b8086006435480bf07f60a4c144804f1b12361c0da85d6808b04440454043811e01cc04780450002012c02380430132006c18c86670e1e125c1b3813c8133023c02181c6811f026c047841b082e177c1dd8099006e0832047c09b03ce023c0a7407380e60fa40e340738142011400080e70036105413181ef041203546bc802d077a051c3348152808b052c20d83c3008a12fc054814f00e62a6a02dc5290daa00ea022c14b0152053c02d813b01d2106c0ac80cb071604cc20780ad02aa417c02283710df214a46084045867e0d5c02281db021d05561c5805b0786055422c85290fb61a8c01d81db0df20b3202dc1b900b605da074c14b083602a40a788fb04f6056420780ad01d205541c583c30a52))) (q (q (ReplayFast.packedGroup 6 0x218c1fe89fb00fa055a002c001065e08c400f80050e660c7c4e2400580020cbc12b89b107fa001200fc32f0edd004e00e8231000e39e400f8021158e133c3748013141900860008007003a39e400f890104ae0b4c4e28dfb0f3e1e8c17c878301ae034c4d8897f0492001200fc257003e4584344801312f1007e12b82310d12271a00ec0071cf2024400e82570d8d007600380910d9d003673c800d0d32004e08084e10dce019c172804b007e10c41848024801b001c73c800d0d3208c400986891596281c349875f01f60b4c1a482891c69004e55c89ff22c22aea006c14311e5002e12b80079cf2001c535868914f1001e000800b001a004c4ce8993046211b421a899f13421e8400e8975000e0b940b480179bc203d400c80831139004e006800b016e004c00b8435063e1e7c06483ed13d608c44f74017800229644f1823114b625b452e40138016003473c80010a1e004c21a879f01921fb400b82310d4604b402e833114c9005e009831f14e61a24543401380021ccc52c8dfb04621e7c1638a5c801b0244005c8df1cf2235c19e800100161e8c3c1879f1c9e235423688a9046223841af88bd000a3c2c0758248800b1384002400b800210d446a40078fc21b242fa833322b9001611682e5103500060028001001a002c06a40018006001c009819900020b9c04a40138002002c0364007800e00341a580790005001e0038013001a001400580b90636089a003c00d000a00040058083008e040c00d80070175004e00580010026003400b816101020a0a00bc00b00020e0c20e401388e600340058973002e0004005807f000e004c00f8021004e062a00fc00d0016007a009c473001a002c009801f809207fc2b78989021d005e00f8016804f0fbc063401f88e6004426c878909123f7c00680050002002c05c88230d7601fc00380a5027200ac0308028802f0034005819902660a7406d4013801a00040058207019e037a006c005015d001e37a801a800b098c0058261000a057c0b183c310b20644180804f08e211840b98852800b001413180530002002c0038333002d001e0068261000e094405a88a8801b09841288998800f098412889990a3a098c029800b07de054c065848d084a027c00380730a4e1dd40028471105a1eac394800d01160c5c0278012801b01ac76c400780161474131805307de05cc1c1844900e6013c090400584c6097c13089310e3e237c53c809900dd0006000826300090006000800b00850016002800b000e044c06e400780021474002800b00a6109c117857f12b61132000c005000209040c280648003098c0008005023202bc002811b0016008c4b94001800a000400380010a5215a428e8005003e160c07980af0696122c400800d038a089c0668044801b007c2ec8569000203cc057834b1006160c40086fd0a52122c0528833001a19f44028227014e009a00fc0010ad2007c2a6815b0695007e1c780010a5215a428e8005107e007c28588010dee02a41c085870211007e2b480010d16098c30140018ad200140268241007e015c032821f0002021400f810c801b0034026803f003e092a006c02f000a15a4019800d057600dc35b81650eb900de0028033001a0aec35187b3018500ce3518569000a002c35c802f029e03a43d981d902b6092c0618199169202fa017c2e10009003635185290ad20014005802f08e6003426586290a0208dc00181c503920524570801101a202bc0198896801b12ec2c3800d05c60542017c569000a002c0178587034e0e0c0eb81b70eea00dc5f886b7002204d441e4037800a071400580c5026a01541258125015e039a017c6a30a5215a400284cb091a000c0e281bf040a004441940078d6e0662002c007000a00bc0058263015e0d2c011897300b2044418e402384d2096c23a8998800f0014017800b04c602bc5d1800b0e4100160178041000e03bc060803907e2008c04e800507ae0db405688fb03760782002c023005e017c0208569000e0014079821501820fc4005803b025d008e017805f0082001c01c80ef006e008a02fc529003500de00584b309760e4c1eb812b109a07ca011c041005e15a400380ef01e6147400580a90252031c0b98e8d08e60ebc25f812e800f01042b4851d005e002c05780b9069605740118227010604fc3ba811f169210941ed895f09f6017c0888273000d008e01b802f004602bc00580d1042500de005851d015e018c2128041043200bc0d78473006d018e03d802280bf1ad40cc40418016010c131802f8046002c28e801f007e03b4057805308460fc4034836b0279007e017800b029601941208775021623ec18c801f04a61e2a017c51d001604dc02080af1122051a011c023001600bc05780d4805f1474011800b00a600bc01f80b308460fc4554805e805f00b40c8856d00c60644005802f028e02c40204065824e0902031c941121210a2011c02304c601162c1800b0a3a02bc05c802d01f201141f780f7012d008e0118473001605cc0638214808f002c0418219084d00ce005802d0066202a011c263004500e62b480bc804702bc0114037801600dc1a781b0806f002c01b829d1a3100de005834e804703f401380770a3a024c016856900160d2c0118b4900ca01240de808703fd008e07e834b005a002c0198857004e00b4005834b0066) (ReplayFast.packedGroup 5 0xf9c02d400980162724048800f0012237a00ec00100bd0046040807d0021004e00d8996801b003c00680270dc2005c00f86e7001e002400989c8801b003c0068009001629e44cf836311bd003600e86e1002e003200ec6e1002e007422986e7003f001c007801f133e0c7c46f401f803625d400f87f11cf63d0473c8996803f1ea4454401d802a084403e8002802b063c0014013828a237a008c0ab003200c2006c00f00421b840328053008237a2005c00f15060026004801d074d00264e4800d009a0034004800b086a1e7c06480e0801b00245028039003a00344f58071150a002421a879f058e2672006c0390012145c027899c80170244004c685003622d2002c039000a001e00d8998800b002400e86b7000a007c00680330016004428d90450032001a008c009003a0b9c021400d803e39e4033802f005200ac8238012800f00cc2449045158204c402b8007007a020c14e8d34801300dc004800b80aa0032004c009002a002c01282471a6e1a14344801900220c541978a6f130e045c01a8050804b002401f8019006a009201fc00b053a05ea01ac00102360182012c11b0102011a00ac009004a00542b88223006a320406c8bfa804b002401b8083007e3d94012803905f6004427489870086070c071805080871a2402c403f809215c40218035007e0a54642404982fa046c06c8376806f00242f680370029011e02f803080233e5c00081a880130024019800f8072018a004c06d0092011c02585690bbe176c0048011065205e408282b51bea09f4219800f038a0ab2036c03d053a0a7c69c817119ed017e1c18064800b017c002406b9ea20012034c0d100090006000815900090196002800102a9018e002800104d9018608180048007000c0024059823a001202bc0050002041a02ac00101fe0012029c61b0009013e5b98004809b0d74002404b800202840024049800a00040444047800201d400240459d760012021c00500023fb2020c63f000900fe32680048077098c002403984d2001201bc651000900ce2f78004805f0004399402b80022352014c00113c5009e2338004804b1954002402388d60012010c46f0009007e23a8004803b0664002401b84b6001200bc01b0009004e0008992801b0ccc01e400b80460012003c0010bea0ccc159803c800b003400380051399001e0008005000e08c4005801311de11b43e0826511460b9c00b868911f1004e000800b000a001c8b082570d12229445688af05ca11b43e080168017001400588b6800b39e40038013003a08c4002802104ca007a010c32f04ae275c0008f4b02dd007e000832f0462280c506840913ea)) (q (ReplayFast.packedGroup 3 0x7a005c00f000600042ec824b086a1e7c064800b001b267c4f683ed11bd002e0018009001600143be400b802a0022001c00d0005000601d800d0002000e00d89a08003003c000800300320194293801d0012017434b8f051d3610ec005805b003e00cc5bd400b801e1cf41ec87348007003c022801e8003003c011800b000600040098c7a800300ec0004003803e003c0518023006600f40008005052636a2000c00900020074001818f0021002e00784350f421e1c011809f00160e1c20380138066007a005c00f0276050400b84350f421e1c28880090932004c005801f8036267a005c00f0276027c019806b10fa) (ReplayFast.packedGroup 2 0x1c80070036003c000899f00661b2c21a87a10fc201a48ae4001800e003c288800b0f4e1e7c064800100060174294802d000a17642ee824b1056003400d8168800b003c288800b0f4e1e7c06480010006012c004877d00ce0014006400b8002002c0258009033e000c34b86c1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23765 : (runProg 6 (evenMask 217) (s23765,get4 s23765 0) p23765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h58 h64 h76 h78 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s23765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4224 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1106 24),Z5694,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1959,Z6888,Z1959,Z1959⟩,Z2764⟩,⟨⟨Z194,Z4692,Z194,Z194⟩,⟨Z1306,(R Z5785 u96 96),Z1306,Z1306⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7030 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R u58 (R u26 Z2950 26) 58)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5306 u79 79) u112 112),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1498,(R Z6100 u64 64),Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z7412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3262⟩,⟨⟨Z958,(R Z5531 u87 87),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6718,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),Z7623,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4384 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5719,Z1139,Z1139⟩,⟨Z1989,Z6935,Z1989,Z1989⟩,Z2807⟩,⟨⟨(R u8 Z251 8),(R (R Z5206 u79 79) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z5814 u126 126),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R u43 Z2212 43),(R Z7144 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u76 Z611 76),Z5362,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1519,Z6314,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7453,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3375⟩,⟨⟨(R u24 Z996 24),(R (R Z5550 u87 87) u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1784,Z6760,Z1784,Z1784⟩,⟨Z2654,Z7737,Z2654,Z2654⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1156 24),(R Z5748 u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2029,Z6961,Z2029,Z2029⟩,(R Z2838 u87 87)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5253 u79 79) u112 112),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1397,Z5859,Z1397,Z1397⟩,⟨(R u107 Z2235 107),Z7207,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5394,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1575,Z6422,Z1575,Z1575⟩,⟨(R u113 Z2510 113),Z7518,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨Z1025,(R Z5573 u87 87),Z1025,Z1025⟩,⟨Z1859,Z6813,Z1859,Z1859⟩,⟨Z2676,Z7784,Z2676,Z2676⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4582 u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5769 u96 96) u112 112),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2058 8),Z7003,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2874⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5276 u79 79) u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u76 Z1447 76),Z6006,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7256 u64 64),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5473,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z6582,Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z7593,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3578⟩,⟨⟨(R Z1089 u87 87),Z5662,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1887,Z6851,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7834,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4242 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1110 24),(R Z5705 u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1967,Z6895,Z1967,Z1967⟩,Z2776⟩,⟨⟨(R u1 Z213 1),(R Z4722 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z5791 u112 112),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7076,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u58 (R u26 Z2965 26) 58)⟩,⟨⟨(R u76 Z594 76),(R Z5313 u87 87),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1503,Z6146,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z7419,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z971,(R Z5538 u87 87),Z971,Z971⟩,⟨Z1742,Z6725,Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z7692,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R (R Z4413 u87 87) u126 126),Z35,Z35⟩,⟨(R Z1143 u88 88),Z5732,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,Z6939,Z1993,Z1993⟩,Z2812⟩,⟨⟨(R u78 Z282 78),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1368,Z5839,Z1368,Z1368⟩,⟨(R u43 Z2221 43),Z7159,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3052⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5375 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1526 26),Z6330,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7457,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3399⟩,⟨⟨(R u24 Z1001 24),(R (R Z5557 u87 87) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1818 107),Z6787,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,Z7755,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4544,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z5756 u96 96) u112 112),Z1161,Z1161⟩,⟨Z2043,Z6965,Z2043,Z2043⟩,Z2843⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z5262 u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1409,(R (R Z5866 u112 112) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2240 107),Z7219,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u78 Z716 78),(R Z5420 u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1579,Z6438,Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z1035,(R (R Z5577 u87 87) u112 112),Z1035,Z1035⟩,⟨Z1866,Z6833,Z1866,Z1866⟩,⟨Z2680,(R Z7790 u64 64),Z2680,Z2680⟩,Z3818⟩⟩,⟨⟨⟨Z139,(R Z4614 u126 126),Z139,Z139⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5773 u96 96),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2062 8),(R Z7008 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2883⟩,⟨⟨Z455,(R (R Z5287 u79 79) u112 112),Z455,Z455⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z6026 u64 64),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2309 45),Z7262,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z906,Z5488,Z906,Z906⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6590,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2549 113),Z7600,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3599⟩,⟨⟨(R Z1094 u87 87),(R Z5668 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),Z6856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z7841 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4252 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z5710 u96 96),Z1114,Z1114⟩,⟨Z1975,Z6906,Z1975,Z1975⟩,Z2783⟩,⟨⟨(R u65 Z227 65),(R Z4730 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1318 26),(R Z5800 u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2155,Z7101,Z2155,Z2155⟩,(R u43 Z3015 43)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5332 u87 87),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1509,Z6182,Z1509,Z1509⟩,⟨(R u45 Z2331 45),Z7436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨Z986,(R (R Z5542 u87 87) u96 96),Z986,Z986⟩,⟨Z1768,Z6739,Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R Z7704 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4420 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z5737,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2017,(R Z6945 u64 64),Z2017,Z2017⟩,Z2819⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5230 u79 79) u87 87) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1377,(R Z5850 u126 126),Z1377,Z1377⟩,⟨(R u43 Z2225 43),Z7192,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3085⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5380 u96 96) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1534,(R Z6346 u64 64),Z1534,Z1534⟩,⟨(R (R Z2460 u16 16) u64 64),Z7464,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3464⟩,⟨⟨(R u24 Z1006 24),(R (R Z5564 u87 87) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,Z6796,Z1833,Z1833⟩,⟨Z2667,(R Z7775 u64 64),Z2667,Z2667⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4560 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5760 u96 96),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2048,Z6982,Z2048,Z2048⟩,(R u24 Z2853 24)⟩,⟨⟨(R u8 Z357 8),(R Z5267 u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1413,(R Z5872 u126 126),Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z7239,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5429 u87 87) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,(R Z6532 u64 64),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R Z7538 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525⟩,⟨⟨(R Z1040 u88 88),(R (R Z5582 u87 87) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1876,Z6841,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7797,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4652,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1258 26),(R (R Z5777 u96 96) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u8 Z2067 8),(R Z7015 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u78 Z492 78),(R Z5295 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,Z6044,Z1471,Z1471⟩,⟨(R u109 Z2313 109),Z7268,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3241⟩,⟨⟨(R Z930 u90 90),(R Z5508 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z6600 u64 64),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2555 113),Z7608,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨(R u24 Z1098 24),Z5674,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1924 109),Z6863,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2749,(R Z7850 u64 64),Z2749,Z2749⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z5714 u96 96),Z1128,Z1128⟩,⟨Z1984,Z6910,Z1984,Z1984⟩,Z2787⟩,⟨⟨(R u65 Z237 65),(R (R Z5198 u79 79) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u58 (R u26 Z1323 26) 58),(R Z5805 u126 126),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨Z2203,Z7139,Z2203,Z2203⟩,(R u107 Z3033 107)⟩,⟨⟨(R u76 Z607 76),(R (R Z5338 u87 87) u126 126),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1515,Z6298,Z1515,Z1515⟩,⟨(R u109 Z2360 109),Z7447,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨Z992,(R (R (R Z5546 u87 87) u96 96) u112 112),Z992,Z992⟩,⟨Z1779,Z6753,Z1779,Z1779⟩,⟨Z2650,Z7723,Z2650,Z2650⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1152 24),(R Z5741 u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2022,Z6955,Z2022,Z2022⟩,Z2834⟩,⟨⟨(R u8 Z309 8),(R (R Z5234 u79 79) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1391,(R (R Z5855 u112 112) u126 126),Z1391,Z1391⟩,⟨(R u107 Z2230 107),Z7196,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3098⟩,⟨⟨(R u78 Z703 78),(R Z5385 u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6406,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),(R Z7485 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨Z1018,(R Z5569 u87 87),Z1018,Z1018⟩,⟨Z1850,Z6808,Z1850,Z1850⟩,⟨Z2672,Z7779,Z2672,Z2672⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4570 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1210 24),(R Z5765 u96 96),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u8 Z2053 8),Z6995,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2868⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1420,Z5990,Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z7248,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5453,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,Z6572,Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z7584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3551⟩,⟨⟨Z1064,(R Z5653 u96 96),Z1064,Z1064⟩,⟨Z1883,Z6845,Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z7811 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4684,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1301 u90 90),(R (R (R Z5781 u96 96) u112 112) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2078,Z7022,Z2078,Z2078⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R Z5302 u79 79),Z512,Z512⟩,⟨Z1490,Z6066,Z1490,Z1490⟩,⟨(R u109 Z2317 109),Z7401,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3252⟩,⟨⟨(R Z934 u90 90),(R Z5526 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u24 Z1636 24),(R Z6670 u64 64),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2576 49),Z7614,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩,⟨⟨Z1102,Z5690,Z1102,Z1102⟩,⟨Z1939,(R Z6873 u64 64),Z1939,Z1939⟩,Z2757,(R Z4208 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4230 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),(R Z5696 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,Z6891,Z1962,Z1962⟩,Z2770⟩,⟨⟨(R u1 Z200 1),(R Z4700 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1308 26),(R (R Z5786 u96 96) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z7033 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R u58 Z2958 58)⟩,⟨⟨(R u107 Z554 107),(R (R Z5308 u79 79) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1499,Z6118,Z1499,Z1499⟩,⟨(R u109 Z2323 109),Z7413,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩,⟨⟨Z959,(R (R Z5532 u87 87) u96 96),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6721,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7629 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4402 u87 87) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5722,Z1140,Z1140⟩,⟨Z1990,Z6936,Z1990,Z1990⟩,Z2809⟩,⟨⟨(R u8 Z263 8),(R Z5207 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,(R Z5816 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z7146,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u76 Z615 76),(R Z5363 u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u26 Z1520 26),Z6316,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7454,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3378⟩,⟨⟨Z998,(R (R Z5554 u87 87) u112 112),Z998,Z998⟩,⟨(R u43 Z1789 43),Z6779,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2659,(R Z7740 u64 64),Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1157 24),(R Z5750 u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2032,Z6962,Z2032,Z2032⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5256 u79 79) u126 126),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1399,(R Z5860 u126 126),Z1399,Z1399⟩,⟨(R u107 Z2236 107),Z7216,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3103⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5404,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1576,Z6426,Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z7526,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨Z1029,(R Z5574 u87 87),Z1029,Z1029⟩,⟨Z1862,Z6814,Z1862,Z1862⟩,⟨Z2677,(R Z7786 u64 64),Z2677,Z2677⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4584 u96 96) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5770 u96 96),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2059 8),Z7004,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2877⟩,⟨⟨(R u1 Z408 1),(R Z5279 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1448,Z6008,Z1448,Z1448⟩,⟨(R u45 Z2299 45),Z7258,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5475,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,Z6584,Z1592,Z1592⟩,⟨(R u58 (R u49 Z2530 49) 58),Z7597,(R u58 (R u49 Z2530 49) 58),(R u58 (R u49 Z2530 49) 58)⟩,Z3589⟩,⟨⟨(R Z1090 u87 87),(R Z5664 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1888,Z6852,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7836 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4244 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),Z5706,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1969,(R Z6900 u64 64),Z1969,Z1969⟩,Z2779⟩,⟨⟨(R u65 Z221 65),(R Z4724 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1315 26),Z5792,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5317 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1505,Z6148,Z1505,Z1505⟩,⟨(R u109 Z2327 109),(R Z7422 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z983 u87 87),(R Z5539 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,Z6727,Z1754,Z1754⟩,⟨(R u113 Z2612 113),Z7693,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4414 u87 87) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),Z5734,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,Z6940,Z1994,Z1994⟩,Z2815⟩,⟨⟨(R u78 Z290 78),(R (R Z5226 u79 79) u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1369,Z5840,Z1369,Z1369⟩,⟨(R u43 Z2222 43),(R Z7162 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u58 Z3067 58)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5376 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1528,Z6332,Z1528,Z1528⟩,⟨(R Z2457 u16 16),Z7458,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3412⟩,⟨⟨(R u24 Z1002 24),(R Z5558 u87 87),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1819 107),Z6788,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R Z7765 u64 64),Z2664,Z2664⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R Z5757 u96 96),Z1164,Z1164⟩,⟨Z2044,Z6966,Z2044,Z2044⟩,(R u24 Z2844 24)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5263 u79 79) u112 112),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1410,(R (R Z5868 u112 112) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2241 107),Z7223,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z722 78),(R Z5422 u87 87),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1580,(R Z6446 u64 64),Z1580,Z1580⟩,⟨(R u113 Z2516 113),Z7534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨(R Z1036 u88 88),(R (R Z5578 u87 87) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1873,Z6835,Z1873,Z1873⟩,⟨Z2681,Z7791,Z2681,Z2681⟩,Z3820⟩⟩,⟨⟨⟨Z141,(R Z4616 u126 126),Z141,Z141⟩,⟨(R u24 Z1223 24),(R (R Z5774 u96 96) u112 112),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2063,Z7010,Z2063,Z2063⟩,(R Z2888 u88 88)⟩,⟨⟨Z459,(R Z5288 u79 79),Z459,Z459⟩,⟨Z1466,(R Z6028 u64 64),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z7264 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩,⟨⟨Z921,(R Z5492 u126 126),Z921,Z921⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6597 u64 64),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2551 113),Z7601,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3606⟩,⟨⟨Z1095,(R Z5669 u96 96),Z1095,Z1095⟩,⟨(R u45 Z1899 45),Z6857,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,Z7843,Z2731,Z2731⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4276 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z5711 u96 96),Z1115,Z1115⟩,⟨Z1981,Z6907,Z1981,Z1981⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z231 65),(R Z4732 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u58 (R u26 Z1320 26) 58),Z5801,(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R u58 Z2175 58),Z7131,(R u58 Z2175 58),(R u58 Z2175 58)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5333 u87 87),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1510,Z6198,Z1510,Z1510⟩,⟨(R u45 Z2332 45),Z7440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩,⟨⟨(R Z988 u87 87),(R (R Z5543 u87 87) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,Z6740,Z1769,Z1769⟩,⟨Z2626,Z7708,Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4474 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1149 24),(R Z5738 u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2018,Z6946,Z2018,Z2018⟩,Z2821⟩,⟨⟨Z300,(R (R Z5231 u79 79) u87 87),Z300,Z300⟩,⟨Z1383,Z5851,Z1383,Z1383⟩,⟨(R u107 Z2226 107),Z7193,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3087⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5381 u96 96),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u26 Z1537 26),(R Z6348 u64 64),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u49 Z2490 49),(R Z7467 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩,⟨⟨(R u24 Z1007 24),(R Z5566 u87 87),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,Z6797,Z1837,Z1837⟩,⟨Z2668,Z7776,Z2668,Z2668⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4562 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1205 24),(R Z5762 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2049,Z6988,Z2049,Z2049⟩,(R u24 Z2856 24)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5268 u79 79) u96 96),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u26 Z1414 26),Z5970,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2247 43),Z7240,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),(R Z5430 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z6540,Z1584,Z1584⟩,⟨Z2522,(R Z7545 u64 64),Z2522,Z2522⟩,Z3545⟩,⟨⟨(R Z1041 u88 88),(R (R Z5584 u87 87) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1877,Z6842,Z1877,Z1877⟩,⟨(R u49 Z2692 49),Z7798,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4668 u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 Z1261 26),(R Z5778 u96 96),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u8 Z2068 8),Z7016,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z5298 u79 79) u112 112),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1477,Z6050,Z1477,Z1477⟩,⟨(R u109 Z2314 109),Z7269,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3244⟩,⟨⟨(R Z931 u90 90),(R Z5521 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1624 u79 79) u87 87),Z6638,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2558 113),(R Z7611 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨(R u24 Z1099 24),(R Z5678 u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1925 109),Z6869,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2750,(R Z4192 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4338,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R (R Z5715 u96 96) u126 126),Z1130,Z1130⟩,⟨Z1985,Z6913,Z1985,Z1985⟩,Z2795⟩,⟨⟨(R u65 Z239 65),(R Z5201 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1324 26),Z5806,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2204 u122 122),Z7140,(R Z2204 u122 122),(R Z2204 u122 122)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5339 u87 87),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1516,Z6300,Z1516,Z1516⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7448,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3351⟩,⟨⟨Z993,(R (R Z5547 u87 87) u96 96),Z993,Z993⟩,⟨Z1780,Z6754,Z1780,Z1780⟩,⟨Z2651,(R Z7729 u64 64),Z2651,Z2651⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4504,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1153 24),Z5742,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2025,Z6956,Z2025,Z2025⟩,(R Z2835 u87 87)⟩,⟨⟨(R u8 Z310 8),(R Z5247 u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1392,(R Z5856 u112 112),Z1392,Z1392⟩,⟨(R u107 Z2232 107),Z7198,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3099 u122 122)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5391,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1572,Z6410,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7492,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨Z1019,(R (R Z5570 u87 87) u126 126),Z1019,Z1019⟩,⟨Z1851,Z6809,Z1851,Z1851⟩,⟨Z2673,(R Z7781 u64 64),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4572 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5766 u96 96) u126 126),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2054,Z6997,Z2054,Z2054⟩,Z2869⟩,⟨⟨(R u8 Z366 8),(R (R Z5273 u79 79) u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1424 26),Z5992,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7249,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5462 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,Z6574,Z1588,Z1588⟩,⟨(R u49 Z2526 49),(R Z7587 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572⟩,⟨⟨Z1065,Z5655,Z1065,Z1065⟩,⟨Z1884,(R Z6847 u64 64),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7822 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4686 u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1302 u90 90),(R (R Z5782 u96 96) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,Z7023,Z2081,Z2081⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z531 43),(R (R Z5303 u79 79) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,Z6068,Z1493,Z1493⟩,⟨(R u109 Z2319 109),Z7402,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3258⟩,⟨⟨Z936,(R (R Z5527 u87 87) u112 112),Z936,Z936⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6698 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7617 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨Z1103,(R Z5691 u126 126),Z1103,Z1103⟩,⟨Z1943,(R Z6877 u64 64),Z1943,Z1943⟩,Z2759,(R Z4212 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4232 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1108 24),Z5697,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1965,Z6892,Z1965,Z1965⟩,Z2772⟩,⟨⟨(R u1 Z206 1),(R (R Z4704 u112 112) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u58 (R u26 Z1311 26) 58),(R Z5787 u96 96),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z7035 u64 64),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R u58 (R u26 Z2959 26) 58)⟩,⟨⟨(R u107 Z558 107),(R (R Z5310 u79 79) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1500,Z6134,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z7414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3295⟩,⟨⟨Z960,(R Z5536 u87 87),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6722,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z7688,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z5723 u126 126),Z1141,Z1141⟩,⟨Z1991,Z6937,Z1991,Z1991⟩,Z2810⟩,⟨⟨(R Z272 u14 14),(R (R Z5223 u79 79) u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1362,(R Z5826 u126 126),Z1362,Z1362⟩,⟨(R u43 Z2214 43),Z7152,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z618,Z5366,Z618,Z618⟩,⟨Z1523,Z6320,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7455,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3380⟩,⟨⟨Z999,(R Z5555 u87 87),Z999,Z999⟩,⟨(R u43 Z1792 43),Z6783,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2661,Z7741,Z2661,Z2661⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4530,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),(R Z5754 u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2035,Z6963,Z2035,Z2035⟩,Z2840⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5257 u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1407,Z5861,Z1407,Z1407⟩,⟨(R u107 Z2238 107),Z7217,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u78 Z714 78),(R Z5409 u112 112),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1577,Z6430,Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨Z1030,(R (R Z5575 u87 87) u126 126),Z1030,Z1030⟩,⟨Z1863,(R Z6817 u64 64),Z1863,Z1863⟩,⟨Z2678,Z7787,Z2678,Z2678⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4586 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5771 u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2060,Z7005,Z2060,Z2060⟩,Z2878⟩,⟨⟨(R u65 Z440 65),(R (R Z5283 u79 79) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1449 76),Z6010,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2300 45),Z7260,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5479 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1594,Z6586,Z1594,Z1594⟩,⟨(R u58 (R u49 Z2531 49) 58),Z7598,(R u58 (R u49 Z2531 49) 58),(R u58 (R u49 Z2531 49) 58)⟩,Z3591⟩,⟨⟨(R Z1091 u87 87),(R Z5665 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,Z6853,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7837,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4246 u79 79) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R Z5707 u126 126),Z1112,Z1112⟩,⟨Z1972,Z6902,Z1972,Z1972⟩,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z225 65),Z4726,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u58 (R u26 Z1316 26) 58),(R Z5794 u126 126),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7094 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5328 u87 87),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1506,(R Z6166 u64 64),Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z7434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z984 u87 87),(R (R Z5540 u87 87) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R Z6730 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z7700,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4415 u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),Z5735,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1995,Z6941,Z1995,Z1995⟩,Z2816⟩,⟨⟨(R u78 Z291 78),(R (R Z5227 u79 79) u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1371,(R Z5841 u126 126),Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z7189,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5377 u96 96) u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1530 26),Z6334,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7460 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩,⟨⟨Z1003,(R Z5560 u87 87),Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z6789,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,Z7772,Z2665,Z2665⟩,Z3765⟩⟩,⟨⟨⟨Z87,(R Z4548 u126 126),Z87,Z87⟩,⟨Z1167,(R Z5758 u96 96),Z1167,Z1167⟩,⟨Z2046,Z6967,Z2046,Z2046⟩,(R u24 Z2847 24)⟩,⟨⟨(R u8 Z354 8),(R Z5265 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1411,(R Z5869 u126 126),Z1411,Z1411⟩,⟨Z2242,(R Z7226 u64 64),Z2242,Z2242⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z746 u16 16),(R Z5423 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,(R Z6448 u64 64),Z1581,Z1581⟩,⟨(R u113 Z2517 113),Z7535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z5579 u87 87) u112 112) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1874,Z6839,Z1874,Z1874⟩,⟨(R u49 Z2682 49),(R Z7793 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4636,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1254,(R Z5775 u96 96),Z1254,Z1254⟩,⟨(R u8 Z2064 8),Z7011,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5290 u79 79) u126 126),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1467,Z6034,Z1467,Z1467⟩,⟨(R u45 Z2311 45),Z7265,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3238⟩,⟨⟨Z922,Z5496,Z922,Z922⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z6598 u64 64),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2552 113),Z7602,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R u24 Z1096 24),(R (R Z5670 u96 96) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1913,Z6858,Z1913,Z1913⟩,⟨Z2734,(R Z7845 u64 64),Z2734,Z2734⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4280,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R (R Z5712 u96 96) u112 112),Z1126,Z1126⟩,⟨Z1982,Z6908,Z1982,Z1982⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z5194 u79 79) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1321 26),Z5803,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,Z7133,Z2177,Z2177⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5335 u87 87) u112 112),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1513,Z6218,Z1513,Z1513⟩,⟨(R u45 Z2335 45),(R Z7443 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3320⟩,⟨⟨Z989,(R (R Z5544 u87 87) u96 96),Z989,Z989⟩,⟨Z1774,Z6742,Z1774,Z1774⟩,⟨Z2628,(R Z7711 u64 64),Z2628,Z2628⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4476 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1150 24),Z5739,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2020,Z6950,Z2020,Z2020⟩,Z2827⟩,⟨⟨(R u8 Z302 8),(R (R Z5232 u79 79) u87 87),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1387,(R Z5852 u126 126),Z1387,Z1387⟩,⟨(R u107 Z2228 107),Z7194,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3095⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5382,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1543 u14 14),Z6350,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u49 Z2495 49),Z7475,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3467⟩,⟨⟨(R u24 Z1008 24),(R (R Z5567 u87 87) u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1840,Z6800,Z1840,Z1840⟩,⟨Z2669,Z7777,Z2669,Z2669⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4566 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5763 u96 96) u112 112),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2050,(R Z6991 u64 64),Z2050,Z2050⟩,(R u24 Z2859 24)⟩,⟨⟨(R u8 Z360 8),(R (R Z5269 u79 79) u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1415 26),Z5972,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2248 43),Z7244,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z750,Z5447,Z750,Z750⟩,⟨Z1585,(R Z6566 u64 64),Z1585,Z1585⟩,⟨(R u49 Z2523 49),Z7554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨Z1042,(R Z5585 u87 87),Z1042,Z1042⟩,⟨Z1879,Z6843,Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7803,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4676 u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1292,(R (R Z5779 u96 96) u112 112),Z1292,Z1292⟩,⟨(R u8 Z2069 8),Z7018,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u58 (R u49 Z2902 49) 58)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z5300 u79 79),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1481,Z6052,Z1481,Z1481⟩,⟨(R u109 Z2315 109),(R Z7271 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3246⟩,⟨⟨Z932,(R (R Z5522 u87 87) u96 96),Z932,Z932⟩,⟨(R u24 Z1627 24),(R Z6650 u64 64),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2574 u122 122),Z7612,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3620⟩,⟨⟨Z1100,(R Z5685 u126 126),Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z6870,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2754,(R (R Z4200 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4378 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z5716 u96 96),Z1131,Z1131⟩,⟨Z1986,(R Z6916 u64 64),Z1986,Z1986⟩,Z2796⟩,⟨⟨Z244,(R Z5202 u79 79),Z244,Z244⟩,⟨(R u58 (R u26 Z1325 26) 58),(R Z5807 u112 112),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R Z2206 u122 122),Z7141,(R Z2206 u122 122),(R Z2206 u122 122)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z5353 u96 96),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1517,Z6306,Z1517,Z1517⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7449,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3357⟩,⟨⟨(R u24 Z994 24),(R (R Z5548 u87 87) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1781,Z6755,Z1781,Z1781⟩,⟨Z2652,Z7735,Z2652,Z2652⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4506 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1154 24),(R (R Z5745 u112 112) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2026,(R Z6958 u64 64),Z2026,Z2026⟩,(R Z2836 u87 87)⟩,⟨⟨Z320,(R (R Z5248 u79 79) u96 96),Z320,Z320⟩,⟨Z1394,Z5857,Z1394,Z1394⟩,⟨(R u107 Z2233 107),(R Z7201 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3100 u122 122)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5392 u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1573,Z6414,Z1573,Z1573⟩,⟨(R u113 Z2508 113),Z7497,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z1023,(R Z5571 u87 87),Z1023,Z1023⟩,⟨Z1853,Z6811,Z1853,Z1853⟩,⟨Z2674,Z7782,Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4576 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1212 24),(R Z5767 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2056 8),(R Z7000 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2871⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5274 u79 79) u96 96),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u26 Z1426 26),Z5994,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2276 107),Z7251,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u58 Z3176 58)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5467 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,Z6578,Z1589,Z1589⟩,⟨(R u58 (R u49 Z2527 49) 58),Z7588,(R u58 (R u49 Z2527 49) 58),(R u58 (R u49 Z2527 49) 58)⟩,Z3574⟩,⟨⟨Z1067,Z5657,Z1067,Z1067⟩,⟨Z1885,Z6849,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7829 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4688 u126 126),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1304 u90 90),(R Z5783 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R Z7026 u64 64),Z2087,Z2087⟩,(R Z2942 u122 122)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5304 u79 79) u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1494,Z6078,Z1494,Z1494⟩,⟨(R u109 Z2320 109),Z7403,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3260⟩,⟨⟨Z941,(R Z5529 u87 87),Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6700 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7618,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨Z1104,Z5692,Z1104,Z1104⟩,⟨Z1944,(R Z6880 u64 64),Z1944,Z1944⟩,Z2760,(R (R Z4216 u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4240 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1109 24),(R (R Z5700 u112 112) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1966,Z6893,Z1966,Z1966⟩,Z2773⟩,⟨⟨(R u1 Z211 1),(R Z4716 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1313 26),(R (R Z5788 u96 96) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7073,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u58 (R u26 Z2962 26) 58)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5312 u79 79) u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1501,Z6140,Z1501,Z1501⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z970,(R (R Z5537 u87 87) u112 112),Z970,Z970⟩,⟨Z1731,Z6723,Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7690,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4412 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R Z5730 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1992,Z6938,Z1992,Z1992⟩,Z2811⟩,⟨⟨(R u78 Z281 78),(R (R Z5224 u79 79) u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1365,(R Z5828 u112 112),Z1365,Z1365⟩,⟨(R u43 Z2218 43),Z7158,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3047⟩,⟨⟨(R u45 Z634 45),Z5370,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1524 26),Z6326,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7456,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3388⟩,⟨⟨(R u24 Z1000 24),(R Z5556 u87 87),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1815 107),Z6784,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,Z7744,Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R Z5755 u96 96),Z1160,Z1160⟩,⟨Z2038,Z6964,Z2038,Z2038⟩,Z2841⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5258 u79 79) u96 96),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1408,(R Z5862 u126 126),Z1408,Z1408⟩,⟨(R u107 Z2239 107),Z7218,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨(R u78 Z715 78),Z5416,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1578,Z6434,Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨Z1031,(R Z5576 u87 87),Z1031,Z1031⟩,⟨Z1864,Z6829,Z1864,Z1864⟩,⟨Z2679,Z7788,Z2679,Z2679⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4588 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5772 u96 96) u126 126),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2061,Z7006,Z2061,Z2061⟩,Z2880⟩,⟨⟨(R u65 Z446 65),(R Z5284 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1459 76),Z6012,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2301 45),Z7261,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,Z5485,Z883,Z883⟩,⟨Z1611,Z6588,Z1611,Z1611⟩,⟨(R u49 Z2532 49),Z7599,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩,⟨⟨Z1093,(R Z5666 u96 96),Z1093,Z1093⟩,⟨Z1890,(R Z6855 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z7839 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4248 u79 79) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z5708 u96 96),Z1113,Z1113⟩,⟨Z1973,Z6904,Z1973,Z1973⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z226 65),Z4728,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u58 (R u26 Z1317 26) 58),Z5799,(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7098,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u76 Z599 76),(R (R Z5330 u87 87) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1507,Z6174,Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z7435,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z985 u87 87),(R Z5541 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,Z6738,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z7701,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4416 u87 87) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z5736 u126 126),Z1146,Z1146⟩,⟨Z1996,Z6942,Z1996,Z1996⟩,Z2818⟩,⟨⟨(R u78 Z293 78),(R (R Z5229 u79 79) u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1374,Z5842,Z1374,Z1374⟩,⟨(R u43 Z2224 43),Z7191,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3083⟩,⟨⟨(R u109 Z664 109),(R Z5379 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1532 26),Z6336,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7462,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3462⟩,⟨⟨Z1005,(R (R Z5561 u87 87) u112 112),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z6792 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,Z7773,Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4552,Z88,Z88⟩,⟨(R u24 Z1203 24),(R (R Z5759 u96 96) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2047,(R Z6970 u64 64),Z2047,Z2047⟩,(R u24 Z2850 24)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5266 u79 79) u126 126),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1412,Z5870,Z1412,Z1412⟩,⟨(R u43 Z2243 43),Z7238,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z747 u16 16),(R Z5425 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,Z6494,Z1582,Z1582⟩,⟨(R u113 Z2518 113),Z7536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R Z1038 u88 88),(R (R Z5580 u87 87) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1875,Z6840,Z1875,Z1875⟩,⟨(R u49 Z2687 49),(R Z7795 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4648,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1255 26),(R Z5776 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u8 Z2065 8),Z7012,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5291 u79 79),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1468,Z6042,Z1468,Z1468⟩,⟨(R u45 Z2312 45),Z7266,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3239⟩,⟨⟨Z925,Z5498,Z925,Z925⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R Z6599 u64 64),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2554 113),(R Z7604 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨(R u24 Z1097 24),(R Z5671 u96 96),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u109 Z1918 109),(R Z6862 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2748,(R Z7847 u64 64),Z2748,Z2748⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4296 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z5713 u96 96),Z1127,Z1127⟩,⟨Z1983,Z6909,Z1983,Z1983⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z5196 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u58 (R u26 Z1322 26) 58),Z5804,(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R Z2202 u122 122),Z7138,(R Z2202 u122 122),(R Z2202 u122 122)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u76 Z605 76),(R Z5337 u87 87),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1514,(R Z6232 u64 64),Z1514,Z1514⟩,⟨(R u45 Z2337 45),Z7444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3322⟩,⟨⟨(R u24 Z990 24),(R (R Z5545 u87 87) u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1778,(R Z6747 u64 64),Z1778,Z1778⟩,⟨Z2649,Z7714,Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4490,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1151 24),Z5740,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2021,Z6952,Z2021,Z2021⟩,Z2830⟩,⟨⟨(R u8 Z308 8),(R (R (R Z5233 u79 79) u87 87) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,(R Z5854 u112 112),Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z7195,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3096⟩,⟨⟨(R u78 Z702 78),Z5384,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1553 78),Z6366,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2505 49),(R Z7478 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨Z1017,(R Z5568 u87 87),Z1017,Z1017⟩,⟨Z1849,Z6801,Z1849,Z1849⟩,⟨Z2671,Z7778,Z2671,Z2671⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5764 u96 96),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2051,Z6993,Z2051,Z2051⟩,Z2867⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5271 u79 79) u96 96),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 Z1417 26),Z5978,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2270 107),(R Z7247 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5448,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R Z6568 u64 64),Z1586,Z1586⟩,⟨(R u58 (R u49 Z2524 49) 58),Z7578,(R u58 (R u49 Z2524 49) 58),(R u58 (R u49 Z2524 49) 58)⟩,Z3547⟩,⟨⟨Z1063,(R (R Z5586 u87 87) u126 126),Z1063,Z1063⟩,⟨Z1882,Z6844,Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z7807 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3861⟩⟩,⟨⟨⟨Z177,Z4682,Z177,Z177⟩,⟨Z1293,(R (R Z5780 u96 96) u112 112),Z1293,Z1293⟩,⟨Z2076,(R Z7021 u64 64),Z2076,Z2076⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z503 78),(R (R Z5301 u79 79) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1489,Z6058,Z1489,Z1489⟩,⟨(R u109 Z2316 109),(R Z7289 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3250⟩,⟨⟨(R Z933 u90 90),(R Z5525 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u24 Z1630 24),(R Z6652 u64 64),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2575,Z7613,Z2575,Z2575⟩,Z3632⟩,⟨⟨Z1101,Z5687,Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z6871,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2756,(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4382 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5718,Z1138,Z1138⟩,⟨Z1988,Z6933,Z1988,Z1988⟩,Z2797⟩,⟨⟨Z247,(R Z5205 u79 79),Z247,Z247⟩,⟨(R u58 (R u26 Z1326 26) 58),(R Z5812 u126 126),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u43 Z2210 43),Z7142,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5360,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1518,Z6310,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7452 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3372⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1782,Z6758,Z1782,Z1782⟩,⟨Z2653,Z7736,Z2653,Z2653⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1155 24),(R Z5746 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2028,Z6960,Z2028,Z2028⟩,(R Z2837 u87 87)⟩,⟨⟨Z326,(R Z5252 u79 79),Z326,Z326⟩,⟨Z1395,(R Z5858 u126 126),Z1395,Z1395⟩,⟨(R u107 Z2234 107),Z7206,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5393,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1574,Z6416,Z1574,Z1574⟩,⟨(R u113 Z2509 113),(R Z7500 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨Z1024,(R (R Z5572 u87 87) u112 112),Z1024,Z1024⟩,⟨Z1856,Z6812,Z1856,Z1856⟩,⟨Z2675,Z7783,Z2675,Z2675⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4578 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5768 u96 96),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2057,Z7002,Z2057,Z2057⟩,Z2872⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u26 Z1428 26),Z5996,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7253,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5471 u96 96) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,Z6580,Z1590,Z1590⟩,⟨(R u49 Z2528 49),Z7589,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩,⟨⟨Z1077,(R Z5661 u126 126),Z1077,Z1077⟩,⟨Z1886,Z6850,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z7833,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4690,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1305 u90 90),(R (R Z5784 u96 96) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2097 u72 72) u112 112),Z7027,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R u58 Z2949 58)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z5305 u79 79) u112 112) u126 126),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1497,(R Z6098 u64 64),Z1497,Z1497⟩,⟨(R u109 Z2321 109),Z7406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3261⟩,⟨⟨Z957,(R (R Z5530 u87 87) u126 126),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6713,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7622 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩,⟨⟨Z1105,(R Z5693 u112 112),Z1105,Z1105⟩,⟨Z1955,(R Z6882 u64 64),Z1955,Z1955⟩,Z2763,(R Z4220 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23765 ok23765)
