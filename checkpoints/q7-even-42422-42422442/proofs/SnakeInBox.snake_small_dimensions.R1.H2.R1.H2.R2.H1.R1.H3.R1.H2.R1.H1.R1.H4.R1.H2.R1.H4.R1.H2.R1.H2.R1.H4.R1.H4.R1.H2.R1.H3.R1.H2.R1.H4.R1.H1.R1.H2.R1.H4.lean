import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s17099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927836086473179180) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 765703206855852070) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 100949364644899552838074382) (lf 3490079)) (node (node (lf 2885787659) (lf 1116994970625966138) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 6789194546121779052586) (lf 35737416622097) (lf 35737416622097)) (lf 1585320401457315920) (lf 3195235)) (node (node (lf 6493974569610265067656) (lf 87970057519112) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711622839) (lf 16712016073) (lf 107214598307894)) (node (node (lf 106113677910169) (lf 7674611223571009454092) (lf 106113677910169) (lf 106113677910169)) (lf 869299194036617376) (lf 16577880247) (lf 79173293539344))) (node (node (node (lf 7158066364012550996100) (lf 900814489917128748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 855780696961564720) (lf 59927477723179) (lf 59927477723179)) (lf 53331750395921) (lf 3211569)) (node (node (lf 11611021453) (lf 105561572671552) (lf 11611021453) (lf 11611021453)) (node (lf 12953460881) (lf 1098971775351881770) (lf 12953460881) (lf 12953460881)) (lf 1925315) (lf 3482023)) (node (node (lf 1253525) (lf 7674647250169005228040) (lf 1253525) (lf 1253525)) (lf 34638710399019) (lf 15906676909) (lf 109964250021960)) (node (node (lf 10773348923200854310916) (lf 8707691942095406694412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125357547602052) (lf 8389615677) (lf 900803493190025240))) (node (node (node (lf 11074117765) (lf 102262903357486) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 765702100633337892) (lf 130303739125925) (lf 130303739125925)) (lf 974871) (lf 3244349)) (node (node (lf 927828394321764486) (lf 109959619510344) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416491669) (lf 8781505959779352690736) (lf 12416491669) (lf 12416491669)) (lf 16443613413) (lf 3506559)) (node (node (lf 31337759285257) (lf 8781587002582412951560) (lf 31337759285257) (lf 31337759285257)) (lf 35738356146207) (lf 16040730801) (lf 10939777120)) (node (node (lf 1035927981061849222) (lf 747675607495917582) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 57729796874249) (lf 8120967233) (lf 83569326850072))) (node (node (node (lf 40133315338247) (lf 864791190456238134) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026184060967) (lf 1071946878650122276) (lf 61026184060967) (lf 61026184060967)) (lf 8120901705) (lf 3391829)) (node (node (lf 10035389090457605750792) (lf 8456732756) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642841255) (lf 1062953972912341052) (lf 105015642841255) (lf 105015642841255)) (lf 16577781927) (lf 107212987695134)) (node (node (lf 34636696870935) (lf 6272631652368769122316) (lf 34636696870935) (lf 34636696870935)) (lf 105565935550622) (lf 2007157) (lf 79171280027664)) (node (node (lf 15637717129) (lf 1098956382189092878) (lf 15637717129) (lf 15637717129)) (lf 5302231115) (lf 3244301) (lf 9150485867354883948574)))) (node (node (node (node (lf 155659) (lf 94566456082476) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 792727003643379754) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 130855844044998) (lf 3227941)) (node (node (lf 11476770955) (lf 9150485886046581620800) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227842879504) (lf 8560081977201117233194) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 942183) (lf 3211625)) (node (node (lf 7674638256168252833928) (lf 747672308961034248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711622839) (lf 1925227) (lf 107214866989114)) (node (node (lf 12953329809) (lf 9002776796880513089548) (lf 12953329809) (lf 12953329809)) (lf 1630403) (lf 8121131065) (lf 1116971880478933008))) (node (node (node (lf 4630585349) (lf 94564443062316) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 1071953479075741744) (lf 59926672416805) (lf 59926672416805)) (lf 14027399313) (lf 3195187)) (node (node (lf 25840603766799) (lf 1116998269026631744) (lf 25840603766799) (lf 25840603766799)) (node (lf 11289920813158002606098) (lf 7010591507102250238000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852597349) (lf 3342709)) (node (node (lf 3691241495) (lf 882780298319200264) (lf 3691241495) (lf 3691241495)) (lf 105015911276715) (lf 69826438094895) (lf 13087244364)) (node (node (lf 15369347237) (lf 1044912086343712780) (lf 15369347237) (lf 15369347237)) (lf 13893181639) (lf 68727329366077) (lf 837753100017549336))) (node (node (node (lf 1105927) (lf 105561438289966) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 792723698397610020) (lf 130303739076749) (lf 130303739076749)) (lf 1777815) (lf 3227973)) (node (node (lf 26939175854093) (lf 136347495694412) (lf 26939175854093) (lf 26939175854093)) (node (lf 134152768077988) (lf 8781713125362212110384) (lf 134152768077988) (lf 134152768077988)) (lf 16443547813) (lf 878307490117713936)) (node (node (lf 6789122479188201341064) (lf 6493893502061884063756) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823216705583) (lf 15638077617) (lf 10939777148)) (node (node (lf 15637733541) (lf 6789194530728616263694) (lf 15637733541) (lf 15637733541)) (lf 114912455614601) (lf 3195139) (lf 83571340214296))) (node (node (node (lf 9740205143286557491204) (lf 100063880413238) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770743847) (lf 765703200144965670) (lf 34637770743847) (lf 34637770743847)) (lf 14564270233) (lf 3424599)) (node (node (lf 97316511015053) (lf 136347898577016) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 1062957271447273532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1621361843598311524) (lf 878304193461829676)) (node (node (lf 10551960982613777367054) (lf 7674584201973245181964) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4362592305) (lf 13724936101522781798484) (lf 837748703984304144)) (node (node (lf 1044936280432230564) (lf 792721505279934484) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 59928820162573) (lf 3178773) (lf 86869874933790)))) (node (node (node (node (lf 1204357) (lf 819749698637578284) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 882798996190953514) (lf 26941055131685) (lf 26941055131685)) (lf 1712209) (lf 3211559)) (node (node (lf 9887652990688889487364) (lf 105561438388288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 801734196187250730) (lf 12953460909) (lf 12953460909)) (lf 1892581) (lf 3342697)) (node (node (lf 1220629) (lf 7010528434717234380808) (lf 1220629) (lf 1220629)) (lf 16711688377) (lf 16040960235) (lf 105564055797824)) (node (node (lf 352291) (lf 7231916387398939181068) (lf 352291) (lf 352291)) (lf 97926681115943860034904130) (lf 1121531563521933528) (lf 1116971880881782800))) (node (node (node (lf 2483200005) (lf 94566322176044) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 107762877497404) (lf 33538124849165) (lf 33538124849165)) (lf 12544308436063486623812) (lf 3424567)) (node (node (lf 87420906365067) (lf 1117002666804346952) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 855780690384879664) (lf 16308953267) (lf 16308953267)) (lf 7315693637) (lf 3187075)) (node (node (lf 10268893319) (lf 1071931485487333384) (lf 10268893319) (lf 10268893319)) (lf 35738222026797) (lf 16040943823) (lf 113262784921678)) (node (node (lf 15369347237) (lf 8707908114877520871436) (lf 15369347237) (lf 15369347237)) (lf 13893165191) (lf 8523849825) (lf 864774699660869656))) (node (node (node (lf 2617434119) (lf 136347495596078) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 828752495416639524) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135254427353238) (lf 3424585)) (node (node (lf 44533509398543) (lf 136347898544204) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 882806686598266936) (lf 1499191) (lf 1499191)) (lf 7047274567) (lf 878307490654584856)) (node (node (lf 7969822190145161576584) (lf 6272559594774731063308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823216672799) (lf 130857723101360) (lf 684626316519211024)) (node (node (lf 12416508041) (lf 8781442890692871716878) (lf 12416508041) (lf 12416508041)) (lf 128106595131529) (lf 3318163) (lf 774706003769131038))) (node (node (node (lf 13490004101) (lf 100064014860342) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810447) (lf 855775192826740774) (lf 61026049810447) (lf 61026049810447)) (lf 1007691) (lf 3391835)) (node (node (lf 97317584773263) (lf 6493884492663606050824) (lf 97317584773263) (lf 97317584773263)) (node (lf 1515577) (lf 1071971067906097212) (lf 1515577) (lf 1515577)) (lf 1621361843598295112) (lf 107213927219244)) (node (node (lf 87971601760398) (lf 6494001588452941152268) (lf 87971601760398) (lf 87971601760398)) (lf 4362543153) (lf 136355885498596) (lf 864770301748576272)) (node (node (lf 1044936280432214152) (lf 765693304540315668) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 12249124497688531386380) (lf 3326229) (lf 86869875097630)))) (node (node (node (node (lf 1597575) (lf 864785691555921964) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 1098971778305130538) (lf 33538124898341) (lf 33538124898341)) (lf 44535523123217) (lf 3195179)) (node (node (lf 9731940491) (lf 927847084810944576) (lf 9731940491) (lf 9731940491)) (node (lf 11879686289) (lf 936842186350624810) (lf 11879686289) (lf 11879686289)) (lf 1925351) (lf 3342701)) (node (node (lf 1243039678253408260) (lf 7010555456314998652936) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 136902151184537) (lf 68726792233005) (lf 107215269625920)) (node (node (lf 1400995) (lf 9002803818478277361676) (lf 1400995) (lf 1400995)) (lf 125357748953282) (lf 1121530463204868280) (lf 774702704428941336))) (node (node (node (lf 10000343173) (lf 94566456492076) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 134151156957244) (lf 97318390292645) (lf 97318390292645)) (lf 729159) (lf 3326265)) (node (node (lf 711647915559436422) (lf 109959485063240) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416606373) (lf 1062946276330930224) (lf 12416606373) (lf 12416606373)) (lf 15906709733) (lf 3383707)) (node (node (lf 10671546503) (lf 7674728314962298044424) (lf 10671546503) (lf 10671546503)) (lf 1423172670715281452) (lf 16040960209) (lf 136350381572192)) (node (node (lf 10847144907794593103878) (lf 87970460172302) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535120453641) (lf 8523620417) (lf 900803496814116888))) (node (node (node (lf 10134610055) (lf 8456503342) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 882795691481989156) (lf 26941189349391) (lf 26941189349391)) (lf 5973385241) (lf 3359055)) (node (node (lf 44533509398537) (lf 113258154393678) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 8707718987882426777656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257831) (lf 819744752982736926)) (node (node (lf 1319061) (lf 765699906978791436) (lf 1319061) (lf 1319061)) (lf 106115691372703) (lf 7852679219) (lf 7084324422609508073488)) (node (node (lf 11879620745) (lf 936826793187835918) (lf 11879620745) (lf 11879620745)) (lf 8560226109437932765320) (lf 3293449) (lf 7379562407478526738462))) (node (node (node (lf 13490135177) (lf 1116994970223116346) (lf 13490135177) (lf 13490135177)) (node (lf 61027123585039) (lf 1062940778772791334) (lf 61027123585039) (lf 61027123585039)) (lf 794719) (lf 3440993)) (node (node (lf 114908697043081) (lf 7674485120582419595272) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405189058732695576) (lf 1071986461069115452) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 16712016103) (lf 13087244334)) (node (node (lf 104464276177038) (lf 6567806579146423091212) (lf 104464276177038) (lf 104464276177038)) (lf 869299194036617376) (lf 7986798647) (lf 900799098767605776)) (node (node (lf 90067113590792198824411146) (lf 765702107344224292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 100949364644900102929465414) (lf 3359007) (lf 819749693805674540))))) (node (node (node (node (node (lf 90119) (lf 94564442816556) (lf 90119) (lf 90119)) (node (lf 129205167022219) (lf 792724804620124198) (lf 129205167022219) (lf 129205167022219)) (lf 114912858267791) (lf 3522847)) (node (node (lf 5033271307) (lf 102263038115898) (lf 5033271307) (lf 5033271307)) (node (lf 35737416605713) (lf 792726996932493354) (lf 35737416605713) (lf 35737416605713)) (lf 843877) (lf 3260771)) (node (node (lf 7674638247921714299016) (lf 936836692550746120) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953526455) (lf 2040041) (lf 107214598553654)) (node (node (lf 106113677910161) (lf 8560054939110678544396) (lf 106113677910161) (lf 106113677910161)) (lf 106115221553312) (lf 16577781943) (lf 79171280338960))) (node (node (node (lf 872488965) (lf 900814491796176940) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 882802294725836848) (lf 59926403964941) (lf 59926403964941)) (lf 53331750363153) (lf 3244337)) (node (node (lf 11610988677) (lf 1116998268757999680) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 801737494722134064) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 3178869)) (node (node (lf 1220741) (lf 828737102253850632) (lf 1220741) (lf 1220741)) (lf 33539064487979) (lf 130307833233580) (lf 109964250038344)) (node (node (lf 1315106069256880132) (lf 855760899175579660) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1630279) (lf 8389566573) (lf 83569326538776))) (node (node (node (lf 13221601413) (lf 102263037575214) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 7674611236765148987428) (lf 130303739125901) (lf 130303739125901)) (lf 103367511432038938879508502) (lf 3350935)) (node (node (lf 927828394254614662) (lf 6443139148) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443187365) (lf 9002866888664269963312) (lf 16443187365) (lf 16443187365)) (lf 15906676933) (lf 3539327)) (node (node (lf 10330573011789929414664) (lf 9002947931467330224136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 69823350956079) (lf 15906709713) (lf 13087260768)) (node (node (lf 11879637157) (lf 8707610878401625505806) (lf 11879637157) (lf 11879637157)) (lf 99135164195684672269221896) (lf 1729450434685042752) (lf 1116976278525345816))) (node (node (node (lf 40133852274697) (lf 864791192335286326) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637904994319) (lf 7231979450987862016036) (lf 34637904994319) (lf 34637904994319)) (lf 5973286937) (lf 3473749)) (node (node (lf 10035389090457605734408) (lf 136347764326496) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015642742935) (lf 1071961172301299772) (lf 105015642742935) (lf 105015642742935)) (lf 15503777959) (lf 89620801880094)) (node (node (lf 10551960965571011592206) (lf 6493992581253686394892) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 105015844192414) (lf 68727597867093) (lf 79173159075856)) (node (node (lf 12416589961) (lf 8781505941087655018510) (lf 12416589961) (lf 12416589961)) (lf 44535388921869) (lf 3375377) (lf 900806795349000222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749695282135084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 801734202898137130) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 114363102445710) (lf 3309861)) (node (node (lf 11476787339) (lf 900825486912454720) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132681342992) (lf 8707655929791062081578) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 942187) (lf 3228009)) (node (node (lf 3422724115) (lf 7674593206973476683784) (lf 3422724115) (lf 3422724115)) (lf 136901614297241) (lf 7449976939) (lf 900827140743299136)) (node (node (lf 864779649745617040) (lf 6567833600744187363340) (lf 864779649745617040) (lf 864779649745617040)) (lf 1613893) (lf 66528306077753) (lf 79173159485456))) (node (node (node (lf 1409392645) (lf 94566456328236) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 1098975076840013872) (lf 33538393350157) (lf 33538393350157)) (lf 114912791167120) (lf 3227955)) (node (node (lf 43432789811215) (lf 1116998269160849472) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920815357025861650) (lf 7231952435987167510576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047258181) (lf 3252619)) (node (node (lf 3691175943) (lf 936823494652952584) (lf 3691175943) (lf 3691175943)) (lf 12752216242) (lf 13503584176538450182222) (lf 13087260748)) (node (node (lf 1351813) (lf 1062926485121630220) (lf 1351813) (lf 1351813)) (lf 15503794375) (lf 8523800687) (lf 837753101896597528))) (node (node (node (lf 1006706695) (lf 105561572507694) (lf 1006706695) (lf 1006706695)) (node (lf 792728653582860428) (lf 7231916400593078714404) (lf 792728653582860428) (lf 792728653582860428)) (lf 2023623) (lf 3342661)) (node (node (lf 44531361898509) (lf 8322285644) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152768077972) (lf 936846584397135922) (lf 134152768077972) (lf 134152768077972)) (lf 15369543845) (lf 107212048171024)) (node (node (lf 7969714099905612644488) (lf 639588116927201292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705567) (lf 130857723298000) (lf 13087260796)) (node (node (lf 12416589991) (lf 792711603769704462) (lf 12416589991) (lf 12416589991)) (lf 119311039013061) (lf 3219847) (lf 1116976278794076184))) (node (node (node (lf 84122371432583) (lf 100064014630966) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 792724797909237798) (lf 25841409253391) (lf 25841409253391)) (lf 16711884953) (lf 3473751)) (node (node (lf 114908697059469) (lf 96762593771568) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 1071964470836232252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1621353597059760200) (lf 94563100622883)) (node (node (lf 86441664369572064459407374) (lf 8560027917512914272268) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35738222010417) (lf 13724936103172250566740) (lf 864770299735310352)) (node (node (lf 1044931881714614408) (lf 87970862825492) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 59928551661581) (lf 3195157) (lf 86869874999326)))) (node (node (node (node (lf 1597573) (lf 837764095133827116) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 1044928582776586282) (lf 33538393350187) (lf 33538393350187)) (lf 44535523156041) (lf 3227943)) (node (node (lf 9887797105876965343236) (lf 105561572606016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450157) (lf 828755793951522858) (lf 1450157) (lf 1450157)) (lf 1925349) (lf 3178861)) (node (node (lf 46730922074117) (lf 7674611221371986198536) (lf 46730922074117) (lf 46730922074117)) (lf 2039993) (lf 15906726059) (lf 107215269396544)) (node (node (lf 417827) (lf 8560081960708442816524) (lf 417827) (lf 417827)) (lf 97926681079912863791333380) (lf 1121531563521933496) (lf 79173293932560))) (node (node (node (lf 4630683653) (lf 94566456393772) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 127554087092284) (lf 59927477723173) (lf 59927477723173)) (lf 12544182333624451366932) (lf 3178809)) (node (node (lf 113809185431691) (lf 109959484899400) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550824083) (lf 882802288551755824) (lf 12550824083) (lf 12550824083)) (lf 7315693605) (lf 3219847)) (node (node (lf 12282175639) (lf 7231979435594699227144) (lf 12282175639) (lf 12282175639)) (lf 68723839311931) (lf 16040911055) (lf 13087014996)) (node (node (lf 56628540137479) (lf 666610814203101198) (lf 56628540137479) (lf 56628540137479)) (lf 8486430125394151096454) (lf 8523849793) (lf 864774699795087384))) (node (node (node (lf 9597689991) (lf 8322187310) (lf 9597689991) (lf 9597689991)) (node (lf 1062946280693858444) (lf 7010591500505180471332) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510288981) (lf 3375437)) (node (node (lf 26939175837705) (lf 8456732748) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 936849882932019256) (lf 31339772796967) (lf 31339772796967)) (lf 7047274535) (lf 107212585041944)) (node (node (lf 7969822190145161560200) (lf 6493920523659648335884) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823216607263) (lf 130857454665904) (lf 684626316653428752)) (node (node (lf 15637880999) (lf 801718803024461838) (lf 15637880999) (lf 15637880999)) (lf 128107132035209) (lf 3350935) (lf 774706005648179230))) (node (node (node (lf 10268844169) (lf 864793388674187322) (lf 10268844169) (lf 10268844169)) (node (lf 34637770711055) (lf 882796790993616934) (lf 34637770711055) (lf 34637770711055)) (lf 614427) (lf 3318163)) (node (node (lf 114909770817679) (lf 630578718649188360) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737953558553) (lf 1062977062656868412) (lf 35737953558553) (lf 35737953558553)) (lf 16712016103) (lf 107213927465004)) (node (node (lf 104464343359638) (lf 747674507984289804) (lf 104464343359638) (lf 104464343359638)) (lf 106115691389089) (lf 8523817079) (lf 900799096754339856)) (node (node (lf 1400875) (lf 792714902304587796) (lf 1400875) (lf 1400875)) (lf 12249124497688531337228) (lf 3375385) (lf 1116979577328959518)))) (node (node (node (node (lf 1204363) (lf 864785692898099244) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 801737501433020464) (lf 24741897609229) (lf 24741897609229)) (lf 53331750412305) (lf 3244331)) (node (node (lf 11610988683) (lf 105559559405632) (lf 11610988683) (lf 11610988683)) (node (lf 12953460881) (lf 1044928579018129450) (lf 12953460881) (lf 12953460881)) (lf 1990887) (lf 3162479)) (node (node (lf 10268876947) (lf 7231916385199915925512) (lf 10268876947) (lf 10268876947)) (lf 16711622809) (lf 13429788191944845590572) (lf 105564056043584)) (node (node (lf 1466531) (lf 801717703512834060) (lf 1466531) (lf 1466531)) (lf 109964384813188) (lf 8523849851) (lf 774702705234247704))) (node (node (node (lf 11074084997) (lf 1116987273910353964) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 882809991307231294) (lf 97318390292621) (lf 97318390292621)) (lf 729111) (lf 3391803)) (node (node (lf 7600770206283894702214) (lf 109959619280968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187379) (lf 1071953475719888944) (lf 16443187379) (lf 16443187379)) (lf 16443580645) (lf 3408255)) (node (node (lf 12282224791) (lf 8707745983091911983112) (lf 12282224791) (lf 12282224791)) (lf 1423205656064114732) (lf 16040960177) (lf 136352529055840)) (node (node (lf 10847144912192639614982) (lf 6272631653468280750094) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 57729796874309) (lf 8389599329) (lf 83569326784536))) (node (node (node (lf 11208351879) (lf 136347764326446) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 936838887815741476) (lf 61026184060971) (lf 61026184060971)) (lf 6510288969) (lf 3408207)) (node (node (lf 10035389073414974177288) (lf 136347495694420) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 882809985133166652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16577847527) (lf 878301993499017246)) (node (node (lf 1319053) (lf 792721504743063564) (lf 1319053) (lf 1319053)) (lf 105015911309471) (lf 16443662515) (lf 774698307187736592)) (node (node (lf 15637815461) (lf 1044913185855340558) (lf 15637815461) (lf 15637815461)) (lf 8560262138234951729288) (lf 3326217) (lf 864777996316704798))) (node (node (node (lf 7379382255801213173892) (lf 102262903668794) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91276186993368266130636814) (lf 1071947978161750054) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 778319) (lf 3514795)) (node (node (lf 114909770817677) (lf 7674512142180183867400) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526455) (lf 7674728344649111994430) (lf 12953526455) (lf 12953526455)) (lf 16712016101) (lf 13087260718)) (node (node (lf 10805829785) (lf 6789167508031340363788) (lf 10805829785) (lf 10805829785)) (lf 106115624272048) (lf 16712130803) (lf 79171280273424)) (node (node (lf 90068884532267570048622626) (lf 792723705108496420) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 100948774286038799349235726) (lf 3408159) (lf 837764092583591980))))) (node (node (node (node (node (lf 155655) (lf 1116987273641312300) (lf 155655) (lf 155655)) (node (lf 837764100167843978) (lf 91270203015206) (lf 837764100167843978) (lf 837764100167843978)) (lf 131405666967695) (lf 3178789)) (node (node (lf 2885804043) (lf 900825483691229248) (lf 2885804043) (lf 2885804043)) (node (lf 11215908654132681342992) (lf 7231916403891613597738) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 876645) (lf 3342691)) (node (node (lf 7674638256168252850316) (lf 738665109706276872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106115288719513) (lf 1908937) (lf 107214866743354)) (node (node (lf 10805780625) (lf 8707628891700623392780) (lf 10805780625) (lf 10805780625)) (lf 565315) (lf 1117028513516142774) (lf 79173159387152))) (node (node (node (lf 1409359877) (lf 900814491930394668) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350181) (lf 1044931881311469616) (lf 33538393350181) (lf 33538393350181)) (lf 14027448521) (lf 3326257)) (node (node (lf 774698310208405636) (lf 105561438552128) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289668611578869858322) (lf 8707664940288851722288) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 8929278100447367282850) (lf 3195253)) (node (node (lf 2080579607) (lf 7231952413996934955016) (lf 2080579607) (lf 2080579607)) (lf 34638576115755) (lf 1957999) (lf 13086916684)) (node (node (lf 10773348923200854310916) (lf 882782497342455820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5302198343) (lf 8389566525) (lf 83571205586968))) (node (node (node (lf 13221666949) (lf 105559559241774) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 8707628904894762926116) (lf 97318390243469) (lf 97318390243469)) (lf 1777863) (lf 3547567)) (node (node (lf 1187857) (lf 8322187340) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 8560172052492199690288) (lf 16443023509) (lf 16443023509)) (lf 15906676901) (lf 3211649)) (node (node (lf 10330573028832560988180) (lf 6051171644292049518604) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 34638576148511) (lf 15906709681) (lf 136352529088632)) (node (node (lf 12416508069) (lf 765690006005432334) (lf 12416508069) (lf 12416508069)) (lf 99135754527527676485877768) (lf 3162371) (lf 1116976278525444120))) (node (node (node (lf 9739988966106397196292) (lf 864791192469504054) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61027123601455) (lf 8707908128071660404772) (lf 61027123601455) (lf 61027123601455)) (lf 8120901657) (lf 3359063)) (node (node (lf 79724190736521) (lf 136347898544224) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 936856480001851452) (lf 135802505322663) (lf 135802505322663)) (lf 9076870068535266164902) (lf 107212987924510)) (node (node (lf 10551960982613777399830) (lf 6789140486433576091660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1581121) (lf 13724936103172250681444) (lf 79173293293584)) (node (node (lf 15637880969) (lf 8781713106670514438158) (lf 15637880969) (lf 15637880969)) (lf 59928820162629) (lf 3457297) (lf 1116979577060163614)))) (node (node (node (node (lf 1106053) (lf 819749696624312364) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 828755800662409258) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 130855844044942) (lf 3326245)) (node (node (lf 1155085) (lf 900825487046672448) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430800) (lf 8781442906086034505770) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 942147) (lf 3260777)) (node (node (lf 12013707411) (lf 6494019600652427411464) (lf 12013707411) (lf 12013707411)) (lf 1581241) (lf 7315742763) (lf 107215269232704)) (node (node (lf 303139) (lf 6789194529629104635916) (lf 303139) (lf 303139)) (lf 46734412161093) (lf 8121032761) (lf 79173293703184))) (node (node (node (lf 2483134469) (lf 927836087681400876) (lf 2483134469) (lf 2483134469)) (node (lf 59927477755949) (lf 97867272781874) (lf 59927477755949) (lf 59927477755949)) (lf 696403) (lf 3277107)) (node (node (lf 43433863553039) (lf 105561572999232) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856883) (lf 8560118009296671146032) (lf 12550856883) (lf 12550856883)) (lf 7047258149) (lf 3424633)) (node (node (lf 10268893331) (lf 1044909887320457224) (lf 10268893331) (lf 10268893331)) (lf 12752216234) (lf 13503584176538450182190) (lf 113262784675918)) (node (node (lf 1876133) (lf 1071933684510588940) (lf 1876133) (lf 1876133)) (lf 13490512007) (lf 115457101795695841518534718) (lf 837753102030815256))) (node (node (node (lf 2617319431) (lf 109956800512046) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693907620) (lf 7674638258362913259556) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1630359) (lf 3375433)) (node (node (lf 26939175854089) (lf 8456503372) (lf 26939175854089) (lf 26939175854089)) (node (lf 134152365310100) (lf 8707800049377184710706) (lf 134152365310100) (lf 134152365310100)) (lf 1892455) (lf 107212048400400)) (node (node (lf 7969822190145161576596) (lf 8707502790911056789516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307647519) (lf 130857723297968) (lf 684626314640162832)) (node (node (lf 11879637129) (lf 7010555459613533536270) (lf 11879637129) (lf 11879637129)) (lf 128107132035269) (lf 3252619) (lf 1116976278928293912))) (node (node (node (lf 13490004103) (lf 1116992771468492854) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 8707655927592038826022) (lf 61026049810471) (lf 61026049810471)) (lf 136354006106264) (lf 3490135)) (node (node (lf 88520417992841) (lf 96763399077936) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076626847213796245654) (lf 1044949469739221052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13282196222757368004680) (lf 94568939356204)) (node (node (lf 105014166282383) (lf 8707601870102859120652) (lf 105014166282383) (lf 105014166282383)) (lf 4362575929) (lf 16712114419) (lf 9150449830861283524624)) (node (node (lf 1044936279761125512) (lf 738671706776043540) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 12249124497688531386436) (lf 3227925) (lf 1116979577060327454)))) (node (node (node (node (lf 1138823) (lf 9150422824656682041388) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1062942981286101034) (lf 26941055131661) (lf 26941055131661)) (lf 44535523155985) (lf 3326247)) (node (node (lf 81000834017446539126980612) (lf 927847082797678656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 855777391849996330) (lf 106114751766673) (lf 106114751766673)) (lf 1990885) (lf 3195245)) (node (node (lf 1243006692703223812) (lf 8781415865796572561416) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 16711622809) (lf 16040943787) (lf 1116999922857476160)) (node (node (lf 1351843) (lf 8707655913298387664908) (lf 1351843) (lf 1351843)) (lf 97926681115941660810297348) (lf 1121531563521802424) (lf 711652309645639704))) (node (node (node (lf 4630814725) (lf 1116987273641721900) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 129753110380604) (lf 59926403915789) (lf 59926403915789)) (lf 12544308436063486623764) (lf 3211577)) (node (node (lf 87420906365063) (lf 109959619117128) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308986035) (lf 936845484885508144) (lf 16308986035) (lf 16308986035)) (lf 7852564549) (lf 3416479)) (node (node (lf 10671546515) (lf 7674701293364533772296) (lf 10671546515) (lf 10671546515)) (lf 68723570860077) (lf 131407344877774) (lf 13087244372)) (node (node (lf 10846928735012479320070) (lf 765699907113009166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1646665) (lf 8523817057) (lf 900803494800850968))) (node (node (node (lf 11208302727) (lf 136347495694382) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 8707691955289546227748) (lf 26941189349415) (lf 26941189349415)) (lf 5973385289) (lf 3391821)) (node (node (lf 44531361882121) (lf 1117005965339394126) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 1062950674377441336) (lf 34638441930791) (lf 34638441930791)) (lf 7449927719) (lf 107212585271320)) (node (node (lf 3959676955) (lf 666609714691473420) (lf 3959676955) (lf 3959676955)) (lf 106115691405495) (lf 129757943038128) (lf 711647914283483152)) (node (node (lf 15637733513) (lf 828740400788733966) (lf 15637733513) (lf 15637733513)) (lf 8560262142083443769540) (lf 3178761) (lf 774706005782396958))) (node (node (node (lf 110511187435657) (lf 864793389479493690) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123585063) (lf 936839987327369254) (lf 61027123585063) (lf 61027123585063)) (lf 1007643) (lf 3375457)) (node (node (lf 88520417976457) (lf 7674476113383164837896) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136281) (lf 1071984262045827132) (lf 66524279136281) (lf 66524279136281)) (lf 1908967) (lf 13087014958)) (node (node (lf 104464343359630) (lf 8781397853597086302220) (lf 104464343359630) (lf 104464343359630)) (lf 106115691323553) (lf 8121147447) (lf 9150485859658302554128)) (node (node (lf 32438747504683) (lf 882786895388966932) (lf 32438747504683) (lf 32438747504683)) (lf 1695823) (lf 3408153) (lf 1116979577463177246)))) (node (node (node (node (lf 1597579) (lf 864785694777147436) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 828759099197292592) (lf 59926403964965) (lf 59926403964965)) (lf 53331750395977) (lf 3457327)) (node (node (lf 9731940485) (lf 1116998268757901376) (lf 9731940485) (lf 9731940485)) (node (lf 1581233) (lf 1062942977796046890) (lf 1581233) (lf 1581233)) (lf 1892547) (lf 3285391)) (node (node (lf 1220755) (lf 7674638242969750470664) (lf 1220755) (lf 1220755)) (lf 1531963) (lf 13429720636300764741676) (lf 107215269642304)) (node (node (lf 1351717) (lf 7674647252368028483596) (lf 1351717) (lf 1351717)) (lf 1026930679425286276) (lf 8389615675) (lf 774702707113295896))) (node (node (node (lf 13221568645) (lf 1116987274044571692) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 747687702123823140) (lf 130304007577771) (lf 130304007577771)) (lf 680007) (lf 3178813)) (node (node (lf 927820697673220230) (lf 1117002667073142856) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12013838485) (lf 1098975073886765104) (lf 12013838485) (lf 12013838485)) (lf 15638241477) (lf 3441023)) (node (node (lf 12282159239) (lf 8560226073697495678984) (lf 12282159239) (lf 12282159239)) (lf 1423205656265465900) (lf 16040927441) (lf 10939760736)) (node (node (lf 15503646887) (lf 738668408241160206) (lf 15503646887) (lf 15503646887)) (lf 44535120437257) (lf 8389599297) (lf 83571205832728))) (node (node (node (lf 13355835527) (lf 136347898544174) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994343) (lf 1044925280483246116) (lf 34637904994343) (lf 34637904994343)) (lf 8120967257) (lf 3457359)) (node (node (lf 82209907429028706310520840) (lf 8322285652) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015777091763) (lf 936853181466918972) (lf 105015777091763) (lf 105015777091763)) (lf 16040911047) (lf 878307491057238046)) (node (node (lf 1220749) (lf 87970325954572) (lf 1220749) (lf 1220749)) (lf 864796144299327646) (lf 16577880243) (lf 774698309066784784)) (node (node (lf 12416491657) (lf 1062927584633257998) (lf 12416491657) (lf 12416491657)) (lf 8560262142083443769480) (lf 3178765) (lf 864777998195752990))) (node (node (node (lf 1138699) (lf 102263037886522) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8781713119864653971494) (lf 1450033) (lf 1450033)) (lf 1040479) (lf 3539297)) (node (node (lf 114910844559501) (lf 765699906710355976) (lf 114910844559501) (lf 114910844559501)) (lf 1515703) (lf 1908965) (lf 878307492667850806)) (node (node (lf 10805829777) (lf 765688906493804556) (lf 10805829777) (lf 10805829777)) (lf 106115624272032) (lf 16712130791) (lf 1116971880478769168)) (node (node (lf 90068884478223274941366282) (lf 90170691387428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 100949364644900102929465358) (lf 3440927) (lf 864785690750468140))))) (node (node (node (node (node (lf 548871) (lf 94566321864748) (lf 548871) (lf 548871)) (node (lf 1053944578930204834) (lf 1071947981517602854) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 131405532684431) (lf 3195173)) (node (node (lf 9597722763) (lf 900825485033406528) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381430828) (lf 7674638261661448142890) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 876647) (lf 3178857)) (node (node (lf 7674638256168252850312) (lf 7674584199774221926408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136902151184567) (lf 16712016073) (lf 107214866972730)) (node (node (lf 12953329817) (lf 8781415867995595816972) (lf 12953329817) (lf 12953329817)) (lf 1614019) (lf 2039929) (lf 79173293604880))) (node (node (node (lf 2483101701) (lf 927836086473424940) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1062946279820984368) (lf 26941055082509) (lf 26941055082509)) (lf 14027448465) (lf 3162419)) (node (node (lf 1171471) (lf 105561572769856) (lf 1171471) (lf 1171471)) (node (lf 11289920815357227327522) (lf 828759092486406192) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 7315726437) (lf 3309941)) (node (node (lf 3691192343) (lf 7674674271766769500168) (lf 3691192343) (lf 3691192343)) (lf 94905178124558541550600218) (lf 69826438291503) (lf 13087014988)) (node (node (lf 1417381) (lf 936825693676208140) (lf 1417381) (lf 1417381)) (lf 6912794631) (lf 8389500989) (lf 83571339804696))) (node (node (node (lf 13221798021) (lf 1116998268757737518) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 6789194542823244169252) (lf 130304007577765) (lf 130304007577765)) (lf 2023641) (lf 3195205)) (node (node (lf 9346855575561) (lf 8456405068) (lf 9346855575561) (lf 9346855575561)) (node (lf 101167016476820) (lf 8781532981377116962864) (lf 101167016476820) (lf 101167016476820)) (lf 16443547845) (lf 878301992559493136)) (node (node (lf 10330573028832560988168) (lf 6124958620587021942796) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 34638576082975) (lf 15906513073) (lf 136352529105016)) (node (node (lf 11208532105) (lf 8707628892800135020558) (lf 11208532105) (lf 11208532105)) (lf 99135754527527676485861384) (lf 3187075) (lf 83571205996568))) (node (node (node (lf 9740205138888510980100) (lf 1116992771199860790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 6494019617145101828134) (lf 61026184060943) (lf 61026184060943)) (lf 16711885001) (lf 3408215)) (node (node (lf 88520417992845) (lf 8456732768) (lf 88520417992845) (lf 88520417992845)) (node (lf 7010591510958326464662) (lf 1044942872669356092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500755017) (lf 107212987940894)) (node (node (lf 10551960982613777399822) (lf 738667308729532428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4362592317) (lf 13724918087124272316500) (lf 837748703850086416)) (node (node (lf 828759099600830600) (lf 765699907515662356) (lf 828759099600830600) (lf 828759099600830600)) (lf 44535388872717) (lf 3522833) (lf 86869740716062)))) (node (node (node (node (lf 1138821) (lf 819749698503360556) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 93469226270762) (lf 1417261) (lf 1417261)) (lf 130855776862350) (lf 3162407)) (node (node (lf 42334217707533) (lf 105559559340096) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369129474381414416) (lf 9002803834970951778346) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 106994141370981130044981282) (lf 3309929)) (node (node (lf 97866602414227) (lf 765686707470549000) (lf 97866602414227) (lf 97866602414227)) (lf 12953526425) (lf 7449960491) (lf 107215269298240)) (node (node (lf 319523) (lf 792710504258076684) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 113643491687329514818043960) (lf 1116971880747565072))) (node (node (node (lf 4630618117) (lf 94564443127852) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 101165807665208) (lf 59926672416781) (lf 59926672416781)) (lf 64327135043605) (lf 3359031)) (node (node (lf 43433863667727) (lf 109957605851208) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 8707691961886615994416) (lf 12282388627) (lf 12282388627)) (lf 7852630117) (lf 3449251)) (node (node (lf 10671562903) (lf 1062924286098374664) (lf 10671562903) (lf 10671562903)) (lf 12550815914) (lf 13503516619794991923246) (lf 113262784905294)) (node (node (lf 11611185285) (lf 1098955282677465100) (lf 11611185285) (lf 11611185285)) (lf 15503843527) (lf 8523849849) (lf 864774697781821464))) (node (node (node (lf 2617368583) (lf 109957605818414) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907596) (lf 8707655926492527198244) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 2023575) (lf 3408201)) (node (node (lf 44531361898505) (lf 136347764326476) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152767963284) (lf 855785088431390776) (lf 134152767963284) (lf 134152767963284)) (lf 7449944167) (lf 107212048416784)) (node (node (lf 7969822186296669536392) (lf 8781289767206029213708) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216672815) (lf 1071986469257216176) (lf 9150269686876188377104)) (node (node (lf 15637815463) (lf 8707655914397899292686) (lf 15637815463) (lf 15637815463)) (lf 114912455598217) (lf 3285391) (lf 83571340443672))) (node (node (node (lf 84122371432581) (lf 1116992771602710582) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585067) (lf 828753594928267302) (lf 61027123585067) (lf 61027123585067)) (lf 680011) (lf 3539287)) (node (node (lf 114908697059465) (lf 6272523563778688778248) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 1062963868517138492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1621361843598311496) (lf 94568939520044)) (node (node (lf 105014031999119) (lf 6272640659568023879692) (lf 105014031999119) (lf 105014031999119)) (lf 4362575921) (lf 16712114405) (lf 864770301614358544)) (node (node (lf 1044936280432230536) (lf 6494019607249497178132) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 12248998395249496195084) (lf 3293461) (lf 86869740879902)))) (node (node (node (node (lf 1204359) (lf 837764097147093036) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 1071950180540858410) (lf 59926672416811) (lf 59926672416811)) (lf 53331750412361) (lf 3162411)) (node (node (lf 9887797121270128132100) (lf 927847084676726848) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 882798990016872490) (lf 12953460909) (lf 12953460909)) (lf 1876163) (lf 3244397)) (node (node (lf 1243039678052057092) (lf 792708305234821128) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 16711688377) (lf 1941613) (lf 105564056027200)) (node (node (lf 1368227) (lf 8781442889593360089100) (lf 1368227) (lf 1368227)) (lf 97926681115943859833552900) (lf 1121531562716496056) (lf 711652312464211992))) (node (node (node (lf 9463472261) (lf 94566322274348) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 130852622024764) (lf 59927477723149) (lf 59927477723149)) (lf 729171) (lf 3277113)) (node (node (lf 113810124972175) (lf 1117002666804510792) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 1044931877553012784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6778560549) (lf 3359103)) (node (node (lf 12282159251) (lf 8781505937789120135176) (lf 12282159251) (lf 12282159251)) (lf 68723839311917) (lf 16040960233) (lf 13087260756)) (node (node (lf 10847144912193109418018) (lf 792721504877281294) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 44535120453701) (lf 8523817025) (lf 900803496679899160))) (node (node (node (lf 13355786375) (lf 8322285614) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 855774093315112996) (lf 34637904994347) (lf 34637904994347)) (lf 8120901717) (lf 3457357)) (node (node (lf 44533509398541) (lf 113258019946574) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 1071957873766400056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040927463) (lf 107212585287704)) (node (node (lf 10805747853) (lf 738678309214519308) (lf 10805747853) (lf 10805747853)) (lf 106115691405471) (lf 1990771) (lf 774698303832293392)) (node (node (lf 12416589989) (lf 882783596854083598) (lf 12416589989) (lf 12416589989)) (lf 7969930299079227113608) (lf 3227913) (lf 9150404802561591132190))) (node (node (node (lf 13490069641) (lf 102263037722682) (lf 13490069641) (lf 13490069641)) (node (lf 61026049777679) (lf 1044926379994873894) (lf 61026049777679) (lf 61026049777679)) (lf 12765696389844098957338) (lf 3408225)) (node (node (lf 97316510998665) (lf 639585917903945736) (lf 97316510998665) (lf 97316510998665)) (node (lf 1405189058732695606) (lf 1099005860212703292) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 136904835915977) (lf 10939760686)) (node (node (lf 855771900802154638) (lf 6494019602851450667020) (lf 855771900802154638) (lf 855771900802154638)) (lf 106115288670369) (lf 8523800631) (lf 900799098633388048)) (node (node (lf 58827831894059) (lf 1062930883168141332) (lf 58827831894059) (lf 58827831894059)) (lf 61028197556295) (lf 3424537) (lf 86869875327006)))) (node (node (node (node (lf 1597587) (lf 864785694911365164) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 96767761154096) (lf 33538124898317) (lf 33538124898317)) (lf 44535388905489) (lf 3178801)) (node (node (lf 95117487743109) (lf 105561438453824) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450129) (lf 1071950177185005610) (lf 1450129) (lf 1450129)) (lf 1990891) (lf 3342703)) (node (node (lf 10268876933) (lf 8781442887394336833544) (lf 10268876933) (lf 10268876933)) (lf 34638710399027) (lf 15906726061) (lf 109964249792584)) (node (node (lf 1315106069726666786) (lf 828739301277106188) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 1026930679425286276) (lf 8523833403) (lf 774702707247513624))) (node (node (node (lf 10000375941) (lf 94566456721452) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 6494019616045590200356) (lf 95119232770189) (lf 95119232770189)) (lf 581655) (lf 3195197)) (node (node (lf 927828394321764490) (lf 1117002667207360584) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443138213) (lf 7231979457584931782704) (lf 16443138213) (lf 16443138213)) (lf 15638241445) (lf 3473791)) (node (node (lf 1253401) (lf 8707800026287440527368) (lf 1253401) (lf 1253401)) (lf 1564735) (lf 16040927409) (lf 13087244384)) (node (node (lf 127005875298439) (lf 8707601871202370748430) (lf 127005875298439) (lf 127005875298439)) (lf 57729259970569) (lf 8389402689) (lf 83571340050456))) (node (node (node (lf 1122313) (lf 8456732718) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 1062939679261163556) (lf 26941189316623) (lf 26941189316623)) (lf 6510288921) (lf 3375445)) (node (node (lf 10035389090457605750796) (lf 8456503380) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015777091751) (lf 1044939574134423612) (lf 105015777091751) (lf 105015777091751)) (lf 16040911015) (lf 89620801650718)) (node (node (lf 10738630796) (lf 1062937482385784844) (lf 10738630796) (lf 10738630796)) (lf 105565935583390) (lf 135256306770098) (lf 774698309201002512)) (node (node (lf 15637880997) (lf 1071934784022216718) (lf 15637880997) (lf 15637880997)) (lf 8560262142083443753096) (lf 3195149) (lf 864777998329970718))) (node (node (node (lf 1006739467) (lf 1116994970491748410) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 6567833617236861780010) (lf 26941189365777) (lf 26941189365777)) (lf 778271) (lf 3162467)) (node (node (lf 114909770817673) (lf 792721504474628104) (lf 114909770817673) (lf 114909770817673)) (lf 12416639129) (lf 16712016101) (lf 900827140072210486)) (node (node (lf 12953329823) (lf 7231889365801174908940) (lf 12953329823) (lf 12953329823)) (lf 106115624206496) (lf 16712130743) (lf 79173159321616)) (node (node (lf 90068884532266470469812234) (lf 1062939682751217700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 100949364644900102929432590) (lf 3473695) (lf 94563100639276))))))
set_option maxRecDepth 524288 in
private def p17099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x249c0038b0712260644376891d06d600140fe8003064206d219dc5c70c3e0a1a002c02b123a249c1b582d51216001c58389130322185c30c85c70b9618cc30882f7036a000c0028921057e16244a142d5800e00ac583892712160b4c490892b057e250c37685a5100d080e18e8202800b001c0158b071216244c0c886ed090e122426981fd127a186430d81df0b96173449386110c560b4c00281b4801717140054263800e244c015891d057224ac5848920800f00ac48e8007124e098c142c36b1255098e0d386ed005624740ca8263126a0a1448582d5002a022404588f5020623e406487570eb2099c4a0851509be081c1aa81c085ab0a1448581c9034e00ac0ca82090a2614542a7428584c624d40d38007124e065414282d312420ca41028263126a001c493828505a6248419482d1034e065400d82b7093e081a142c1a70dda00ac48e82850112022c47a810311f2032412f8756850b098c49a81a70dda00ac48e8195040a082428a894104c21ff41aa87f884cb016c10484990381098e0d386ed005624741328089011623d408188f90192098c3ab4265850a171c3078265034e1a9a132c007124e00ac48e85130a2a25042a782650392242c0c782d509aa06da142c1a70dda00ac48e81950c3e0a14143826508990a16376802b123a022404588f511f2098c06482848583099414342a7831e0b4c15340078582145400342c183be00ac00385130a9d001e00381a7063a065410340078ba2001c101c1c51216063c16182c1128623ec2ac810b0555001e0e2890b005624740ca800704be098447c8941011614540d38208800f001c101416f82de02e2003c1c5121618a42e58611031e077c49e84d30372013c47c808b000e18b42e786830c4e171c31e86ed032a12a42ac848f0a120824120892b127e16a419d46ed841e00ac48e8195125608ac109822d11ea244c49f808904711a9e0ca82088d4706fc1464397870a12d421783968d331ac431345d1857224822b4c569022e174435346858d661882309c5d30d311776358860e8b931734309456b891e174c34243df92262474583825705c224d2190c287037f183c358861e827b129401081bf094a00842c1813d05dd0c7e35986188057070c01542df864624aa152c321125508e62898208805700ac495405d82160a92015c02b126a15ac4a1805d063e0afc490405d847200ac16f89130ad6250c2e4890b03ae249c015893505aa15ac4a1818f0bba23ec04588f903b60afc027893d12420f7c085805c8b930654102848d857e0caa226c2090a2a250216fc1d7124e00ac49a890b05aa15ac4a1818f0bba23ec134832103b60afc49e892109a6042c0db805d8c920a92015c56b12861a8c495893f0056244c110850d1216063c2ee88fb03ae249c15f892102160b4c19182a50c56173430d82df03fd00ae2b589430d4624ac485818f0bba23ec11c81d7124e065402e81db057e24f4490810b05a6113403e808b011223e447a804f00560f7c30885cb0b9218a4005848d0551113647d89210216134c0c78209040a128428a831d12820a9431485cb0c2206dc1ef8277009223e4010810f089a05bc20480c280bb24fc0ca800f0082011c10488f5127214541f5823700ba2502351c92b0ad6250c264823903ae249c2a2893d1232163435189130dd7144c29146a38ad6250c485818f0bba23ec0eb8927057e248408582d306460a9417b86270d6218ca2f7c29d0ff915ae485856b03b624f22b5c92b0b4a075c493858b0952134c2b584e8873f0e1c02384cb073d15ae0eb89270b1612a42ee88fb0d12172c352856b085e24e41d0c387008e132c1d045d18ba217ba34bc6b10c2d17760ed82bd058a24f44958921128612a42d285dc8c93184435986288bbb15640c981d7124e070c0ed890b127a0b4c2c585650d46171c307862707be001600282a88a3b00541044239847224e426581af048f0e1c1d04239848a23d411c89130102091c49f850d032224ac10784b107d600bc2ee8921064607fc28e86168bbb00bc1c282bd057e23ec4a1842f012e0e5c295c5e10d56192228ec5c70bb90b7e04288f9010223d4074824500fa010405242038586250a02ec7ff0dda09b413b891311f20174045820480bb14544a08513127e142410187ff161e0b7c485893704ea247449a832912421474405852b105601742948409104d147637582d3124e075c48384b30a3a067c349c6970c131aac304452b86b6240c05c42df8a2a1ffc58782031282144c49f850909321bb402d81c105be24d4132891d0386073c483893d0966133c28e8693053e0a742e380bd10321a6c1fa83430a550b7e02d82df06aa0d6c4958927103202e41b5891d120703c44814b0f928210344138529105517762ee8096926f242c376827d0ffe2c1c12f826111f22504045891f8a2a0822060c6b90bf102fe05f801501812466495836d124d245602684d3037124464888915123209bc48f491584b6095c49b4911921a24541328910961b156c25d85709617022c289820c9613084c19187fa960f242c48e8255122502d605a8170960b0ca415b849f04190f7e26981ba87b30f7c22283d896070e1c26383a089e319dc277c6b50cc1120e278848309dd0fbe1f083ee9603145410641538bf21ae42f9414982a611240a44aff80f20f6a57ec18d0341) (ReplayFast.packedGroup 6 0x1392356c03d00f518e635686388ffb014c03d47598c6617fa3abc31305c919162b086448ddb1a741ed46b58a6210222c9c42d07ba0f641d1838b0cce13bc21843c7807201ea157c3c70b2610c209bc137055d1ace1d4840a8d63049c17a81468d4f1a9c40d46af8d82153c0b446578cae198a09ac13500410abe157810e8d5b19cc27446ab898e0e72354cafd07be0a3a352c47307f51a8626f81c08d3f12f41ce43f987c20fe234ec44b0b2d1a6e2bf81c08d2b12f41cc467b8982130c2c8844b07a90fb61f683f90ca71964329462788f6189a315c17d0d51177e22f85de88f3066c582432188f218aa0d0c4b7034109960cc82648057129c01542df83320b7a0c9c199064101760c9805c82cf11fc0b342a983260aa2155c193055506e60c781b8836f063c0db41fd832207f20ffc19103fd08060c8820087270e141c94395870a0e521c8c3850721067e0c6819e87f711ec1fd4435885a10d2218c42d086105ae23f816a82c711fc0b1416988fe05a22d6c47d0b59100623d840087ff11ec1ff43f988f60fe21fec47b07f9068e0c681a28cdb19ec33645ed8d5617b22ebc6ab0bad19ae359866a8d231acc35246478d66191a31fc6b30c7d17ae35985ea8c0f1acc30346818d661a5232bc6a10cad179635085e48cd31abc334467f8d5e1ab223bc6b508ed195635a86548c87190c34f46738c861a42325c6430c95176633985d88c6f1a7431b448f8d62123a005c6b1001519c6358869a891f19fc247466b8d02123a23bc67108ed110e33584428cdf19bc22146698cd2110a336c66d0885199e33384428dd3134c0ddc18f0375059623f81648d7f117c240c47909011a162358684872f00cc1cb4005832e0012042c191010907ee0cc81fa8937066424d46b983322c2a35bc19916010e661c383988383065c0e04205833208121cdc38707350e761c3839c87670e241d9420d83320832103c199040d082e0cc820a8413066410442b783360ada0bcc35b02f105ce0bf81728297008408d812d02951a9e353881c8d5302d404c80e5004204d40b8462782c611cc1fd450d88be11e40a386270a1902c605880208d4f16c440f463b8c7617ea345c47f024a0592328c6af0ca11a162bf830b0b2d1a0e04683f0886710b42194645885a044421a45e78c8a179a32cc6b90cb108e60cc82388c3b15f4279859085d31a8430e4179827605e2173c2e7089e0ba2332c42d0ac610d20a6c13305fe04840a64661880a02fa037c06f00d6008232ec2a1070518ee35a863a8c9f10b41c684308c5f1ae431746498d721994221463d8d7e18ce350865c8c63018c0a3462d861e0522315c45b08461202301c6450c0518a635786308c4f19e42fbc6af0bed18062be857b0949177e23c8155090219d435c8125068e177a2fcc6010bf118661388aba8c2f15b42b784a48c1f11ac0a646018d7219d22efc5f902c905ce1ac8172816b04e405a40b1816205c22aec459085a15722e9c57f0ba3119c2e7c5010b2d173609681310041172e35c86b68b8f15fc09d82ad06020baa0b9c13b02e5047e28085528237047c08d80208b8b0ea41ee4599878e164e33086b50c9d157621a81450cc21ad42fa454f8cf6180228ec05f01c1143622f8480834300d40d0449b8112247a245c0670c1e1ac42ea444d8c420a1a1efc6850c0d001626c800486771634274432189be145428e81c085bf144c10340858a1e09c404281fc850b0634256858d033e0bdc30386b30c69098e0b6836083f7022c10441f98bba18120fbc4d309d906961c2842f072901160cd8499093e070400b82b68037066c00a801b0382126c15b402b8a16146a004c18d095a0692003c0451605000e0d381fb000e244c015891d000607dc12b8009126a0f7c0fc4003800624aa101c5d30d51000e015891d00060714493836b000607ec2438485039224f40e289270dda00ac48e82870c4617342c6868b09d107ee00181c9127a0b7c26789411256080c13182bf126a0a14170831d001207ea172c593088e166216fc92b0006072449e81c5124e1bb4015891d06d6080c15f89430952162c131893505c2002416ac28709d20a9e31182a58d561a2a142c00305c200240e28927039224f44a1858b0dda065426f88050382005c15b855d0b2500260018007122600ac48e81950011098e00389130056247412b82a503f5080e015891d000e244c490832303f6095c0fc893483f700ac48e8003038a249c1b580071226064437681fb0676185a0fcc0030392001c489802b123a065412d8259128223e426f805b03820b9419785550dda1ba400184df035a072449e81c5124e065428884a50b1a20542b685928013096c12c894111f2137c002c05b0381000e00282b91242069c001861b0b9a18ac002800700562c1c10182628007242c00281df127a134c003802b160e244c37682df032207ec0fc848b000600240dc864905550016003802b160e242c48981910dda249c002828512420b4c0db86110b961864314892b06460a9c24581fa850b00ac493891d050a0014003802b160e242c48986ed12560afc4a182d5127e14342d483210b8e18f419e42d5805607bc29b8941005624740038b07124e0b54376891312160014287833b0643064430786170372000c0fe42d580560dc448e41b58d66177a002c1a712560b54015890b090e)) (q (ReplayFast.packedGroup 6 0x4bc18c860e82cb20f40b24b41834e0a440f84b3f8e1a0e343874b3d8e561c8c1c68736816702cc2054b3b801a00540524b3980862cde2618246966b1dac447841f110d2cce38e87130b6a1c52598c5b1112d1bde37b86f909492cbe28a81fa965b0474010475b81121d6a48ac18f12292cae1568360965320a427442ef839a0bba593c089040920fe07880be906f20dc2dc883e8d1705543454081842a02021aec32f06b92c963a585b50e7d2c8e38e8b218e3216c43894b1f8b6a216a3b8c7710b621daa58ec5bf0b662162425c8450b62212a58dc1f916212c663ef85b10fb515962ac8564961b01345864b17809a06ea58ac5c10b7a239a589c4cf09d52c46027827716192c3e18681e8961b13540dc4b058a2a2c12585c08b0d6d2c262cb859509e6185a583c45309012c1626f8534960313ac295c6730c29024e2358596805f00bc1c9852b01252b360138afc905b144c11e81fa83fb133c4164081810207f2416c4ad105a2b2e0168afc8a1f0e7c1ce803d03e10c7e1e7839e83fb143c12d8289063e07f20dfc04f09a6097c14481bf03712a3e0c3815e87e711541f9499d931e292411a8ab8897b081c106808904a50f4601e84bd07a20e721bec187061e0df24b4c96914b6086c4d34969843e08644b44981953226041188a42821b0b3c08682b69077267441d897d043a259a41dc223107526764d58a5f04362a724a1c943043e08c45224943930a08644b6493f9596267411b8acc927b0a441bd481b88a6206a493c29d123f0c341bd49198b1a267a47ac5e70cf920f6229882a907708d452048358a2a081a419c4df11e920c60bf837e905f1554202854c88df17fc31985fd08fe02ac1d2866908de0fea087c10f004118ae04380bc820b0414083809d0c5520b627588298ce61832412c18306ae0dfa409c5050aa50a6e14d8812900701dc40148238bf21afa410c5b10f99205e48c8392902706241bf4811895a1aa2407c4eb00ce20362ec868e9013237c2d788dc900f0f841fe475d84fe263a09cc1270eb904d609c8134876f094c35c824a82d70edc0b543f3871a0fca2f0c6090bc1200e282842907b11fee3fd88830b6a21ea3fdc5af0b7621f23eac7d510061fec541823112ed200e1088227044a25f23fdc2190436263a3eac7d51492258c10f8a3e8fab1f544b0822b14811fe61088229044a2a723ebc219043a2ae23eac2150426259a3e8cabd1332087c547479d88ba1e723cfc4250aa51e7622b84650f811e6e3e1845f11b51e66093814488670e34219475f8ae615d4435475d824a1f5a3adc24304711bc61488252863f0c7c31046ef875210941ee463588ce14041ea462989b207022f7c00f00f5099604582648a9f0d541bd43b78eb20ffa1a8c0890411050e0a183b68107020c1a883b7906e20e42d7883486a3020c0a1c143107e16d441d42db861a07ba0a1c5bb0b6220f2089c303076d036e19f837a8107020c3cd879d0b621e7a041c6a702fe1f44407812508fe1a9c3cc85ef05b60c1c21683510de21bbc3ad8837104220e42cd8063126e204c40581550bf617f42ff847709de17dc2f28143028e044c0418411083220b41db83750a060b942a985550a2214cc30b40838d4e0c1c1688587100602a406d808305ee140c31a82e5036a1584327809686a30c1c0c4854f0eba18a41a8842300c60c8433a867d0182179c49f880b06f609f43fd80e08c53209440b84230bbe20222a7c30706aa0ede14e837a86a316c441142db8d4e05fc3e8880f0d4e06243af87d5101a208441c831105b6204c40585fb09de140c17288290ac2193a16dc837024a018c18883510aee166c216847f100602a449a85fb0bfa17fc2a784ef0c5219a42f286c10b5a140c17285610ade0b6c1db843085b71494070827d04c20b6c151854d0dd60cba3eac6a7127a108c0318321062e19d433e80c10bce049435387d50ff20dec19f891e8ff309f43fc80e08fab049449a88070b6220222f7c6a70bde174e18385d28fa70d4c49345ef8d4e05fc2f787d18fa21f4c2d887d48bdf17bc407c831105e16c441945ef8d4e06243cc875f0bde203441c8351024a20042088425105a20a405583e102d217fc31983fd0a52200a2f7c6a70bde1044400c50108ce0c442e882e508960f541ee84c7007a091a2f7c5010d4e119c18b84810ba20b9433a86770896158406084ef08620e2c1ea84250bde203c2d888108bdf049435389350bde0dec19f8169015620023afc75b0ebb1d742d8875e9283030433a832089ff13fc172493f824a0cfc345816902aa1fee05487fa927b208c2d88824926f0d54156832a926b0d34493c0a902d124861a38166923f05a43fcc0a90ff12476260851109491f560bf87d490170554405475f83121d7a3ccc91d0f32117c417491d88b2114c3cd475b83121d6a48cc64b0c19195e261839c87e710c432b83f28297052c0b14913898e0e62485c6750901241e1d484089207010c1cd48fb8156059a1fcc3a507f123e623585030636165a47ac05b038120ae2fc8480904f11ac18d814e8997132c123481f858e2c34167481b903610d240ec433103713bc33b8480829710fc1fd41318262052a40cc05503d1205628182e48b330e342cc843290170d2c345480580860e723ffc08701491ace21286b28eaf140c3ab46518ca20f0a2c1c1bd0b06) (ReplayFast.packedGroup 6 0x1142080c3a507c204041f7417b87c20fc20b3c65f0cb20fe20a8c50707b904c629485ac825b02a41a9816682370814210882a813b08bc497409982f61942037c63b064d01ae2358099013a04c4035806f023604b43074131826205421a4c3490a52167c2d643dd88ce0f72173c19b032e0b9a1c9c4ab07251f5e54d8a7704d6276a0b8c17b02e106e60dc852b09d11e1e5048a1f043227ea2e3c41d160d0ece3c885b10f1105360c3814c86f3127c15b435b877e00ba02bc3c900ae0eca187c35b0b8d0bbe17787f90fae2a0a177ca4914be085c520414d82660c3c0a68379088e0bba3c2c58d0b122bda157c38d055d1066298890682d70e9420c80ab02d512a60b6883e86d70dac27482f90c6e1a321cac02509520efc2178395026e13b23c1c2610a5d17363c187870b621e122cec1a70ab6207c248863c864f167419a832685eb061c5c082f516a2026c2e64651825e0bd609083150c1d051609382f50289105e22d83a5082e194424049638ade12e41724847850e188c2e48b108ad315640858568908b258c42388550b7a2112423c5bf0b76211a4b1c85b10ae170442449619636068a4a1c7ed0fde16bc3f847cd8f921f1c2d787c487b31f342dd83d891eb23d42da85bb0f2523d63c685af0f1520ee41d8943046e08844b048e191c200c401a89f491c327b40198a5889130b4c244479985e61e62318c12902d1118e23186309143108435f480580a618aa08ac10b0229131e26388048feb1fd42d887f281bf23d406f463d83e207a402a81c08913177434c8b1709120aa223ac04b0046031c03343fb896e0fea220c9fd0422283a21fc0d312011036220843e865b144c19643b1881210341d880b8812b01fc04a4473809e097c0dc4441888211cc1128227135511ce220899504622672220c233046a08a44c7443f887e11044b18237133911061168b94887f293c4b6822b14bd10f6210882b0d610fde21e83f708ed10060b48167087e11042398475080218f42d644398cea10e21c9c3bf07251ade19486b6913f0c5c5a4488d8632024a445c88b0b7216fc470488b913e16c4450443b911616c42df888c887305a421d848087ff17fc415863308720ffa454cb8f0b7e22a233dc4670cf510ce2298430808b1154219401b85c20ca400d8045041911be20c846e855f1154157462d818a18b2490c3170ba11a76222869c91d315fc47c48c188362482445c88b0b722302454c8a90b7223a2313c41b0156116c19083a50cea20ac32c8626972b08bc4b344f789ee165a5c9c50303e11ec62d887b097230e2c4014b8f91562e2e2d888a88f9b1f342d887ca97130e8c20749218cb2030405586a582d2059c21f86a4902704940b44679834e0b1a17ec2fd03e10f662da87ce826f191c344411d823a04da102c1551241052e14e881281b7106c2408675018219640a54047971216d42e085bb08ba2e2c3c988ad030e1f3c06d88d911a6108424086790bee0a74102805f00c62304212850507b2155459b830d008e07c2102c205126e21c206dc1250b7616d42e088ad08ba106c055848101b619d20a5c3e10156052a5c5cb8f1716061c5c485b50b761e4c3e787fb0842177c42f4b8f8b6a16ec4694b8d8cea1afa06dc0c1053a0c3406d8168924302a44904b8b8b7616d42e088ac971316d42e085bb031222b2080c08d02012e1e10e8a0e970b190c30a43fb8c0e068a080c1010212029c20883fa970704840af4123813a048a1e1c3a508260f0a5c0c121151d23ee0aa88fa96ff016c05c43f988260fe2328c6510cf12df6214855496f70e3422bc45708612b9611f8b5a8733130c1cc4683849a092c28b86828eb32b941f589a682c711fc1f080ab082a1d640b1843d16f311dc2fd448b922a01342454b2b865e2cac1964b7789be07ba5bac1e7000a07c25b9c30f01ed2dc600680a496df021c5b6c05301712dae1868b64821b04341644b69810e02e2036c7a700da07c25b3c51304151a7e223844905d90f361e6869e8ccb115c3324b65852e0e0a1d6c3ad00da0f6a5b1c493093e15c25b0c23b16b52d7e2638043048d2d7619a87a896b702240524b59898215c2155c10b05551e9e3d381f096af0d1c34548198a3e12923d6c935034e1e9e40c807a8c5b1eb431683470f4d18b63a987ad16ae1e9a1f8c519011e0fc21bcc187024218b2177c2ef06f12d5e0aa80a902cd0c9e0fa832696ab003400780b88eb30f8405581630eb20fea5a9ca4f0fae2a2a5a8c0a30247048c0af49c793ba26fc10c89c6826311240984999933210bc4a946db95662af421789f28db310b423b40218db21b6c0104b4d8dc61b94010459988aa166233dc4b90cf5163e232858e96830c5c5a64935861a2d023ebc2110fad1e6e3ce879a8d6304a449a420588ca1ac20d0c08b040906360c681a0903b114c40e40b582fa02d21f6c3e107d9156e16782c70ab615c22c7c57505ea163a5a7cad5133e0fac568465d831219724c0c45f08b21cca07bc1890242057c0a480f7070501d6214807492d325a44c04b4d853a140c0f74b4b861a2d2614e8382968f02a44a4419d833a20ec1198942968b107c1f94aff897a0932234c469070e0e242828afe91f70d2c47d4075870e0e2403a846907ad1c5638a85c10b721d1a38ac7150b6a1c7231ac387071218d25a1c46b071215fc0998450907b))) (q (q (ReplayFast.packedGroup 6 0x6042d8872102d61cd41c68416830308040a1856b02ee05940c084a1093a140414e85350a990606188859f0942125c291829707060dec19f843702fe176a0b5c6d500c61c820b2c56b0e26007c3698201028605dc4c0848f003e1b4c2b587130286080437081550696049447d81650e02174c38f816b0b5611ba0bbc71d0e861cdc3a5872b08362c1c33b8655063a128400e83e107e21bcc14881a7041a1a0a0a1c1430d9e05240a1856b0e39050e2b58143164105c62d8871882cb15dc0a6c125069605542cf847b101617ec30186c30b5a0fdc4c083810e65050e0a18149862219720a1c6cb025f16c436640218106067441d401f825e0084090818706320c7400f84a305a20adc0a482c703b20e0a097c0210bd215ac100801d00321b240a186dd025e05c20a1c71308360554094834502ca1c3a010c56b00422d0c37e40218bd2053447487010d8e080420d833f0632004c00f801d003211a437f81430042060415e883c829b17a41008013003e007400c814d0e021b1c20d846902ee1c0c37f80210696050a0bbc01d0032060409780bd02ed10de1f0841b08f6055405583ef01b610dc23b45e98ad6175459145db8026007c00e80190b622d322eac31901ed16a62d8871c82c704940b1456b8ad615e62dc85bf0e9515ae39f85b30e8515a62dc85678b661cfa2b2c4290c6905c605e81708403159439741a5834a08022b2c72d0b621cc22acc50b0966146c3498acc83f7144c0fd40df81be1202295c52b11522392295cb15115a16ec45344f38b761d0a276c5211031139e1bd838301da132e0b68b6c895f021c5b8862a891f05fc5a544898872216442a85af10ad118618683828887140c2a64441861a1972080c413074a10b41c686670c92110c32a864d0c66040221cc4390b622c7a21cc85d0b76217a20fc5b10df10f160c784d50ad50f0e0f3862903e10e9e2bf85030612165a1cdc31303dd0e5e097817082030f0c02f8100872b054c2314393832e06540f44381885a19ba192c16d017d050e0558941118210e2095c57d09e6165a041c083028604ac35382d9830e227a165c555123a154a15ec29d11f22054281857d058a18f2154c1890705020e09581430d4e020c44f41838542060c1c0428380520e4a0fbca6b139609ac54141b3884a241a095c8370b7e16cc41c406780960efc033880d09050466205853480d306cc03485170401042e269804f04d606e2034c12b0216088428b811903ee28c2012c141004a01a20fbc041099504ae0858217044206cc28b820f0402046450f804103b2076c0e1890114662814095826b1372021c07480a48257134c1df84b116022452085c1b313f2042c47e81d90551042e0fb8a0d036627e414183b50256286416282bf13ce283c5058025028208b40858a090386280402682d883ef06cc4fc81d7055104ae0d989f9025628040e182a8825712bc0d989f905060ed4026812b13ce00940a080690bb619cc507822d1412076c509858b03ed04ae25781b313f20a0c1da82bd141e282c11682d31412076c509858b09a604ac3744283836627e4141839f14210a0e15481b313f2076c50981c31402134c14188fd009a075c5068029077e283c1658a19058a0afc4f38a0b0282042c16cc06909121752165c3bf094e162c2d4839509da279c34482bd0d221594505428385060aa6504822d141d0a0e0d981d913f1080e1e7839a823304644ae89590442257a100c9f913fe08844fe41a5834a06ce1198b86834b285410c8a348323134c0dc4137807a195a095c52b09d9046608c8a15043e28d208cc2370446283a005c00b023204ac1158215141d04ae4ae821312b104660058a0912b6087c50f4117826e120a030c49f0a45002e00580610f0e084c2204061801628244fc8225141d002e3078041098a002c030824714210186005820f0c1e010426280a5141e021c4da8a0900c20b1416189e7141a148c2888b63142e161c2818a130956133c274836b0d0e05042ee88fd1622071c5004061801628641078041014a021c4da8a0900c2282c15e82b913ce283421785cd04fe033447e81e114260b942c6885080c3286425a804105460cbc0ae89e70c760b2c2178116801705740c8820f00820294043807d0c1e131429185090a22018415f8b5f16c6161c2818119070a04ac4f589b9146e28b45198033021612ac26784e90d0e17740058b11009628140e389008257084c4db8a291436289413883230956133c10084e9054a186a030c60f041e131402080a50a46144428484cb00c20466511821314610186043807d00c2046410989eb137228b415c8a2f147210bc2e68283019a24040f0878507060b9444e4119936e27a45148a2b143600cc138842f0572287c50e81190c36080419a8852823317242f68b110232280c0a081c711fd0186151806113d228ac25a8569085e0cbc50f82cb022f0cdc19a830d10e5018603e821313d628e42ac84b5070a0644019810b085e045c2e685e90be209fc34b86990016123c325820304020aa409581b30af20e9c1cb81a50ace0c942308061083e139c1e2864d0c5e162416c460f8c1e194450a8213146919461168217141d18ee4f38a190ad2132c508460f9412289c1108a1e8ad310bc019856887df196c2fd86a4864f119c376416788ce15fc18485ce808b059c0224135826a) (ReplayFast.packedGroup 6 0x7c05b82228caf245c06389ca8cab13543c145a9853e16a2004c02700110f3602183cc8833109420c436b899e0daa09ec30d0279139e04584e680d70614035465184be211a129c2530496147c10645678712159a327c5bf0b721e4a313c6270f1918d62df87488813007c21384088c6718cc2dc86348c6718cc3f8464d8c2e1d5a325c64b0b66222c46e464b9116237a324c40b003d176e2ed82c88c8b0dc4567463b8c022c222bdc57d0af613b231ac5bf0fed18ce2d987ee8c5308d44ae46278b661e2a2b5c2930ad5186e30d85b30b72232a30dc8cd0b7e234a30cc5610ead183e18488148be316cc2f845ed8bda16cc2dc88688be316e43e345ed90e216fc43545e98f9e16fc3e445db8c8a0b1a2d5c1bd03d116a62828b7c8923124427e863c8b0301c40f54579939618645414437886e272a177c579145d093612682ee8af30dc450f4575899a067e594819e85d71604175456b8a06069c31e43ab875614d2096c9410259159e207801e8ac7231c46185b1118915262a4856314ba08dc4b54563846608d44d44549936229941188af289172b040b689d084331ecc3d887ae8423222c44d416b82d6122c10c82108917122c52d43f784be1a8c1fb452b804e13ce02684d3101d111e222844709c912a654f82671389128e4a988f102822632033c02900cd12765598991043e2a12153c2a70519122e0b582131499084654c8211156911ee4fe8a0f0422287a204c3890812007a177c083045b0bbc23d848b042608b4522448b949e088451f447b85de1fe41198b5288ef025c041422f845e11dc4c6822d134111de11b822b155d08be553899f045e2b52239cb2f081511a625b896084470e24234801e842f1f4410b89af042a2a8210bc22b0426262204bc097042e11cc10a822288e7085c54e822b1309085e116822f042e25f2237c25f14d111a6213840a872b04941ca4463871a107440e42b5856a157a202c053080a03bc05ec08b017905be011848a81d303a4315405980b205ba1ebc46707ad11763cd879d08a611643e242998532020a0dcc04f09a6097c0dc445b84d609c453d443794d609dc55d441f84961f540414417849a0bbc041428984ce0a220dbc261036d10062d1851a87ff0b8435041b785a613540db43fb834e020a1fbc4d308e500f601e8b3687030984586437d86fa0e021f8c29301050fbe5c2852e8447084c4d54097812e088c4bb8221131d088e11b82231505025e4ca8a8b043e2ae2000c6870d1217740da86e90002025a1bec5870a560df42da83ee87c31154327438186fa0f8218cc08b16fd03c61ba80f102da062c0b6837507020c643ef87db0b621f7218cc38106ea05b418c83610d0a0f8402388a707df16bc45243e191562e2c45143db910e222402387d8876322f42df88b6870303c40b68375031605b41ba836106321a141bec52b0b7216dc2d988e286971e3c1a2c5b30f210c66254816d0a7e152407883b101160dd4595835e860b06340b88ae885e726b4530823515f10b9e4cc899085831bec20f86f4857b158c5bd42a1810e03ac202805b017905d601883fa806b00d40ba414588ca051214dc35710610a060728b6e84030a0413f86a6827b0a443d6406d85ce04f2006c00d00d904160be8104833b02840be815e830715f426c809280df0d1c037417b881a094c041417786d20b020bac4b7102e06320b8c4b315f905862598acc829b10540bd4101820229f413389c28203098412f89e481ef08bc07b826104be253a07bc97504ce251a06dc971132e09dc4a440bb94da2b2413b89ce815f02bc503825b140102be1308255142d02ae0d3881e803f007c07b801f02021cfa00fc0db0e8605d406d81610e26007c38281710b360534370820101560cfc1aa86f50e0202bc09485770d5e16b2055c0db02c21c4c0ba814d0dc20804250801d093a006414d80bb0d9602ac37a853506a6278a0bac0db040214a437a417181b61cfa0b0c0db0acd05360b880db0e2605fc06d801f0e0a0d5c0a6801d003205d20a6c0db029a007c0b8870502c21c4a0b8c0db0ace036c3a1416186ae0c5c0c140db829a036c0a48074825f16e439140db829a0804097817708361284251849d092e036c372874b02e21bda06dc5b10dce106c39586fb00ea036c4608675160e1cda06dc34d0e06174c391845b0c4e058406d417780ea05dc0ce801f0e0d06760ce8074844b119c1ed419d82ee007c2d8870882ef007400c835702fe05d605e8174825f04bc3674171815e14a41a983ff080101d62bc85a90e31007e03a801f029b1cec3a281438b621d1a080c5af0e8501d607b80750da605c407b82010e8615cc0a640f78b7605da03ac171028608040ce822500ea0c1407b86ce80eb0af422e818708f61cdc38186cf0aea04a403a82a10e56040439142bd96e61b2a112c19d0e8605c40aa81430402117406d8225067e0df2112c2010836230433a8b070e4906760b88201044a06742da834b0b3e05543998727015611ec1f084150db20fba112cb73028506762da86ca82e305c437385b50dc1060659285af09e505de2da874a82e3123c0a1416b95322a1c1128a4282cb0bcc23141438286007c0b285c10b6e1d0a0b2c7150e75050e599801f803e1ca4100814302ca15ac2d88176803f08040a181650ad605dc0b8856b003e050c100816502ee)) (q (ReplayFast.packedGroup 6 0xe0c154839f122e29ac0bf842b156613541fa84b1051a09b413b8a8313962d54572898f07d602ac55e85890b46233a055c385031e0afc55182d3162e1844055866a86970d2c0f743818b6a1fda02cc0590a990da618682a884c326b4130897286970c6404e4059800a078402c43458876221a12fc891112616c444741f984be05040fc425f93ee25541f589f480b300140ef8059049f0aa414441a3834629ec12f89de84031dc43b741f991e624bc1f58928819b23cc06b8002813b033447980c911ed016600281f900b1025e127847680b3077c28284f50a0608041c181870aa210ac1bd81a70106025c117846d00b2027406685cd11ea1df43a787890eea0504231409d813a23ca02cc1a70116100c0d0820900b224dc24f858508a10c1647a83b30f1d033606680d312950b5606989308407080c3e54201834e020c117837102ea080442242ab86d219120fcc54d03f200140ef855101f60e0c144c50306f907e6002854d00822b940fc80270a061222143c16d0315096e40982298bf222820fcc041010e07e2101c8210f8907e60d380a4837306e43c785c10f1506e62de834482eb1dbc3b685bb0ed50586425884881eb016c1c1817f017100ae12d8174804f12a412d825913bd0016013802b122e0014107817b006e105c5ad80f5143d00162a8817b004e00ac48b8abb149200144e5854d079a0754559817114d50016013802b122e05ec01b8ab9149212cc1018ab3031a183430982890056009c48b817b006e03e420b820315660e145248ab909662aec285854d000a12ec5358503078a02ae2ab8570805700ac2a8404b9622275a015c02702f600ac530804b126202ac4ef854d079a07545758a7b031a097c3038621050e0dc40f28ad68157009c0158931082e153428181e509ce0df2015c02702f600ac07d80f9120100ae013841702f600ac0418b5b006e2414114892e8057009c10780ab14be24140b089bd04ce07e452e84a702ea29440e88a3d162219440dc86110b7a1a0401541f983aa28f4328837103ca29420b0c0270156241452f850b041e105c2a6800507a628f40f284d504c22944215837107ea0a1c29786430c4902ae107802702f602ac0b0854c8347098413389c082ef133c26a8a7682eb133c2c6837105a905861e6817502ee05844ee8ae902e32c440fc818c82c3098426a83cd096605840c6817111c2055c5184177921229cc4e0818d04ce181c310828706e207945374175879a075449488f7031a099c3038621050e0dc40e98922815702ac013892f041e05ec20b854d000a0f3453c8ae903ca09840c68ad50c0e0dc422640ab804e05ec20b854d000a02aa0b0c50b0c0a183430386710c2618840d1415d94e605dc53840ab879a12cc285820f02ba238418286050c1a181c33886130c42146c0b0890903ca140c055416189aa09840b040058a9a05ec0448b7f000a074c28186c8804f15340bd80270aa1019606c80cd13b1012e57c822914c1009e02583cd082e01940138a4915662aec15589cb1622184425b8b5b007e05d44f942ab804e2ae455d850b082e03ac5ad8abb0a0a140c21583f5051a09d45938b5515620d5c1be428d89aa0fbc5864027879a0aac281828d13ba2be452f8ae9004e11a2146c083045229844de850b09aa0e0413080cd0c2a1774321861f0a5a0a342db89fd01f60d2a155c417011203ac15583f50a0a10aa155c083082e0aac57c86550a120822155c22914c2142c32a4065879a1564107806515f2297c1c0802703f20c12032c20f00ca296453084b10a1613541c082610c2218542ee86810c86187c0d1c51b02c314b42d9828680cb083c01383050c0a17741c0815b146d012e0b081a3147a0f3452c802914c2292420b82ab03a626f4528804b019a099c1b880650519068e0b0808307be020c1e6841703a60aac20081a30ab112de07d8a1e8347009c04180cd04522b5457c8ae906e2099c25b828d0c4618240d14401939608a44ee43df94d608a453c42ab81d62d6c28181d304ca1b245aa4177831a0f7c0bb428995722aec55e850b08010586107805f0a060a245358a3d14f229ec0f381610c0e18840bb8a71140a0dcc1be428989fa140c27a820f079a074c36582ab149229645308a51137a033401482890096019631185d700ca05044f6815713f90aae10782ab004e2ba45688ab313ae12cc1b886ce8557083c155820f031a182c2ec8027097a012c36680650d522a9c0a086d5943e055c4f946a9831a181c31084b7004e0a24354837115ad1b36066855982b6287a25ec20f13be27742ac85a316c62782155c18d0c0a1a6425b8027082e066425e831d06fa0d941c1837b00360d540e08019094a055c2ab86cd05561b3e06686a885572a8c15589f28d9b274c15589b28d97074c2818417011203ac02d800501721b261be835986b20dea363c51506a308ec1a8403587ca00d232ac381170a1952144c0cd05111abe2ee81b6805f0eec1f384ab005d0d6e25383eb06b5067e256819e8d431a8446646a789de0f82352c88f11360e3444346a380a600dc31584250ff91a8646f838d11751a4e0aa8b7880d301a451a4629946a18a44fe4691933e294411a8ad4892b00dc3d34061892a018221fc43f12b91a0e3f885af0fd9199e14a8824892328dc1368a0e835306a4248465f95362b7c1348a76816f) (ReplayFast.packedGroup 6 0x9944d6427994ae09944d14009899e0022132c4d3095a13a44148aca800f0a7400340a3860e174c34e8039881e10aa003c08305e60084051854b06fa058414f80390396073440a8265046a09e421d801b0d3a0f2c00382c6846b27744a582351379099614f81a104ca0c6201cc0a302c20f7c04182f30042066417c831f04ea022c21d80f102be07b401c8053165907b60f6837c8877295c570823513450c7e128831f046a2be413b89dc85f30be453c4019803229e220bc90307a508ee002829d0475100e10e89dc84770014051854b01fa100c59d808304760df420b816100fe072c21d846702ce116e09581c08877058403f81cb102a073426383d2882f028c2a580fd0106021c25780a5084a00dc02183d380b20f4c579892f15d20efc236823f887608fc2d988ba87a7011428c83d2843b26f410e89c480d309a40788068801312b4594800888070a4c00243f580fe05821f5c90f010a23da1f4c90f126209c447b416182c22c7442b85b910bd0f4e1d6823e84df1244502426987a609bc53d8269153d0f4e54a8ae304da29c2137c27504de29a211dc005053a08ea1e5c40f044a10aa1d6c46d071a192a1adc3af085508ee051854b06a203f411d8b3b16c200dc1be804306b607b424c81cb03820c9c1d3842b088a103a1adc23b164e03f45b0803716762da41be826503db0c4c0f64265861e099218fca6104ee26f217cc973046a28f2128c9ad04ee252a010c25100410a863ac83e907ca2692063c30508ee108c46684a9119101fe03f8a7b14d209c44e040a38a0600c203fc07f08b609b44ef407f953e09dc4e2404594b2087454b40359532087452d4031853a0df2012caf104ee276200cca3d043a29a2002c3d3006a028c2aa8025000a01140188317102a132455c8ab707ea025c28a8049131e227c0c4817f0cc2272c0c3801880932484212801f0c01006628a839f08562acc2998049122e00ec03d80190c2d012603f80c706b500960518005008a00d40248097131e00c455c8ab7094e155402c83eb15660e7c18f83cb076a2df42128025122e0eb453580231396031c279423f887622e2024c3df00620f4c2aa8ab70b0e012406285a901f203ac1cf89171396019c5594049847e2ae455b84a70aaa161c17c8467084a009420182a0804b161c55b83b509061a3c2ec816709be071c0e281c1122e2a9c40a83270092001c01289f285f3155421585330a621932150c9cb14d607dc02781908147140c01a403182f6105c55c85030aaa126c55b80a10146083c52484b30b0e0f141508a6b09a613a4344860715fa00c436a42a189660a8458281d10d66245c004860d0c2619cc24184e9077e121c559851b0d560be21e2c3c502ce097a258cab106f609a40e28a6a870b195c4c742f98b462af20dcc0cf139500d6022800506fa0da401a8489060a155417c8ab9096206e404b838503ee071424ac15b07050e161c284ae837308fc0dc898f1396031c0548917092a0c7c55944b18aaa0be455b8ab9084a20bc1cf89cb156602a424a898f047e07dc0e381c5122e2a9c1c183bf0b1a05fc3f0449587d6287c0bf87e90fca16bc3f342f9882e05ec24d815b16d500d655c84fd0a7a141455a803503c2125448b40359572105c0bd8a490a2a126c17c820f01460c141ce8ab307ca00d421188c90d4212a62d788ca892b0e7c55983e5077a11de45788b10b7622ca200c0f903d50f4e0ca8199082d033606c80cc879b07bc1bd84cb07050d2e54c825514e90a36107820683f31d943b185b10ec106fe5198a05037e26e2022c005079a0a3402284010aaa025c28a889f062e061c0bf818907a605ec17280970aaa14540ca839f085614cc16281f9007601ec00c864c83f3025c1a5844303f21dec3bf85b10f0107e60fc8b4e88871d4c3a885b10e991006281828c808b0f3404b817b051a00142218555008a109428a853508ce10021d6c3ad017911b61a2838d042111a62368ae6808b0f340bd839f000a0a342218555012e1494234842700b22c14189804488df2cc444c4045818a10440f78b4f00be03bc07f837102be0d141088111071a1664022846d93ae06fc5394469888605ec1cf855500b210ac417846906e22d3c0ee809d089911a61a2821104020e34231c9a50192275a228c201089b193c313444387be135c04b851502f6065430b817b032a13ec04b85150a7a0f7c30084d7094a110c15c855e8887165422282b502310fd60ad889e86230c441544045871a01145748519112d0f36002828d079a08fc0d383f48803100409544038c560eb61d083ac88030b0c30e43f581060fbe0ad806887bf01d43a1873f0b662c8a11fc23f09350f361e685030aa90f3618984170a2a0f341e9c5d1084a136c29a43cd8a7a105c24d80a1078b077c342825e8373198414d8b0a82eb06e40ba425984b2271412a89c0851b0df41b4828c876716c4468428d851a0c14244827f07f5096612c846e870b19840bf8b6a81b3036406989a682332c2c28a8118851b0df4186828c85f302240508208851b00141be841702f602241c1837b02ae1adc163406580ca24ac06888f684bf07a426f863c83bf12540f8418f8d1a18dc055c2bf05f20bdc551814105a6245c0e38a6a800b110c00240598c36097a002c00500b22aec2a8854d06fa12fc55c850b03be14140f081c9154e)))) (q (q (q (ReplayFast.packedGroup 6 0x1922012c0251295013e4e580cb156900964c780d1134d002e001800b0a260094120804b898a148a022c0150bdd00960258003004a154c0f581a3041e0114062842901fe03bc09b81bf14d6292455d89cb02e22aca022c0030346002c121820f004a012c0f482f103d6017c2a984110332013c2c3831706120c6c1ef857b02ee01140c5822703da01a406480cf01160a1c02b8425026e058413a8a7b02ba28f202bc1eb0856015c2c084670269089e4c7826102c101162c3804483db29ac5248265156d013e012804e83cb2acc1138a588347000c00585130a4613040128757009d01a610084430bda049c2868626809f012c0f4830d06f901160228a32804b000c00585130a8e08f4416852309860a7402c835102c201a401283e7009d05de27283c906b503561fb894a8097000c005804b0a2612e4063c2410a45012e144836501aa002c00185430a8a05dc107824307a2140c0f2850509ce07b406380c5012a068c14586230c121724025818d147a298458889bc809729cc0258aea812b292416a89cb156600b40c685e10129031e18280c7040f035c06489d8818f0b540638ab483db263c4d689730ca2252a0bbc0030a8a0a2406a800b03ca141415480030a261514104800f002a09cc1c140d986aa081a06ac50306fa000c2a2826e815f02bc06a8ab501b224aa06ac0d501ae245a057c98f01b223ca055c88d124201ea005c0af034e09a4057800304b2002c15081d903ba20541b2858701060b14141803d057e07b40bb8a6b156e2a9c55989f309a612ac31c80aa82ef08540bb8a69153e2a4c16d8a90831f2adc55389f3031e120a0f6c98f135a25cc4cf81ed13360b6e3578686850707642a981dd102a0afc44f80ff06f600ec179817f065e028c1b1426980162d0412c400b815e0b6c14182590006078c134800b01de0be6281855280170f7c01d819503ba002c2bd85d111f21ff2005c50303ba0b9404182bf00160a1c0b6868506b90bce12487fe84d309a40b041e383c6058216dc25905420a0c1cd42d595660f9c55a42a18a060962141c2f302c10a0616a89ac84f308544874085935a25f4042894a84b30df4220825884ef25544d2842f135d09661be8259015e09dc2a98279007607741c1837b03ce05b405f8425030e1ff20bbc1ed042a2a7c54b8a9b152605dc255833a83db26b44d289a902ee24640f6427984ee0df412c82da84ef09dc12c8003015e07842a18305019b033448b898f01aa2ad213bc259000602bc12480410ffe079a136c17f02bd096614e82f3108902be136841f015e096428184010aa50966057837d031209b4230837c83cf078c24440af84da09dc0578503062e07a2057c26d04ee107c24481e304d209640578373091e0a040f3427784da107c0b0837d03c6140c0f4855303d60c6c3514273830e01ea137c30d03cd09b6136826f053a0582136c29d07e909ae52e89a904362a6a12cca6b150609b455d402981ce00a2128c43f143d009e013857883070c5c26c84e1030624840ef402980b605b45b440238052008c4d2419383260d5441a424593962adc55380a90b1a1fd43f6423f82da0c62033c91713962a9c5598ab70b1a019a0dccab3077e2ada032c0650372245a11dc37d07ba064211ac685030607020fbc555080a153204ec09d070907b625584e8837306e455a4093889e024a08bc3bf022e0a0a0f1c25903ed076e233839e83af119c1ee85c5075505460318141109a206c42740438d3a0542003c043000d064611f834481d30f6c1d885c10b7a22e2027caeb14e609dc4eb4025804a29d2026caf5010a276a01ac3eb1261001602d80e88007001414e80028033010c01a4003803200140e18002806b2b9c003c3c11251000e01a8019000a001c29f854103b2075c1498083009e2bb40018aef14ea2b4c02684a709a6163427486870bba06ec1be82d3102a0afc49f404f83ae076429f854106fa1a740a8839f00b20a8457482a10475010e1dd83bd125900d600c8005048a020c00386c707dd0066002829d000a001c00c8021006a137c28a853f0a820df429a829303961a742394035800e001400c80210a2a14fc2a0819105260a7c0f18083165e08242a482f9046a0054007803509a6013c021827306fa10ec2c3869d09d211cc34385dd0dd20b4429a836109b60e5c2e8807a832314fc0f640f186260df2067c94b1382276c13289bc808b09e450240198a7e1b1c149829f01062cec00c81cd09be07041be8167082d010e4228587032100d625384ad14bd006614980830d8e00642a08035053e14fc1be805902c2010c01b81e3014a0b94043840304d62a741f28b030089010e0b0837d010600d40678087095e0294203804302a20f4a067c01908061f5c078826b095a243c06783c10a5503f625685870aea185a078ca41147a09ac4de4035806a2bba03fcaf5153609c44ed4007800a0a74003406984a225ca003c0fd000e00140ec81db0386075c149829f0a9601a41be82e50d3a01fc1d083ca80ff0b140af81a101e21232034c08300d20b940b082c500fe09a4078815e80d32114034807e85e701fc137c26901e209ba11dc3e713550846325821081fb001414e80070082001412281db0a9603f4052808716c2070c1fa4007800a08ec149800684f3257413289fc84eb09e457a827515bd09e613c827514c2) (ReplayFast.packedGroup 6 0x6d401780230122269c4d48019090500be49688f3125600bc4944027922e2adc0138ab280630dec27383830052107a013c135022d009602082f2803701dc5594009800200c40e6802706fa009c012800300121d6c0424009806200040e8837b038e107c0018365004e07540128553001212241828051041e006c1688359048a035401a8267137a0a144ea403593be03244d6401b803607440e381d500aa18f426684e3006a01e401c405181060b7c1ab80ee806b083c01a83b5079e014455d8ab7149207f44c7405181aa118c25584eb0d12181c028818d01ad009e012856700620004004800300ae01fc013816080ff000c0008009006200942b3805700aa07440ea8235032e144c06786ad042205840c88059071a275c57582671565015e0e881c703aa01541bd8057083e060c34d809480af01540e881d5046a071c0cb85130036033c01ac3c7058d009601a837d006a000c29c8057000200c40ea81c703a2097c02a8009032e044c1c1835907fe0b8c18280ef004a020c01b80658136055c0874035800614e4000803103aa071c0e880090d3a0f1420f840b160900c6032803100ca0a7400185470002073c0e5869d013a058411d80a30eb62ce41f4807f077e00d2051c00100ca073c0e5869d053a000c2a3823b02c20a4c041809d0386028c28983e900fe031e1e0896881470a4c00180010396258c291409d80ca14ec0014065800602743ad80c7004e1224001809d0eb6031c0138009000207e40b0850300ca0c5c0f8824901a22cec24c80a30381031e0018009018e0c1429c8064818f000426f80030a22065c07c409d8012027418280f1013a002400181f90a06009c063809d08a1031e289831712c6031c0f840f1813a002400081970006144426f80f102ea03e629c80570c9903c604e8009060a000426f80030a22065c18b8539102a015c30b40e98606153a06bc0c9137903564d480c913b5034626282490a45033e4b186010ba1025647c85d103bd019e13c88f280130a7c004403595d6275c1388a96800f001c47940098006019c3ad8001012a00d40e9855300ce03ec0048083038a11ea033c0670012020c04a8001006a074c2a98429038a000c3ea80cf09860e740078238819f00040e28083014207944d2400980060254000803503a6154c214839900ce0df404a8001006a074c0e281d1041e161c00480670aa610a4050c059075a0642004caeb14b22b9c004892880cf0c3401ac03500061d6c0018095006a02341278553082210a407d838300ce009c42240678a2e20542b0805903220fcc1084035806a020c00080030882019c0e387d50a26148c4b1837c80cf000c04a8035010603140818543085207c41cf84c50dd6019c01380cd00ee01342c68371054e12ac24184e9077e133c49840778142269201ac095018a0004001820f006a071c0ea8077026e154c07c80ff070600b6177802d019711b402c402d934a2964573802d156500d60018095000200d4124824303e2140c042c027091100d610780c50206150c21481f1073e0904033803506e2013656b899f01022a4a01ac0c5083e040c0e48429073e019c14786230c3e0a942eb8697010a00d402680a109560efc589847513bd02865758081152d01360268a9a812b088c00081970006144426f85370a7202540e281d10206041c3ad80a1010605ac0c480cb0986200c00c81050c9a03a2065c0cf000502860018539000202540e880a102050256001800109be14441118197055219341be402d805a2042027c001038a0aa2025c0e51009002e26e83d4800f243c10d89048003002c001853b0a6e001c0258001062e069c0f440018006012c003800b0a7214dc29d804f012a000406280d1048203540ee810906e6032c24480d714d2095c53840d784aa097454a40cb956e2ad45418917078212c406540d5870603b40f7405192ce06344d240018006002c29d804b000e013c04a8521041e14e429b8305015e035412081dd07060dec1e6848900fa00040ae80d70695000618280af03ba29ac55b8aa70b1a2a0c55a898f11d623b4057816d0076029c0c387fd076a120c34386890d2e191c000831d065e07fc1238159057e121409a8ab30db60e42000c6870bba134c19f836305a200040dd842107c6014447188e50fda21e40b4859b0d2503560278003001614e4003804b012a14ec18280af00a6092c585808b01e1025629b853b04922c3a027c0030096083c0038365001614e429b853b02de009418280d5020601dc09b804f0482079a027c095051e11a43118609031a28f452e83f7137900960128207009d05be001804b001614ec12181e681e30a6c05c40d5931e25cc06a89a88097000c005851100960342077c305091209fc12240d1800e000c005853b0a6e2c3a066ca9b042a26a2065ca6b131e2adc0b78916800f000c00585390a6e14ec07780d10a420df41ef816100b2001c0658195049209042bd81dd0ba2143c0c88135075a29cc12a8a96800f01640b0837d0a7214dc29d851103ae06440f581ef049209041cf8309019a04d4228810904c6197c078800704ae2a620b8c08f0eb905764b9825512f904d616a898e81e32b744d183e715b503be001800b0a76032c068824103c5034600180cb098a002c067c5110a45032e001800b0a6e14ec07881e880d316c438b40578712)) (q (ReplayFast.packedGroup 6 0x1943f686df0dc2019e17a807080cb005c0188173000216c402d85a50ba61f8c3f480570fd500c60428017061a083c1b2800100ca0a5c0748383030e00c42e980670102170a033c17300ce117c03b809b00f6030433a88a1064222ca03dc1250fa6202c420407788be01f43bb877f01821074485406788861f3c3d587a50f6e0554096403191c61e3c42d82030062117c08d88ce80cb0194033813f00e3005c2e982970afe0c342818757034e0e4c09e81e9012a15b43788013037a13b2033c06700ca00042d2830d002e0a5c2e98b6501d2061c22187a90f461ed410285fb0f8213bc1f087ba80cf019418680170b62019c14b85d3127a03a419f807100ee1a2c060867500f61afa03bc84310ee02a412d407183f21de43b485df083a1e02033c5b100ca0c3400b8173052e174c5b280e9030e1d4c03b89410f71019600085a5002e021404980670f12215443c82050bf613bc03288b711920f8446d4065810a019c3c4830d002e2dac0498879000205540c387c50e761ce42d08297127a23240b188d5075210940d385050296003417e81e90a6601c417082e30232019420f4067802e2dac0c38093010a16c41ec845f060a12240338030810b005c0b985870116021400b858716d6061c045830d012611fc023878b0f8e21ec42b8465024a08141a386030d860a4447385730b3e00d41a485ad11ae14940d388dd0ab610b40ab866f076e2e22045c587002e05cc2dd8683061a005c2c38093060a1fec2448297040a17ec01a84ef034e16ec2c3808b1011026e469885f0236220a03bc7530c5a1e5a00bc077013e0c3449e82970ad6140c0d38091126a003400b809d008a0f1c23c867880f710442108423100222d200bc017002201ec1e1407d8eaa026c345876680ef027c186845d00020c1414b8b6502fe01dc10181390146236c47188e50fda169424487d30bf6069c0d484ef0ab6044403e40a382fe00a402d8079087a10e203bc30d16ca05fc14b8305013e028c057806f060a122403b81110b3902be186893d16ca05fc05187cd12862024000845d06ca169403781270b5e11fc216875f041e12241b186b1063a17ec2fe8339119a13bc33f86690c820af422b838f0b1e0a9426884ea8147011c02d408b8116199204fc297030e118204ec1df0495026e3b383470ec5024e14b80e8812315f423384f6811704442ad407f806201fa043c5010f3d021602d87ee81031b1431f833c801f003c0d7809f04a501fe3fd887880fb116421a406f80de219a03cc3b3119d01de3f787c70d62054c0a2406f90d616bc43440698126053a033c11b11a1016e3fa85bb0701015e2e384f107c101561c5805f07ad014620d80ad0a522c1c33a86590b960ff4238804c80631fec018887e805300a42dd80290b6221ba014c02910e1013e2808b7c809b15dc1a78130808716c4432404180d21c6a01cc2b105d500d624981b10a422bfa011c421004500c62d88880800b104c002402f862615aa016c7d516ce1032015c507008500a62da886c804f137c2a94025862615bc27f4023811e037a00dc4230842221200cc15500de2d5a004c415001100161c68004801305343298806800f244c34a82e4800b0e941f640038afe04cc18582ec8003000400c81cd00460df400c8293010600040e580030a8e008c00d8009105a073c4b1869d008600140038190800b151c00286b50a45001e00380c704d5008e14e8018803700040e180198002002400c801b038e0744018837c803700641be802700360004004805b004a008a013c01b00320024000800306fa009c20f80eb01ce00a41c1402780b607ec35c808b0cce030c21380270053074c18188330aa5009e2a78b74804b2da4186835916e9008e00480010006006c20f86b900b603a418683c2803700640008009038a006c043802301ea0df2011c0e707060df200dc01906fa006c0018001001200a40e281c900320e0c1bd8325004606cc1cf8489060a009401a827f02e206e423b40258056009c55b8aa70372163445b88bd0b6222fa011c539015e0c1200dc019009e0df200cc0010012016c2818019038e074411a804108ce006c07281de8037000c00080090032074440a805b0082119c2818235038e00c40cb841f0a2607ec107803d00361ff400980a115ce03f452c401b8012000c20f81fb041e0314076802c80330c4c00c85030002002402d800303e200a402081db0036008c01780250071006e2818815003200240008197003603ac2a9856d09be0f7c1654041874e116a01cc50300360004004805b046a0064143825105de0802017c3270002002402d823502c2064448881b90556080403182188037000c004850303e200a44b18019018a008c2a9842901e6143c17780cb003500a612081fa8047140c00181f10a22258c0d385228033140c2c380010012016c0018365062e0e0c4b18815046a07c41bd816d00520c4411f80b900fa0b141d083270032154c20881f10ac200bc0418023006a00e413f80d3019a26944cf83bf02a21e8201ac067122d008e2b081f10b9a110c00d8023006a00e60dc818e806b01340668141077e206c3b9402f834e07c2013c28101a625f44d489a5004e267a015c92d122e243c49889231252009e255802a8047245c4878931010223ca00cc5110a72148c057820f004e0a3c3118621054a) (ReplayFast.packedGroup 6 0x1c400c81f504fe02d445c404b85f60e0c00b854d018e056c04b40218096014c05e8020807f02dc035401180221d5c1be401f86520de41464011802205ec00f80fb059d007e0ac801f00230364064829d01b200fc16682cf01120044060815b06fd036614e824c81830b7419482b7093e030205dc0ad0a520022058c2190be217a2057c05b1285010e2f6804280cf019c04b40a5856a01ba04ac09501ee10dc11b80da812b040405d408b88d60c6c095407d80ea0b92034c31500d1018623580a480bb2b3c56c823314a5006e00d8b3480670c4c2e740038266209c15680df038e000a016c201060a00cc02e817f0a060c5c40a829d072600b41bd82bf00ca0d8c03e809100c2126414e80330106011405c832e80fb01d4197851300cf14542a64065862e20542b68503053a0e4c2e983a700fa01d4045801d01b210aa016c29d062e140c016825f00c300742a6402d862e0a741bd850303e2005c2bf85d306aa0254022802c80bb227c182403385b20c1200ec29d061a0074289801700c2030c26284c106f60354081401d81fe0a7420f8065058603fc14e841f002e131400e85110185007614e80ff083e019400b82c5057e00040588033003a06ac07a8977098a041c12380610ae204342c3850301e6133c25584e906d61a1c03385dd038e06dc084401d80ca0a7407f841f002e0b1415f800104560b0c058803302be062454784c50186144454680af0b0e0e8408b801d00ba110c04787bf0b621eea00ec017021e08ac20f836500ce07840e3801d14ce133c25582d301cd02be00b80f900c901763a8808f0f7900ce00b803304260002019c0af053a03fc20f8065057e262c07f8017053a107c03282c5015e263c26283230586030c07c8511020e0e8424e89530066161c07a898f083e140c07984cf095613a434386890d3217ac02e811505a6019c0e38108815f005c10f800080cb01940ac8b4a803b007410f8215156d019618680ff053a005c10b841f074201942b1815f0312173404780f5015e09fc3ab858910a102be00b829d01fe107c1d080650ac6085c24e84b5002e057c0c485cd011e263c4bb80f504da2a3c10b841f0eae117408c84a303c2071c05781090b16042c01188da82331f043ca80470f85045e24e821504562a5a087c22b043e2a02084c10912dd043624e821312fd041e083898681e7260c07989a8821325c41098972820f265c10989ac820b09fc5a3410385920ca408640ff82b62d2a03dc9c7043a08cc03d89c681fb069400b40fb86ee007a039c0730d2103e60308b5881eb25ec4c68213133d03ce109899280e701cc4d0823114a903c623386ee81df10a408f40ed86da0002007c299001d03ae1f8803481af13e406b40d581aa005a069c0d3002d02e605c801681d30e641d0890302f5039629980e481cf18e417b402789b2009a052c315014903961d784f50b05037e15682ff058d0366298854c81af0c242d5404390c6010c430400587f2001432d85a30d4d020e27a8b7680c3083c030402d841e00b2007c00f0105005e00b8082806b00d404140d5841e0362069c20f0325034633c8082805f00bc04140cf841e2c9a066c19d0105026e04d80828197083c0d040c9841e2d6a063c20f1069031628f80828187083c29140c1841e082a05cc20f041102de0cd819502420c5416340b580c62432035c18517060c5403540b18162262c1098978816308ac10f8a7e80cf02c4033822b042623ba058c0b50456087c05840b58946084c4bd814112a102c6540814113dd02be4c9821f1511019e478821f1219019610b80650db609dc10a89f1085e2a5a032c06500ce0b9a040c59b0b3e21ea009c01301010296009863a8147004c326409f80262c2204ec0130c01026e00984ec8117004c165406b802601aa03ac0130c2d01b6009806c80df004c2524029805201ba018c0170062020a039c233046e2592038cb5d0f8d007e0388628803b2a244c1822b1535004e009801d003e06043a2401f802616ec0a1401d8026060439d401380ea007c039801d00260b0411180a7016e022c38986dd0e1a0d4c20e88231025022e0a4801280eb007400984410e39007e00e8013003e1b4c2ea8712803f01cc00e801f00260b0405b8427070e01d45a185d506c21bf43868b3f083a2bec1a686dc80eb004c00e84410da101ce00e80130aca1104385401d8026159400e812f0e3d00761b28013058202dc2b28387003a01cc36b86e7168606141a08361167a28ea039c01d06ca0b041a185b908fa007c00984090a4a02dc21383870da61b845a180750e02022c1b087330e4e04a42d6842d071a11543608afb0cda0ee40398932803b15a400e40758b361cfa00ec0130582088c05380b70e861b9c1a088130e56030420e8b8c8027007403a80130e8501d600e873e8027007400985b30e25007603a8013853a005c00984a1003a026c0528209012d026e00b84a1092e148a049c36f000101a6235806881171c042bb8742810b0e845af82ce810305f409180b502760474058407d837a1a7a03dc221137501de03b8945046e26fa03bc23304622532038c071046608c44af407192ae08dc4ff406784262544217897e80cb08ac10f89ef085e2a12018c40d164e08b200bc017052a0da200bc01702e6021401880650fe61b8c372806680cb00c4042801702e6))) (q (q (ReplayFast.packedGroup 6 0x5418980790b4a169c01c808f168a00dc212802a8013000400683f10046003c0328013001600b401d8529001100560218001001a0fc4011800f001600b4036803b03b2073400b80150032019c01080ad00ee1b1c03d4015801a073400b805f00020fc4011800f00ca010c28183130d3a01e42d285a10b4e004c13e800b005a01b401d854b002a104401c801b014e02b420780668037023c1f980dd006e178c20c85cb009a019a00bc0430a06000400683f10046003c03283130d3a004c005802d00da00ec29d8547002a1ad401c80bb00cd00562818015088e028a007c03b0002008c00683f100260d3c021850305a201b407685b306620c4c012887b001e01c404c812100c201a402481d9065a0172007c023000200341f880130b66010c28188dd001e03b401d834f0aee002c016812708b2005c2f985f50c5e13bc16b82a300720c4c1f084310bb600dc1c581d9064d005e093831307e2140c3cc8031028e044401b805f00560c9c2a383a1010a01ca009c047066e239a006c2d1001600b4011803b0086161c000807900260dbc13f8065008e16941a78503062600bc1fd8499099a022c04881df001a006c12f8037083e0f1c02f86ad008a154c10680d1082200e403f8329055e067c531401385a2008c02185870002004c02388e701da0cdc2818313005e0fec55684cd033e291a009c00f00760d3c168800b005a008c03680430026012c02480a9158628844e6856f00d602fc03083150a62005c0134013801e00ec1a782d1001600b4011806d00860264281831300260194019852504be00641fd8067015a002600480388067002c01680230076009c03380ad0a52122c51440278086140c000802300ca169c03c800b005a00ec2c38087006e01fc0748039158a2b1c5a28527011e067c1fd8a4a8027010c189800b005a008c036803b01da16cc00b8a1d0106272405688d70032021c00940198a6214cc051400f8c32010a005c0430c32010c007803f00e2006400e812700f203b4049800106ce0a7c011800b0aba239c08883370666033443e8049002e0cac15d8ac28033003c0768093053e010c0b38301002703a40448aaa801711f403c803d001e00e4021803f00e21164076809300020d9c14f802300da0b442bb81270026149400c85ad0102002c074808900662afa005c29f08ce1404027867b0b261444052800b0c39006622c842d0d761af427785f70cd20f8421881470746015401b4013808600f414f82f8801f00f414f80230076010c0008065008e1684007801d0aee0d3c00985ad0a4a0be2009c079008600fc03884590072000401180650b4a1aec27783e108622e4401b400f807a00e4011806500f20a7c03680430002059c009811d006e0014007833500b60ab401384930a6202842a8400f853e003c29880c50aa1003e180857f053e027c22284490166009c0298035001e0062013c57f0602027c156869f004e01f427d80a4807b10a401b8039084e0a7c021800100f203a4044800506ce024c0768abf15560c04019c04902fa288a002c0230076019402380670a520012011c0430082015c01b84670a02008c14f804f01de10a433d851103ae02742c8800b8a22119c03a803d0015008e01c804300a201e42298057006e059c2df85b9012600b4233803b012a236401980ad0afa008c0174051805a010c02b80370a02119c01d800102ce01e400e8095012e00cc225857d005e09fc056841b08a6014424080590cee19f42d284ef0bce10cc1c5851d0449025602b803700861404233804108320052025c6330095015e021875700f2158402b8038808301042dc863480db1cf403685b30e81012e04a804a814b01d404e80a48143030c289832e805b1134016401b86262e4a008c0110035025e008846e812b004458c404180220102044c0110141020e008828680ff0044352407980220842038c011016101b6008871080d700440c5406780222252032c0111149016e008887480b30044456405380220d7a025c0110fb901260088360808f0044453404380220df201dc01102c100e60088058802b0c4c00a40038242000a01bc011032100c60938164805300dc01d817a803f0314033401d8022010a00bc09301da2aa2008c441061a0074008829d092a05ea00ac2e50b2e15f403a4011853a11840ad829d003a025c0ca830d035a004418287570a0615b4033854d0aaa01bc05c8061009201140414011861a005c117892700220d5c1aa801f012e0cfc00a80291682140c069854c8053000404b81f3091202bc014827f015218c42ff82e904f60b4c4c582371549005600b8927000206ac0d6801106ae025c0ca81e103ee019c05c801500621224057827f020a02a411b89ce80630274055401f80220acc15682b9003a0a7400b837b003e025a008c01d053a004200cc03900d900460188017019e0c341c1817f06f60aa4008824d0032205415f806506c500660bf8187067e0062018c29d002e025c0bd80c70a9a140c029401980b601fc18283d9008e1a2c114807880230a74008817f08c100460088363123d004600b82fb0226197400c801100d6012c089801900620dd407e406b80620dd444f404b96c6035200cc2fb0cba05cc00b829d0706061c02581e10002140c02985050031014e06380cf0196072404a84888033250c182807f0912) (ReplayFast.packedGroup 3 0x1fc489893b1272151c007891a8027002400e80430602010c004801d0afe174401b80130cc61794005805f002a0044016401580120074021800501ca183c281802300ca002c016806d0076000400780e1014e02a4025817900b6038c19a808d07e203ac00f856d00dd004e03c8001004601942d283e10071003e0218009003a01e400280e50a0600dc000802300ca16942d3800b005a01b401d827d04fe00e45a2808d003e028a006c04300120c0400e40058012007402183010086002400e857f0ba200dc01c800500f10026005802d004600ec007800d00ce02b4004400d8086008c005802d001a00041f8800f00ca)) (q (ReplayFast.packedGroup 2 0x18c18080ed0112001c492400f8602059c281860f0ada0fc41fd80d70f4e026c014400d86620cdc43d400380120074021800502ce00dc076800106ce002c016803b00060c3c038804b01520e5440940058086140c00980050002008c03285a70086002400e800b005a1a1403880f1006e003403182e50022) (ReplayFast.packedGroup 1 0x10c004801d0afe23e4021802300da002c004801d000a0004001800d001e059c01b802d00e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17099 : (runProg 6 (evenMask 217) (s17099,get4 s17099 0) p17099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h110 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5424 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1068,(R Z7307 u16 16),Z1068,Z1068⟩,Z2022,Z3465⟩,⟨⟨(R u1 Z200 1),(R Z5751 u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1209,Z7568,Z1209,Z1209⟩,(R (R Z2457 u16 16) u46 46),Z3767⟩,⟨⟨Z400,(R (R Z6770 u16 16) u94 94),Z400,Z400⟩,(R u90 Z1443 90),(R u120 Z2671 120),(R Z4496 u112 112)⟩,⟨⟨Z809,Z6965,Z809,Z809⟩,(R Z1676 u128 128),(R u107 Z3041 107),(R (R Z4882 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5476 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R Z7335 u16 16),Z1104,Z1104⟩,Z2064,Z3546⟩,⟨⟨(R u78 Z287 78),(R (R Z5778 u106 106) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u120 Z1247 120),(R Z7603 u94 94),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R u113 Z2516 113),Z3830⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z6833,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,Z1468,(R u120 Z2773 120),(R Z4616 u126 126)⟩,⟨⟨(R Z906 u20 20),Z6997,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z1782 u102 102) u106 106),(R u64 Z3162 64),(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5540 u87 87) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z7414 u94 94),Z1128,Z1128⟩,(R u43 Z2224 43),Z3601⟩,⟨⟨(R Z351 u87 87),(R (R Z5816 u126 126) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1347 90),Z7664,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2553 113),Z3885⟩,⟨⟨Z579,Z6871,Z579,Z579⟩,Z1580,(R u120 Z2876 120),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨(R Z988 u87 87),(R Z7086 u94 94),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1856,(R u64 Z3283 64),(R (R Z5042 u106 106) u112 112)⟩⟩,⟨⟨⟨Z148,(R Z5667 u112 112),Z148,Z148⟩,⟨Z1155,(R Z7458 u94 94),Z1155,Z1155⟩,(R u43 Z2250 43),Z3708⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5862 u106 106) u126 126) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1397,(R Z7772 u94 94),Z1397,Z1397⟩,(R u113 Z2616 113),(R Z4236 u112 112)⟩,⟨⟨Z736,Z6933,Z736,Z736⟩,(R (R Z1623 u87 87) u127 127),Z2946,(R (R Z4821 u87 87) u112 112)⟩,⟨⟨(R u84 Z1031 84),(R Z7143 u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z1892 45),Z3375,Z5282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5430 u87 87) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1091 u87 87),(R Z7320 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R Z2043 u101 101) u111 111),Z3491⟩,⟨⟨(R u65 Z226 65),Z5758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u20 20) u56 56),Z7573,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u49 Z2496 49),Z3794⟩,⟨⟨Z405,(R Z6797 u94 94),Z405,Z405⟩,(R u84 Z1448 84),Z2681,(R Z4552 u127 127)⟩,⟨⟨(R u78 Z817 78),Z6969,(R u78 Z817 78),(R u78 Z817 78)⟩,(R u113 (R u65 Z1720 65) 113),(R u64 Z3065 64),(R Z4895 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5483 u102 102) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z7340 u16 16),Z1108,Z1108⟩,(R u120 Z2094 120),Z3555⟩,⟨⟨Z308,(R Z5786 u126 126),Z308,Z308⟩,⟨(R Z1278 u26 26),Z7644,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u49 Z2524 49),Z3849⟩,⟨⟨(R u43 Z531 43),(R Z6849 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1503,Z2807,(R (R Z4644 u102 102) u126 126)⟩,⟨⟨(R u84 Z922 84),(R Z7004 u94 94),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u107 Z1815 107),Z3176,(R Z5007 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5549 u87 87) u126 126),Z88,Z88⟩,⟨Z1140,(R Z7425 u94 94),Z1140,Z1140⟩,(R u107 Z2230 107),Z3635⟩,⟨⟨Z356,(R (R Z5829 u102 102) u112 112),Z356,Z356⟩,⟨(R (R u90 Z1355 90) u94 94),Z7682,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u113 Z2557 113),Z4012⟩,⟨⟨Z612,Z6889,Z612,Z612⟩,Z1587,(R u120 Z2885 120),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R u84 Z1019 84),Z7108,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1870,Z3319,(R (R Z5050 u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5700 u112 112) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1159,(R Z7492 u94 94),Z1159,Z1159⟩,(R u107 Z2277 107),Z3719⟩,⟨⟨Z382,(R (R Z5872 u126 126) u127 127),Z382,Z382⟩,⟨Z1408,(R Z7778 u94 94),Z1408,Z1408⟩,(R (R Z2650 u20 20) u56 56),Z4328⟩,⟨⟨(R Z749 u16 16),Z6940,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u64 Z1634 64),(R Z2971 u26 26),(R Z4858 u127 127)⟩,⟨⟨(R u84 Z1037 84),(R Z7176 u16 16),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1959,Z3412,(R (R Z5291 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5453 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,(R Z7325 u16 16),Z1096,Z1096⟩,Z2049,Z3500⟩,⟨⟨(R Z268 u14 14),(R (R Z5766 u102 102) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1238 84),(R Z7579 u94 94),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u113 Z2506 113),Z3800⟩,⟨⟨Z459,Z6810,Z459,Z459⟩,(R u90 Z1452 90),(R u113 Z2708 113),(R Z4570 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6975,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1752,(R Z3099 u128 128),(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5497 u106 106) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,(R (R Z7363 u16 16) u94 94),Z1112,Z1112⟩,(R Z2176 u46 46),Z3575⟩,⟨⟨Z328,(R Z5793 u102 102),Z328,Z328⟩,⟨(R u90 Z1284 90),(R Z7652 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u49 Z2528 49),Z3866⟩,⟨⟨(R u107 Z547 107),(R Z6853 u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1521,(R u120 Z2816 120),(R Z4672 u127 127)⟩,⟨⟨(R u90 Z927 90),Z7027,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u107 Z1828 107),(R u64 Z3267 64),(R Z5019 u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5574 u87 87) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1146 u94 94),(R Z7444 u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3654⟩,⟨⟨Z363,(R (R Z5836 u102 102) u127 127),Z363,Z363⟩,⟨Z1360,(R Z7734 u94 94),Z1360,Z1360⟩,(R u49 Z2578 49),Z4084⟩,⟨⟨Z616,Z6904,Z616,Z616⟩,Z1591,(R (R u120 Z2890 120) u128 128),(R Z4749 u126 126)⟩,⟨⟨(R u84 Z1023 84),Z7115,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1879,Z3326,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5707 u126 126) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1164,(R Z7531 u94 94),Z1164,Z1164⟩,(R u45 Z2309 45),Z3735⟩,⟨⟨Z387,Z6719,Z387,Z387⟩,⟨Z1413,(R Z7784 u94 94),Z1413,Z1413⟩,(R (R Z2654 u20 20) u56 56),(R Z4352 u112 112)⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z6947,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,(R u64 Z1643 64),(R (R Z2993 u106 106) u126 126),(R Z4867 u127 127)⟩,⟨⟨(R u84 Z1041 84),(R Z7218 u94 94),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R Z1967 u46 46),Z3420,(R (R Z5306 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5465 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,(R Z7330 u16 16),Z1100,Z1100⟩,Z2056,Z3519⟩,⟨⟨(R u78 Z275 78),(R Z5773 u127 127),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u120 Z1243 120),(R Z7599 u94 94),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u113 Z2511 113),Z3817⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z6821,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1458,Z2754,(R Z4584 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6980,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1778 u102 102) u106 106),(R Z3104 u128 128),(R Z4960 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5502 u112 112) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,(R (R Z7368 u16 16) u94 94),Z1122,Z1122⟩,(R u43 Z2212 43),Z3587⟩,⟨⟨(R Z347 u87 87),(R (R Z5809 u112 112) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1335 90),(R Z7656 u94 94),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2549 113),Z3881⟩,⟨⟨(R u107 Z556 107),Z6863,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1540 u14 14) u26 26),(R u120 Z2869 120),(R Z4698 u112 112)⟩,⟨⟨(R Z959 u20 20),(R (R Z7059 u16 16) u94 94),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1844,(R u64 Z3274 64),(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5580 u87 87) u112 112) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R Z7454 u94 94),Z1151,Z1151⟩,(R u43 Z2246 43),Z3680⟩,⟨⟨Z372,(R (R Z5852 u126 126) u127 127),Z372,Z372⟩,⟨Z1385,Z7744,Z1385,Z1385⟩,(R u113 Z2605 113),Z4206⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z6919 u16 16),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,Z1604,(R u49 Z2902 49),Z4803⟩,⟨⟨(R u84 Z1027 84),(R Z7139 u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1886,Z3357,Z5268⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5744 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1168,(R Z7535 u94 94),Z1168,Z1168⟩,(R u45 (R u43 Z2383 43) 45),Z3760⟩,⟨⟨Z392,Z6742,Z392,Z392⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z7791 u94 94),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,(R u84 Z2663 84),(R (R Z4416 u87 87) u126 126)⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z6960,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,(R Z1672 u94 94),(R u43 Z3019 43),(R Z4875 u127 127)⟩,⟨⟨Z1063,(R Z7294 u16 16),Z1063,Z1063⟩,Z2017,Z3460,(R Z5419 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5426 u87 87) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1088,(R Z7308 u16 16),Z1088,Z1088⟩,Z2029,Z3467⟩,⟨⟨(R u1 Z201 1),(R (R Z5752 u126 126) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1215,(R Z7569 u94 94),Z1215,Z1215⟩,(R u49 Z2490 49),Z3771⟩,⟨⟨Z402,(R Z6773 u16 16),Z402,Z402⟩,(R u84 Z1444 84),(R u120 (R u84 Z2672 84) 120),(R Z4512 u127 127)⟩,⟨⟨Z811,Z6966,Z811,Z811⟩,(R (R Z1677 u94 94) u128 128),(R u107 Z3045 107),(R (R Z4889 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5479 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z7336 u16 16),Z1105,Z1105⟩,Z2067,Z3547⟩,⟨⟨(R u78 Z290 78),(R Z5780 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1254,(R Z7634 u94 94),Z1254,Z1254⟩,(R u113 Z2518 113),Z3842⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z6839 u94 94),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1471,(R (R Z2785 u102 102) u126 126),(R Z4620 u127 127)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z7001 u94 94),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,Z1784,(R u64 Z3169 64),(R (R Z4974 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5541 u87 87) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,Z7417,Z1131,Z1131⟩,(R u43 Z2225 43),Z3613⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5823 u102 102) u106 106) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1348 90),Z7665,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2554 113),Z3886⟩,⟨⟨(R Z587 u16 16),Z6872,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1581,(R u120 Z2878 120),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u84 Z1016 84),Z7091,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1859,(R u64 (R Z3290 u56 56) 64),(R Z5044 u106 106)⟩⟩,⟨⟨⟨Z159,(R Z5670 u126 126),Z159,Z159⟩,⟨Z1156,Z7461,Z1156,Z1156⟩,(R u43 Z2251 43),Z3712⟩,⟨⟨(R Z379 u16 16),(R (R Z5866 u112 112) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1403,(R Z7773 u94 94),Z1403,Z1403⟩,(R u113 Z2617 113),(R Z4246 u126 126)⟩,⟨⟨(R Z746 u16 16),Z6934,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z1624 u87 87) u127 127),Z2958,(R (R Z4824 u87 87) u126 126)⟩,⟨⟨(R u84 Z1032 84),Z7149,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1947,Z3392,(R Z5284 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5446 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R Z7321 u16 16),Z1093,Z1093⟩,(R (R Z2044 u101 101) u111 111),Z3495⟩,⟨⟨(R u65 Z232 65),(R Z5759 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1225 u56 56),Z7574,(R Z1225 u56 56),(R Z1225 u56 56)⟩,(R u49 Z2499 49),Z3795⟩,⟨⟨(R u1 Z414 1),Z6800,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1449,(R u49 Z2682 49),Z4556⟩,⟨⟨(R Z828 u112 112),Z6971,(R Z828 u112 112),(R Z828 u112 112)⟩,Z1731,Z3067,(R (R Z4896 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5487 u102 102) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,(R Z7341 u16 16),Z1109,Z1109⟩,(R (R Z2097 u102 102) u112 112),Z3557⟩,⟨⟨Z309,(R Z5787 u127 127),Z309,Z309⟩,⟨(R Z1279 u26 26),Z7645,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u49 Z2525 49),Z3854⟩,⟨⟨(R u43 Z532 43),(R Z6850 u94 94),(R u43 Z532 43),(R u43 Z532 43)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),(R Z2808 u56 56),(R (R Z4648 u102 102) u127 127)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7005 u94 94),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R u107 Z1818 107),(R u64 Z3216 64),(R Z5010 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5550 u87 87) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u94 94),Z7427,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u107 Z2238 107),Z3641⟩,⟨⟨Z357,(R (R (R Z5830 u102 102) u112 112) u126 126),Z357,Z357⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z7699 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2558 113),(R Z4032 u112 112)⟩,⟨⟨Z613,(R Z6892 u94 94),Z613,Z613⟩,Z1588,(R (R u120 Z2887 120) u128 128),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u84 Z1020 84),(R Z7109 u94 94),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1874,Z3320,(R Z5054 u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z5701 u112 112) u127 127),Z172,Z172⟩,⟨Z1160,(R Z7503 u94 94),Z1160,Z1160⟩,(R u107 Z2278 107),Z3721⟩,⟨⟨Z383,(R Z6457 u94 94),Z383,Z383⟩,⟨Z1409,(R Z7779 u94 94),Z1409,Z1409⟩,(R (R Z2651 u20 20) u56 56),(R Z4337 u102 102)⟩,⟨⟨Z750,Z6941,Z750,Z750⟩,Z1636,(R Z2972 u26 26),(R Z4863 u112 112)⟩,⟨⟨(R u84 Z1038 84),(R (R Z7179 u16 16) u94 94),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1962,Z3413,(R (R Z5302 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5459 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1097,(R Z7327 u16 16),Z1097,Z1097⟩,Z2050,Z3501⟩,⟨⟨(R Z269 u14 14),(R (R Z5767 u102 102) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z7588 u94 94),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R u113 Z2507 113),Z3810⟩,⟨⟨Z474,Z6812,Z474,Z474⟩,(R u90 (R u84 Z1454 84) 90),(R u113 Z2714 113),(R Z4572 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6977,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1754,(R Z3100 u128 128),(R (R Z4903 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5498 u106 106) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,(R (R Z7365 u16 16) u94 94),Z1113,Z1113⟩,(R Z2177 u46 46),Z3581⟩,⟨⟨Z330,(R (R Z5794 u102 102) u126 126),Z330,Z330⟩,⟨(R u90 Z1286 90),(R Z7653 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u49 Z2529 49),Z3868⟩,⟨⟨(R u107 Z548 107),Z6856,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1523,(R u120 Z2819 120),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z956,(R Z7044 u94 94),Z956,Z956⟩,Z1833,(R u64 Z3268 64),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5575 u87 87) u106 106) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u94 94),Z7445,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u43 Z2243 43),Z3671⟩,⟨⟨Z365,(R (R (R Z5837 u102 102) u126 126) u127 127),Z365,Z365⟩,⟨Z1362,(R Z7735 u94 94),Z1362,Z1362⟩,(R u49 Z2579 49),(R Z4104 u112 112)⟩,⟨⟨Z617,Z6905,Z617,Z617⟩,Z1592,(R (R u120 Z2891 120) u128 128),(R Z4750 u127 127)⟩,⟨⟨(R u84 Z1024 84),(R Z7119 u94 94),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1882,Z3328,(R Z5220 u126 126)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5711 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1165,(R Z7532 u94 94),Z1165,Z1165⟩,(R u45 Z2310 45),Z3756⟩,⟨⟨Z388,(R Z6722 u94 94),Z388,Z388⟩,⟨Z1419,(R Z7787 u94 94),Z1419,Z1419⟩,(R u120 Z2659 120),(R Z4368 u127 127)⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z6950 u94 94),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,Z1657,(R u43 Z3005 43),(R Z4871 u112 112)⟩,⟨⟨Z1042,(R Z7229 u94 94),Z1042,Z1042⟩,(R Z1969 u46 46),Z3432,(R Z5310 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5468 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z7332 u16 16),Z1101,Z1101⟩,Z2058,Z3521⟩,⟨⟨(R u78 Z281 78),(R (R Z5774 u106 106) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u84 Z1244 84),(R Z7600 u94 94),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u113 Z2512 113),Z3818⟩,⟨⟨(R u78 Z486 78),Z6822,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u84 Z1459 84),(R Z2756 u56 56),(R Z4586 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6983 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1779 u102 102) u106 106),(R u45 Z3108 45),(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5506 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z7370 u16 16),Z1124,Z1124⟩,(R u43 Z2214 43),Z3591⟩,⟨⟨Z348,(R (R Z5810 u112 112) u127 127),Z348,Z348⟩,⟨(R u90 Z1337 90),(R Z7657 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2550 113),Z3882⟩,⟨⟨(R u107 Z557 107),Z6865,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1544 u14 14) u26 26),(R u120 Z2870 120),(R Z4700 u112 112)⟩,⟨⟨(R Z960 u20 20),Z7069,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1849,(R u64 Z3276 64),(R (R Z5031 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5584 u87 87) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R Z7455 u94 94),Z1152,Z1152⟩,(R u43 Z2247 43),Z3682⟩,⟨⟨(R Z375 u16 16),(R (R Z5854 u106 106) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1386,(R Z7769 u94 94),Z1386,Z1386⟩,(R u113 Z2612 113),Z4208⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z6920 u16 16),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,Z1610,(R u113 Z2928 113),(R Z4808 u112 112)⟩,⟨⟨(R u84 Z1028 84),(R Z7140 u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1887,Z3359,(R Z5272 u112 112)⟩⟩,⟨⟨⟨Z189,(R (R Z5745 u112 112) u126 126),Z189,Z189⟩,⟨Z1169,(R Z7536 u94 94),Z1169,Z1169⟩,(R u45 (R u43 Z2393 43) 45),Z3763⟩,⟨⟨Z394,Z6758,Z394,Z394⟩,⟨(R u90 Z1440 90),Z7797,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u120 Z2665 120),(R (R Z4420 u87 87) u127 127)⟩,⟨⟨(R u78 Z804 78),Z6961,(R u78 Z804 78),(R u78 Z804 78)⟩,(R (R Z1673 u94 94) u128 128),(R u107 Z3028 107),(R (R Z4878 u102 102) u112 112)⟩,⟨⟨Z1064,(R Z7295 u16 16),Z1064,Z1064⟩,Z2018,Z3462,(R Z5420 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5428 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1089 u87 87),(R (R Z7311 u16 16) u94 94),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2032,Z3488⟩,⟨⟨(R u1 Z206 1),(R Z5753 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1222 u20 20),Z7571,(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u49 Z2491 49),Z3774⟩,⟨⟨Z403,(R Z6784 u94 94),Z403,Z403⟩,Z1445,(R u120 (R u84 Z2673 84) 120),(R Z4536 u112 112)⟩,⟨⟨(R u78 Z814 78),Z6967,(R u78 Z814 78),(R u78 Z814 78)⟩,(R u49 (R u1 Z1688 1) 49),(R Z3047 u127 127),(R (R Z4892 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5480 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,(R Z7338 u16 16),Z1106,Z1106⟩,(R u120 Z2081 120),Z3551⟩,⟨⟨(R Z296 u102 102),(R (R Z5781 u112 112) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1275 u26 26),Z7639,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u113 Z2521 113),Z3843⟩,⟨⟨(R u43 Z519 43),Z6841,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1477,Z2787,(R (R Z4628 u102 102) u106 106)⟩,⟨⟨(R Z908 u26 26),(R Z7002 u94 94),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u43 Z1789 43),(R u64 Z3171 64),(R (R Z4977 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5546 u87 87) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z7419,Z1133,Z1133⟩,(R u107 Z2228 107),Z3620⟩,⟨⟨Z353,(R (R (R Z5826 u102 102) u106 106) u126 126),Z353,Z353⟩,⟨(R u90 Z1353 90),Z7668,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2555 113),Z3888⟩,⟨⟨(R Z588 u16 16),Z6886,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1584,(R u120 Z2879 120),(R Z4724 u126 126)⟩,⟨⟨(R u84 Z1017 84),(R Z7098 u94 94),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1862,Z3317,(R Z5048 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5671 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1157,Z7479,Z1157,Z1157⟩,(R u43 Z2252 43),Z3716⟩,⟨⟨Z380,(R (R Z5867 u112 112) u127 127),Z380,Z380⟩,⟨Z1404,(R Z7776 u94 94),Z1404,Z1404⟩,Z2626,(R Z4248 u126 126)⟩,⟨⟨(R Z747 u16 16),Z6936,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1625,(R Z2968 u26 26),(R (R Z4825 u87 87) u127 127)⟩,⟨⟨(R u84 Z1035 84),Z7167,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1955,Z3395,(R Z5289 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5449 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),(R Z7322 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R (R Z2046 u101 101) u111 111),Z3496⟩,⟨⟨Z247,(R Z5760 u127 127),Z247,Z247⟩,⟨(R (R Z1226 u20 20) u56 56),Z7575,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u49 Z2502 49),Z3797⟩,⟨⟨(R u65 Z440 65),Z6806,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u90 (R u84 Z1450 84) 90),(R u49 Z2688 49),(R Z4560 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6972,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1742,(R u64 Z3070 64),(R (R Z4897 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5489 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,(R (R Z7344 u16 16) u94 94),Z1110,Z1110⟩,(R u45 (R u43 Z2103 43) 45),Z3559⟩,⟨⟨Z310,(R (R Z5788 u126 126) u127 127),Z310,Z310⟩,⟨(R u90 Z1281 90),Z7647,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u49 Z2526 49),Z3860⟩,⟨⟨(R u107 Z542 107),(R Z6851 u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),(R Z2809 u56 56),(R Z4656 u112 112)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z7006 u94 94),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u107 Z1819 107),Z3237,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5553 u87 87) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u94 94),Z7428,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u107 Z2239 107),Z3652⟩,⟨⟨Z359,(R (R (R Z5831 u102 102) u112 112) u127 127),Z359,Z359⟩,⟨(R (R u90 Z1358 90) u94 94),Z7719,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,Z2575,(R Z4044 u126 126)⟩,⟨⟨Z614,Z6897,Z614,Z614⟩,Z1589,(R (R u120 Z2888 120) u128 128),(R Z4746 u112 112)⟩,⟨⟨(R u84 Z1021 84),Z7110,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1875,Z3322,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5705 u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1161,Z7508,Z1161,Z1161⟩,(R (R Z2294 u106 106) u112 112),Z3722⟩,⟨⟨Z384,(R Z6459 u94 94),Z384,Z384⟩,⟨Z1410,(R Z7782 u94 94),Z1410,Z1410⟩,(R Z2652 u20 20),(R Z4338 u102 102)⟩,⟨⟨Z758,Z6942,Z758,Z758⟩,(R u64 Z1638 64),(R u90 Z2976 90),Z4865⟩,⟨⟨(R u84 Z1039 84),(R Z7193 u94 94),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R Z1964 u46 46),Z3415,(R Z5304 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5461,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z7328 u16 16),Z1098,Z1098⟩,Z2053,Z3506⟩,⟨⟨Z270,(R Z5769 u112 112),Z270,Z270⟩,⟨Z1241,(R Z7597 u94 94),Z1241,Z1241⟩,(R u113 Z2508 113),Z3811⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z6815,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R u90 Z1455 90),(R u113 Z2720 113),Z4580⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1755,(R Z3101 u128 128),(R Z4931 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5500 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z7366 u16 16) u94 94),Z1114,Z1114⟩,(R Z2178 u46 46),Z3582⟩,⟨⟨Z331,(R (R Z5795 u102 102) u127 127),Z331,Z331⟩,⟨(R u90 Z1287 90),(R Z7654 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u49 Z2530 49),Z3875⟩,⟨⟨(R u107 Z551 107),Z6857,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1528,(R (R Z2839 u87 87) u127 127),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨(R Z957 u20 20),(R Z7055 u16 16),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1837,(R u64 Z3270 64),(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5578 u87 87) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,Z7449,Z1149,Z1149⟩,(R u43 Z2244 43),Z3672⟩,⟨⟨Z366,(R Z5844 u112 112),Z366,Z366⟩,⟨Z1365,(R Z7737 u94 94),Z1365,Z1365⟩,(R u49 Z2588 49),(R Z4116 u126 126)⟩,⟨⟨(R u45 Z634 45),(R Z6908 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1599,(R (R u120 Z2892 120) u128 128),(R Z4782 u126 126)⟩,⟨⟨(R u84 Z1025 84),(R Z7128 u94 94),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1884,Z3351,(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z185,(R Z5712 u112 112),Z185,Z185⟩,⟨Z1166,(R Z7533 u94 94),Z1166,Z1166⟩,(R u45 Z2311 45),Z3758⟩,⟨⟨Z390,Z6725,Z390,Z390⟩,⟨Z1423,(R Z7788 u94 94),Z1423,Z1423⟩,(R u120 (R u84 Z2661 84) 120),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z6956,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,Z1659,(R u43 Z3009 43),Z4873⟩,⟨⟨Z1044,(R Z7258 u94 94),Z1044,Z1044⟩,Z1996,Z3433,(R Z5311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5471 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z7333 u16 16),Z1102,Z1102⟩,Z2060,Z3540⟩,⟨⟨(R u78 Z284 78),(R Z5776 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z7601 u94 94),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u113 Z2513 113),Z3823⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z6823,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1466,(R Z2757 u56 56),(R Z4588 u127 127)⟩,⟨⟨Z883,Z6986,Z883,Z883⟩,(R Z1780 u102 102),(R u45 Z3115 45),(R Z4964 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5507 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z7402 u94 94),Z1125,Z1125⟩,(R u43 Z2216 43),Z3598⟩,⟨⟨(R Z349 u87 87),(R Z5814 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1341 90),(R Z7658 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2551 113),Z3883⟩,⟨⟨(R u107 Z558 107),Z6869,(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1545 u14 14) u26 26),(R u120 Z2872 120),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R u84 Z971 84),(R Z7073 u94 94),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1850,(R u64 Z3277 64),(R (R Z5034 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5585 u87 87) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1153,(R Z7456 u94 94),Z1153,Z1153⟩,(R u43 Z2248 43),Z3684⟩,⟨⟨Z376,(R (R (R Z5855 u106 106) u112 112) u126 126),Z376,Z376⟩,⟨Z1387,(R Z7770 u94 94),Z1387,Z1387⟩,(R u113 Z2613 113),Z4216⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R (R Z6923 u16 16) u94 94),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,(R Z1621 u127 127),(R u113 Z2934 113),(R Z4811 u126 126)⟩,⟨⟨(R u84 Z1029 84),(R Z7141 u94 94),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1888,Z3372,(R Z5275 u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5746 u112 112) u127 127),Z194,Z194⟩,⟨Z1201,Z7561,Z1201,Z1201⟩,(R u45 (R u43 Z2394 43) 45),Z3764⟩,⟨⟨Z395,(R Z6766 u16 16),Z395,Z395⟩,(R u90 (R u84 Z1441 84) 90),(R u120 (R u84 Z2667 84) 120),Z4476⟩,⟨⟨(R u78 Z805 78),(R Z6962 u94 94),(R u78 Z805 78),(R u78 Z805 78)⟩,(R (R Z1674 u94 94) u128 128),(R u107 Z3033 107),(R Z4880 u102 102)⟩,⟨⟨Z1065,(R (R Z7298 u16 16) u94 94),Z1065,Z1065⟩,Z2020,Z3463,(R Z5421 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5429 u87 87) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1090 u87 87),(R Z7317 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2041,Z3489⟩,⟨⟨(R u65 Z221 65),(R Z5756 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z7572,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u49 Z2495 49),Z3793⟩,⟨⟨Z404,Z6787,Z404,Z404⟩,Z1446,(R u84 Z2674 84),(R Z4548 u126 126)⟩,⟨⟨(R u78 Z815 78),Z6968,(R u78 Z815 78),(R u78 Z815 78)⟩,(R u113 (R u65 Z1714 65) 113),Z3052,(R (R Z4893 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5481 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z7339 u16 16),Z1107,Z1107⟩,(R u120 Z2085 120),Z3553⟩,⟨⟨Z300,(R (R Z5782 u112 112) u127 127),Z300,Z300⟩,⟨(R Z1276 u26 26),(R Z7643 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u49 Z2523 49),Z3848⟩,⟨⟨(R u43 Z522 43),Z6842,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1490,Z2805,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z7003 u94 94),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,(R u43 Z1804 43),(R u64 Z3173 64),(R (R Z4978 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5548 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,Z7424,Z1134,Z1134⟩,(R u107 Z2229 107),Z3633⟩,⟨⟨Z354,(R (R (R Z5827 u102 102) u106 106) u127 127),Z354,Z354⟩,⟨(R (R u90 Z1354 90) u94 94),Z7670,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u113 Z2556 113),Z4004⟩,⟨⟨(R Z590 u16 16),Z6887,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1586,(R u120 Z2882 120),(R Z4728 u127 127)⟩,⟨⟨(R u84 Z1018 84),Z7103,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1863,Z3318,(R (R Z5049 u112 112) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5699 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1158,Z7489,Z1158,Z1158⟩,(R u107 Z2276 107),Z3718⟩,⟨⟨Z381,(R (R (R Z5868 u112 112) u126 126) u127 127),Z381,Z381⟩,⟨Z1407,(R Z7777 u94 94),Z1407,Z1407⟩,Z2636,(R Z4252 u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z6937 u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u64 Z1629 64),(R Z2970 u26 26),(R Z4857 u126 126)⟩,⟨⟨(R u84 Z1036 84),(R Z7175 u16 16),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1956,Z3399,(R (R Z5290 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5452 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z7323 u16 16) u94 94),Z1095,Z1095⟩,(R (R Z2048 u101 101) u111 111),Z3498⟩,⟨⟨Z263,(R (R Z5763 u102 102) u112 112),Z263,Z263⟩,⟨(R (R Z1227 u20 20) u56 56),Z7576,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u49 Z2505 49),Z3799⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z6809 u94 94),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,(R u90 Z1451 90),(R u49 Z2694 49),(R Z4568 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6973 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1748,Z3076,(R Z4901 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5494 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,(R (R Z7353 u16 16) u94 94),Z1111,Z1111⟩,Z2175,Z3572⟩,⟨⟨Z320,(R (R Z5791 u102 102) u112 112),Z320,Z320⟩,⟨(R u90 Z1283 90),Z7648,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u49 Z2527 49),Z3861⟩,⟨⟨(R u107 Z545 107),(R Z6852 u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R (R Z1517 u77 77) u94 94) u125 125),(R Z2810 u56 56),(R Z4668 u126 126)⟩,⟨⟨(R u90 Z926 90),(R Z7007 u94 94),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u107 Z1827 107),(R u64 Z3265 64),(R Z5016 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5554 u87 87) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u94 94),Z7430,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u107 Z2240 107),Z3653⟩,⟨⟨Z360,(R (R Z5835 u102 102) u126 126),Z360,Z360⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z7733 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u49 Z2576 49),(R Z4048 u127 127)⟩,⟨⟨Z615,Z6898,Z615,Z615⟩,Z1590,(R u120 Z2889 120),Z4748⟩,⟨⟨(R u84 Z1022 84),Z7114,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1876,Z3324,(R (R Z5056 u126 126) u127 127)⟩⟩,⟨⟨⟨Z178,(R Z5706 u127 127),Z178,Z178⟩,⟨Z1163,(R Z7522 u94 94),Z1163,Z1163⟩,(R u45 Z2306 45),Z3724⟩,⟨⟨Z386,Z6718,Z386,Z386⟩,⟨Z1411,(R Z7783 u94 94),Z1411,Z1411⟩,(R (R Z2653 u20 20) u56 56),(R Z4350 u112 112)⟩,⟨⟨Z767,Z6946,Z767,Z767⟩,(R u64 Z1640 64),(R u90 Z2987 90),(R Z4866 u126 126)⟩,⟨⟨(R u84 Z1040 84),Z7215,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R Z1965 u46 46),Z3418,(R (R Z5305 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5463 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z7329 u16 16),Z1099,Z1099⟩,Z2054,Z3517⟩,⟨⟨(R Z272 u14 14),(R Z5772 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u120 Z1242 120),(R Z7598 u94 94),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u113 Z2509 113),Z3813⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z6820 u94 94),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u84 Z1457 84),Z2734,(R Z4582 u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6979,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1756,(R Z3103 u128 128),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5501 u112 112) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R Z7367 u16 16) u94 94),Z1115,Z1115⟩,(R u43 Z2210 43),Z3585⟩,⟨⟨Z335,(R Z5808 u112 112),Z335,Z335⟩,⟨Z1306,(R Z7655 u94 94),Z1306,Z1306⟩,(R u49 Z2532 49),Z3880⟩,⟨⟨(R u107 Z554 107),Z6860,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1534,(R u120 Z2867 120),(R (R Z4692 u106 106) u127 127)⟩,⟨⟨(R Z958 u20 20),(R Z7056 u16 16),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1838,(R u64 Z3271 64),(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5579 u87 87) u112 112) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R Z7453 u94 94),Z1150,Z1150⟩,(R u43 Z2245 43),Z3675⟩,⟨⟨Z369,(R (R Z5845 u112 112) u126 126),Z369,Z369⟩,⟨Z1383,(R Z7738 u94 94),Z1383,Z1383⟩,(R u113 Z2602 113),(R Z4120 u127 127)⟩,⟨⟨(R u78 Z708 78),(R Z6917 u16 16),(R u78 Z708 78),(R u78 Z708 78)⟩,Z1601,Z2893,(R Z4799 u87 87)⟩,⟨⟨(R u84 Z1026 84),(R Z7138 u94 94),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1885,Z3353,Z5255⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5731 u102 102) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1167,(R Z7534 u94 94),Z1167,Z1167⟩,(R (R u45 Z2312 45) u46 46),Z3759⟩,⟨⟨Z391,(R Z6739 u94 94),Z391,Z391⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z7789 u94 94),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,Z2662,(R (R Z4414 u87 87) u126 126)⟩,⟨⟨(R Z775 u111 111),Z6959,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1668,(R u43 Z3018 43),(R Z4874 u126 126)⟩,⟨⟨Z1057,(R Z7261 u94 94),Z1057,Z1057⟩,Z2008,Z3434,(R (R Z5312 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5472 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z7334 u16 16) u94 94),Z1103,Z1103⟩,Z2062,Z3545⟩,⟨⟨Z285,(R (R Z5777 u106 106) u126 126),Z285,Z285⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z7602 u94 94),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,(R u113 Z2515 113),Z3825⟩,⟨⟨(R u78 Z496 78),Z6826,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1467,(R u120 Z2764 120),(R Z4604 u112 112)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z6992 u94 94),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,(R Z1781 u106 106),(R u45 Z3121 45),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5508 u126 126) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z7411,Z1127,Z1127⟩,(R u43 Z2223 43),Z3599⟩,⟨⟨(R Z350 u87 87),(R Z5815 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1342 90),Z7660,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2552 113),Z3884⟩,⟨⟨Z565,Z6870,Z565,Z565⟩,Z1572,(R u120 Z2873 120),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z982,Z7078,Z982,Z982⟩,Z1853,(R u64 Z3280 64),(R (R Z5035 u102 102) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5586 u87 87) u126 126) u127 127),Z141,Z141⟩,⟨Z1154,(R Z7457 u94 94),Z1154,Z1154⟩,(R u43 Z2249 43),Z3707⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5856 u106 106) u112 112) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1391,(R Z7771 u94 94),Z1391,Z1391⟩,(R u113 Z2614 113),(R Z4234 u112 112)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),(R Z6928 u16 16),(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,(R (R Z1622 u87 87) u127 127),(R (R Z2942 u105 105) u125 125),(R Z4812 u127 127)⟩,⟨⟨(R u84 Z1030 84),(R Z7142 u94 94),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1889,Z3373,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5750 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,Z7567,Z1204,Z1204⟩,(R u45 (R u43 Z2395 43) 45),Z3765⟩,⟨⟨Z397,(R Z6767 u16 16),Z397,Z397⟩,(R u90 Z1442 90),(R u84 Z2669 84),Z4480⟩,⟨⟨(R u78 Z806 78),Z6964,(R u78 Z806 78),(R u78 Z806 78)⟩,(R (R Z1675 u94 94) u128 128),(R u107 Z3035 107),(R (R Z4881 u102 102) u126 126)⟩,⟨⟨Z1067,(R Z7303 u16 16),Z1067,Z1067⟩,Z2021,Z3464,(R (R Z5423 u87 87) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17099 ok17099)
