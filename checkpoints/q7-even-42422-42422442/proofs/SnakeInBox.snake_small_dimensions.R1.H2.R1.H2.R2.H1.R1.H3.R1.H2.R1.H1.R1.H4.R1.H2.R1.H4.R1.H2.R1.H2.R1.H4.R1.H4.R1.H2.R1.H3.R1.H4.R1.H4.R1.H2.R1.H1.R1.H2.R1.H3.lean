import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s34793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751809) (lf 7010609525898806263864) (lf 57349)) (node (lf 6862972516324592599178) (lf 900825483422752832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8657575993) (lf 1116988376643207214) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 1004417078864248894) (lf 1990885) (lf 1990885))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 109962706092056) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 9445525674049088651272) (lf 16712016103) (lf 16712016103))) (node (node (lf 1745045) (lf 3228009) (lf 1745045) (lf 1745045)) (node (lf 101717107957927) (lf 837756396002148382) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223433) (lf 9298167931624653324364) (lf 6510223433) (lf 6510223433)) (node (lf 17248919761) (lf 9445561706144642564110) (lf 17248919761) (lf 17248919761))) (node (node (lf 1400995) (lf 138551552344088) (lf 1400995) (lf 1400995)) (node (lf 139101174472891) (lf 9150593953745941037086) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272277) (lf 1004396186532397094) (lf 15101272277) (lf 15101272277)) (node (lf 141303956299961) (lf 6936777503711955402790) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597575) (lf 3318163) (lf 9445588753031174275132) (lf 1597575)) (node (lf 15906250925) (lf 1135017070347386952) (lf 15906250925) (lf 15906250925)) (node (lf 1597507) (lf 927847087897952320) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 6272532570977943535624) (lf 7047258181) (lf 7047258181))) (node (node (lf 112161729888388) (lf 3522881) (lf 112161729888388) (lf 112161729888388)) (node (lf 11289920815357227327522) (lf 1135002771930857496) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5302231115) (lf 9298276005921082507318) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 7010609499510527197192) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759285257) (lf 3195253) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1008900885134966814) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 950360685572194312) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 6936804515414115024916) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811084653856798556166) (lf 11544059944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091053) (lf 918829986595848232) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 1071979318270083114) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 8781695105466144456742) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 9445795918614033694780) (lf 13221568645)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412634141899923931268) (lf 1117015864433901664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310794) (lf 3359055) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685041813) (lf 1116994970222805016) (lf 12685041813) (lf 12685041813)) (node (lf 14027432133) (lf 9150485886046581620800) (lf 14027432133) (lf 14027432133)) (node (lf 15906676941) (lf 8707745983091911983112) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627467) (lf 3441021) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 8264961087021922041886) (lf 16711622839) (lf 16711622839)) (node (lf 729159) (lf 1004399483456716814) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 7231916400593078714404) (lf 16443662549) (lf 16443662549))) (node (node (lf 31339370061863) (lf 116561320181844) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405487) (lf 900825483422728232) (lf 106115691405487) (lf 106115691405487)) (node (lf 8389369933) (lf 1153044111965552688) (lf 8389369933) (lf 8389369933)) (node (lf 70926889361469) (lf 8560145027595900534826) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 11543052312) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 9150449847353957941294) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 6936741458422261956616) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520901284) (lf 954875276826345496) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 131405532717199) (lf 9298276011418640646208) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 6494001589552452780046) (lf 16040714415) (lf 16040714415))) (node (node (lf 8191210140077751713934) (lf 107214597963800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 9150449838557864919070) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 950356289404665892) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 8560145024297365651492) (lf 16577880247) (lf 16577880247))) (node (node (lf 89462576903014139050622984) (lf 1008901984982138926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356260913) (lf 1008919572671741992) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345474257) (lf 1153044112502423608) (lf 141302345474257) (lf 141302345474257)) (node (lf 1720445434587889726) (lf 9002857881465015205936) (lf 1720445434587889726) (lf 1720445434587889726))))) (node (node (node (node (lf 90119) (lf 17249018081) (lf 8707709980683172020280) (lf 90119)) (node (lf 8633913991695749628042) (lf 927848738507571264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691421873) (lf 954863188104085558) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 1099000917376532542) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3506487) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 123156845821976) (lf 1450033) (lf 1450033)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 7674647250169005228040) (lf 16712016073) (lf 16712016073))) (node (node (lf 3691192343) (lf 3195245) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 927828389891735582) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448525) (lf 9150593983432754987092) (lf 14027448525) (lf 14027448525)) (node (lf 17248886961) (lf 8560136005003482988558) (lf 17248886961) (lf 17248886961))) (node (node (lf 1315106069458231330) (lf 819744752982736926) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12685107373) (lf 100067101294632) (lf 12685107373) (lf 12685107373)) (node (lf 16711950553) (lf 1004406082137194534) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 7010609516003201613862) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8781532987974186729532) (lf 1597587)) (node (lf 1433647) (lf 1008918479804039244) (lf 1433647) (lf 1433647)) (node (lf 1663171) (lf 1135012670757371968) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7674485120582419595272) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301985295) (lf 3227973) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 918834384642424856) (lf 12282388627) (lf 12282388627)) (node (lf 8634004080183119200394) (lf 9150449853951027707962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 8707709954294892953608) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080595987) (lf 3342709) (lf 2080595987) (lf 2080595987)) (node (lf 31339772715033) (lf 6862972508620426952734) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 950373879711924232) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 6494001601647080685604) (lf 16846315699) (lf 16846315699))) (node (node (lf 127005875364007) (lf 107215269134376) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 1116988373152940072) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 1004403883784994864) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 9445525692740786323498) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 8560172060188781084734) (lf 11074183301)) (node (lf 61026049810447) (lf 94568603435032) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302198343) (lf 7084369475098456277038) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 8781388844198808289288) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288457225) (lf 3490127) (lf 3288457225) (lf 3288457225)) (node (lf 16443138197) (lf 927847081589604376) (lf 16443138197) (lf 16443138197)) (node (lf 15906611405) (lf 8265060184905422045248) (lf 15906611405) (lf 15906611405)) (node (lf 15906480301) (lf 8707800026287440527368) (lf 15906480301) (lf 15906480301))) (node (node (lf 1810581) (lf 3408255) (lf 1810581) (lf 1810581)) (node (lf 1531963) (lf 7379535385880762466334) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 1004406080526581774) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 9445525689442251440164) (lf 16712114405) (lf 16712114405))) (node (node (lf 57728185999399) (lf 136352529481848) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691307167) (lf 1008911876090232872) (lf 106115691307167) (lf 106115691307167)) (node (lf 1843421) (lf 1044957721042681906) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658288700) (lf 8560226092389193351210) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 105015105904807) (lf 105557411561496) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729796874249) (lf 9298059828740921819182) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 8560054936911655288840) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 954876376337989656) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 8265069196502723313736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936173) (lf 8781397854696597929998) (lf 17248936173) (lf 17248936173))) (node (node (lf 532511) (lf 107215269134360) (lf 532511) (lf 532511)) (node (lf 9224227824150620029082) (lf 9150485867354883948574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002143725928598) (lf 950362886474530852) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528440393833) (lf 9445777891021384646692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10994736881380318601250) (lf 878307492667850806) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 4362592313) (lf 1117009263874179112) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214564942032) (lf 1004417078730031164) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067577) (lf 7674728336952530599984) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1106053) (lf 1157563659344150720) (lf 9445588750832151019576) (lf 1106053)) (node (lf 130304007577771) (lf 1008913531800387648) (lf 130304007577771) (lf 130304007577771)) (node (lf 141300197728433) (lf 864793394579767354) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 1071984269629177960) (lf 1925283) (lf 1925283))) (node (node (lf 1663115) (lf 3178813) (lf 1663115) (lf 1663115)) (node (lf 1369129474381430824) (lf 837765192095219736) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 128107668906121) (lf 7822338321638029361206) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 7010591485112017682440) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 3342701) (lf 10671546503) (lf 10671546503)) (node (lf 135801968418983) (lf 1134993975837786142) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 122606687248422) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362330144944) (lf 9445579720543152078862) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 11611185285) (lf 900827138461597726) (lf 11611185285) (lf 11611185285)) (node (lf 1581245) (lf 116559775957032) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 1071979318001647654) (lf 680011) (lf 680011)) (node (lf 136904835801273) (lf 8707709970787567370278) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 8781587031169715273788) (lf 2483101701)) (node (lf 61026184060971) (lf 954876383787122766) (lf 61026184060971) (lf 61026184060971)) (node (lf 46734412128261) (lf 1135017068803883080) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 9002650693891923230728) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697611) (lf 3375433) (lf 113811198697611) (lf 113811198697611)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 59929625468997) (lf 9298086856935755857978) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639378441399517260) (lf 7231979435594699227144) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 1302683) (lf 3424633) (lf 1302683) (lf 1302683)) (node (lf 66524816023593) (lf 7822203200455068467230) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771141) (lf 1062972116733624328) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936103172250681444) (lf 7674593222366639472676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1035927981531652258) (lf 116561319460904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228341807) (lf 954863182198259752) (lf 4228341807) (lf 4228341807)) (node (lf 2056347) (lf 950367285326413872) (lf 2056347) (lf 2056347)) (node (lf 1135045111048913082) (lf 7010609518202224869418) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 9445777908613570691140) (lf 1006706695)) (node (lf 61027123585039) (lf 864777994168942616) (lf 61027123585039) (lf 61027123585039)) (node (lf 15503794375) (lf 7084387489496965791790) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 6936723444023752441864) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436219407) (lf 3391829) (lf 5436219407) (lf 5436219407)) (node (lf 12416491669) (lf 1135012667535654936) (lf 12416491669) (lf 12416491669)) (node (lf 61028197523471) (lf 8265069192104676802624) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999))) (node (node (lf 2080563215) (lf 3539327) (lf 2080563215) (lf 2080563215)) (node (lf 34638576115755) (lf 8264979101420431556638) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 1071979316391034894) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 7010609514903689986084) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727649128485) (lf 900815593925050414) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015642808479) (lf 1008916274136809512) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810637) (lf 1004406083345154104) (lf 1810637) (lf 1810637)) (node (lf 9445872513900345131196) (lf 8560118009296671146032) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2751668233) (lf 3457327) (lf 2751668233) (lf 2751668233)) (node (lf 131404458746027) (lf 116553870016536) (lf 131404458746027) (lf 131404458746027)) (node (lf 99135754527527676485861384) (lf 9298077843139431333934) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738601) (lf 6936768480020026228744) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1243006692703223812) (lf 3490145) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307680295) (lf 1008922871206674456) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523156041) (lf 9298276015816687157320) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927441) (lf 7010555459613533536270) (lf 16040927441) (lf 16040927441))) (node (node (lf 6510092313) (lf 113262784528408) (lf 6510092313) (lf 6510092313)) (node (lf 68723839311931) (lf 9150503881753393463326) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901717) (lf 1004417077119418404) (lf 8120901717) (lf 8120901717)) (node (lf 70926621024313) (lf 6936768496512700645414) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 102816082665643) (lf 1008913531129298998) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738222010417) (lf 1135043453861691432) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 1062972120223285308) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 9003056039848619868208) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8560145037491505184828) (lf 1597573)) (node (lf 15906218155) (lf 1135014321366990912) (lf 15906218155) (lf 15906218155)) (node (lf 1153027620231151800) (lf 1116994973712973882) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1099008066416705644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1417355) (lf 3162431) (lf 1417355) (lf 1417355)) (node (lf 12953460909) (lf 927837185984806936) (lf 12953460909) (lf 12953460909)) (node (lf 8560262138234951729288) (lf 8265096208204882935862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 3342703) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 900814494077878302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229322191048) (lf 1004393985495842824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153051262549885104) (lf 9003074035555431710734) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1368103) (lf 1008895937332641822) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 819750793317302312) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 1004403883382341674) (lf 1810643) (lf 1810643)) (node (lf 9187586568371679461560) (lf 7674701309857208188966) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 8781695117560772362300) (lf 4630814725)) (node (lf 34637904994319) (lf 1135020368882270286) (lf 34637904994319) (lf 34637904994319)) (node (lf 125907840344261) (lf 1117005968829251662) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7674512142180183867400) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 3375437) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416606373) (lf 918836583665713176) (lf 12416606373) (lf 12416606373)) (node (lf 12249124504285802504260) (lf 7527172407557188288576) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726093) (lf 9002866866674037407752) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671579283) (lf 3187075) (lf 10671579283) (lf 10671579283)) (node (lf 11511308769138242404392) (lf 6863008537417445982238) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9003002018649834406036) (lf 1153044109281198088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028083) (lf 6936741473815424745508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26940786663461) (lf 138551552344104) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309023) (lf 954865381221548072) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1044957720908464176) (lf 6510321741) (lf 6510321741)) (node (lf 68727732019261) (lf 8707709972986590625834) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9445795942803289505896) (lf 9597689991)) (node (lf 97318524510351) (lf 954849988058529816) (lf 97318524510351) (lf 97318524510351)) (node (lf 15503777927) (lf 7379562416274619760686) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 8781397851398063046664) (lf 16040927463) (lf 16040927463))) (node (node (lf 663601) (lf 3359063) (lf 663601) (lf 663601)) (node (lf 16443220133) (lf 1008916274136809496) (lf 16443220133) (lf 16443220133)) (node (lf 12322920481182758518798) (lf 9150539929242110165056) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040943823) (lf 9445804897225986129928) (lf 16040943823) (lf 16040943823))) (node (node (lf 999886538786652302) (lf 11544059928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911276715) (lf 7527136360068471586846) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 1004399483859370004) (lf 2023635) (lf 2023635)) (node (lf 974903) (lf 8707709969688055742500) (lf 974903) (lf 974903))) (node (node (lf 31339370061833) (lf 927837191689322542) (lf 31339370061833) (lf 31339370061833)) (node (lf 864796144030826654) (lf 1008918473160097832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 1044957721445335096) (lf 1826975) (lf 1826975)) (node (lf 9445872510601273245884) (lf 7674692308155511570480) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384938639) (lf 95669054717976) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035271) (lf 9150539919346505515054) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 8560081958509419560968) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220755) (lf 3228003) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855654) (lf 1135030259721961496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223439) (lf 8265096220299510841420) (lf 6510223439) (lf 6510223439)) (node (lf 16040730801) (lf 6936777490517815869454) (lf 16040730801) (lf 16040730801))) (node (node (lf 352291) (lf 123158389325848) (lf 352291) (lf 352291)) (node (lf 173731159212093) (lf 9298086841542593069086) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510288921) (lf 1071979317867429924) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445145505848) (lf 8560081975002093977638) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 129205167038635) (lf 1008908582051905594) (lf 129205167038635) (lf 129205167038635)) (node (lf 70922862567473) (lf 918829993038544942) (lf 70922862567473) (lf 70922862567473)) (node (lf 876611) (lf 1153024867290472508) (lf 876611) (lf 876611)) (node (lf 70926889394241) (lf 9445579740334361378866) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 90117) (lf 17249050849) (lf 7231970454783723536440) (lf 90117)) (node (lf 8633913991695816810658) (lf 900827140743299136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8657575985) (lf 1135002775152721966) (lf 8657575985) (lf 8657575985)) (node (lf 1876163) (lf 1044957721847988286) (lf 1876163) (lf 1876163))) (node (node (lf 13422895238) (lf 3408183) (lf 13422895238) (lf 13422895238)) (node (lf 8781505959783715651726) (lf 112161729380376) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 8264979114614571089974) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 6789203534629336137736) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408773) (lf 3309929) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 864777994169024542) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396644407632502292552) (lf 9298276018015710412876) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248919729) (lf 7010609502809062080526) (lf 17248919729) (lf 17248919729))) (node (node (lf 1466531) (lf 107212987236382) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 9298167906335885885470) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1004399485067329574) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 8560090982201348735014) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3326211) (lf 7674728343549600366652) (lf 1204363)) (node (lf 12684992677) (lf 927853686511222860) (lf 12684992677) (lf 12684992677)) (node (lf 565315) (lf 954868685662224448) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 6789041405042750504968) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 837769590141796376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 13893214411) (lf 7379562422871689527354) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825410057) (lf 3228021) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558569) (lf 1116987276192055326) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 1004403881100640264) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 9445561709443177447444) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811120682653817520134) (lf 100066497314856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 927837185984806952) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1153044111562899498) (lf 2056415) (lf 2056415)) (node (lf 8389615675) (lf 9445777892120896274470) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1220741) (lf 3522841) (lf 9445804925813288452156) (lf 1220741)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 8412670170696942895236) (lf 1135030262943416416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3408207) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443220147) (lf 1135009369000722456) (lf 16443220147) (lf 16443220147)) (node (lf 15906513101) (lf 9298059838636526469184) (lf 15906513101) (lf 15906513101)) (node (lf 15906676909) (lf 9002893888271801679880) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269909) (lf 3506557) (lf 1269909) (lf 1269909)) (node (lf 136902151184567) (lf 9150404802561591132190) (lf 136902151184567) (lf 136902151184567)) (node (lf 974937) (lf 950360685974847502) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 7674638258362913259556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26940786663433) (lf 123156846370912) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 918839882200645672) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 1004403883919212594) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366077) (lf 9445588743135569625130) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155279) (lf 95660598951960) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874309) (lf 9298023799943902789678) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7010528434717234380808) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520901268) (lf 1008918473160097816) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 131405532684431) (lf 7822338331533634011208) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 6936723447322287325198) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 253977) (lf 102265520603160) (lf 253977) (lf 253977)) (node (lf 138001260109995) (lf 9298023791147809767454) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 1004399484933111844) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 9445588739837034741796) (lf 16577781943) (lf 16577781943))) (node (node (lf 89464347826477860678582280) (lf 1008913530592428078) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4362592317) (lf 1117005965339246632) (lf 4362592317) (lf 4362592317)) (node (lf 9445746397716005191888) (lf 1004407183125233724) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1720445434319454270) (lf 9445579739234849751088) (lf 1720445434319454270) (lf 1720445434319454270))))) (node (node (node (node (lf 155655) (lf 17249018049) (lf 8781496956978144444472) (lf 155655)) (node (lf 97318390292645) (lf 954868685058244672) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115691389105) (lf 1008906383632629814) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 1153044112905076798) (lf 1892547) (lf 1892547))) (node (node (lf 1171595) (lf 3522871) (lf 1171595) (lf 1171595)) (node (lf 3288719401) (lf 136350985551896) (lf 3288719401) (lf 3288719401)) (node (lf 128107668971721) (lf 9298023804341949300790) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 9002812823478508863496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3691241495) (lf 3244397) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 954849988058611742) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573321) (lf 9298167936022699835476) (lf 123709085573321) (lf 123709085573321)) (node (lf 15638077617) (lf 8707709957593427836942) (lf 15638077617) (lf 15638077617))) (node (node (lf 10773348921001831055364) (lf 878301993499017246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 139100906021037) (lf 102266124582952) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711885001) (lf 1004407181648838694) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 7231970444888118886438) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 9445615774628938547260) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 1117004868713644108) (lf 26941189349415) (lf 26941189349415)) (node (lf 1613893) (lf 954873083708735560) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8559928836122088685576) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 3260741) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308953267) (lf 927841584031383576) (lf 16308953267) (lf 16308953267)) (node (lf 1679437) (lf 9298059835337991585850) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 8781496930589865377800) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3959676955) (lf 3252619) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 7084333437505344225310) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 1004417075240370184) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338427527) (lf 109964249595944) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592287) (lf 1135002771930857512) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 950362887279837232) (lf 1728667) (lf 1728667)) (node (lf 16980598971) (lf 8560090984400371990570) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 8560226103384309628990) (lf 13221666949)) (node (lf 34637770711055) (lf 783713199668314136) (lf 34637770711055) (lf 34637770711055)) (node (lf 6912860231) (lf 7822239238048180518958) (lf 6912860231) (lf 6912860231)) (node (lf 7986815079) (lf 9445471630853560107016) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435940873) (lf 3539279) (lf 5435940873) (lf 5435940873)) (node (lf 12685090981) (lf 954868679756480536) (lf 12685090981) (lf 12685090981)) (node (lf 8707854109071898132676) (lf 9150503900445091135552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 8781587002582412951560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1810621) (lf 3441023) (lf 1810621) (lf 1810621)) (node (lf 34638710399027) (lf 7527109338470707314718) (lf 34638710399027) (lf 34638710399027)) (node (lf 12618104419557378146326) (lf 1004407180038225934) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712114389) (lf 6936804524210208047140) (lf 16712114389) (lf 16712114389))) (node (node (lf 57727112241161) (lf 138550009159804) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309487) (lf 1116998268757737512) (lf 105015911309487) (lf 105015911309487)) (node (lf 16980353237) (lf 1062972119552196658) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 6936777509209513541680) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 109955994943512) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485877828) (lf 7822338317239982850094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8781415865796572561416) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 1008919572671741976) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125265038) (lf 9298086864632337252424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 6936741461720796839950) (lf 16040960209) (lf 16040960209))) (node (node (lf 794655) (lf 109964249595928) (lf 794655) (lf 794655)) (node (lf 9224227824150619963546) (lf 9298059819944828796958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1004406082002976804) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 6936741474914936373286) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10994736874783047434250) (lf 918841538581725238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 70922862583865) (lf 1135023662652096552) (lf 70922862583865) (lf 70922862583865)) (node (lf 1153045214564909264) (lf 1044951124644003900) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 8658067553) (lf 8560172052492199690288) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 9445777902016500924472) (lf 1138821)) (node (lf 11611234469) (lf 1116998271643877440) (lf 11611234469) (lf 11611234469)) (node (lf 141300197695665) (lf 900822191598796858) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1099005867393450088) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3244349) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783085) (lf 864786790262095896) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443769540) (lf 8265060179407863906358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 7231952413996934955016) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 3162479) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 783720903766032414) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 1004380791356112904) (lf 14027432137) (lf 14027432137)) (node (lf 1071986469257216176) (lf 8560145012202737745934) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 15369347237) (lf 918841536971112478) (lf 15369347237) (lf 15369347237)) (node (lf 16980123837) (lf 123156845821992) (lf 16980123837) (lf 16980123837)) (node (lf 1007691) (lf 1099000915765919782) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360920) (lf 8781496947082539794470) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 9002947960054632546364) (lf 4630585349)) (node (lf 34637904994343) (lf 1008919577168183374) (lf 34637904994343) (lf 34637904994343)) (node (lf 97926681079912863791333380) (lf 1008918478260535372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 9445372551661757775880) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3408201) (lf 96217938911367) (lf 96217938911367)) (node (lf 133603213631667) (lf 1135007169977434136) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114947140) (lf 9298113878533520130106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 7674701293364533772296) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1269907) (lf 3449251) (lf 1269907) (lf 1269907)) (node (lf 66524816023577) (lf 8264925058224903012382) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 1099000913752653832) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 8560036937906308562980) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1035923583015338118) (lf 123156241842216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228341791) (lf 1008906378532012072) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956932425629850) (lf 1004410480854859824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 7231970447087142141994) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 9445831951809099235396) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 900806791724777496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512007) (lf 7600896323561772761134) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 7010510420318724866056) (lf 7449927719) (lf 7449927719))) (node (node (lf 401417) (lf 3424597) (lf 401417) (lf 401417)) (node (lf 16443187365) (lf 918844280247222296) (lf 16443187365) (lf 16443187365)) (node (lf 12322920481182758551622) (lf 9150512907644345892928) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449960527) (lf 9445777875628221857800) (lf 7449960527) (lf 7449960527))) (node (node (lf 4228112399) (lf 123158389325859) (lf 4228112399) (lf 4228112399)) (node (lf 105016045559987) (lf 9150422816960100646942) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023641) (lf 1099000914155307022) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 7231970443788607258660) (lf 2023543) (lf 2023543))) (node (node (lf 31338833158153) (lf 900827139535339566) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327662) (lf 1117002666804314152) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2072797) (lf 1004407182856798264) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345000124) (lf 9445561724836340236336) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4899151881) (lf 3178801) (lf 4899151881) (lf 4899151881)) (node (lf 131403384971407) (lf 123151745089560) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614661) (lf 7822347324439237607470) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 7010555456314998652936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 1117009263874179096) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750412365) (lf 7822347340931912024140) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927409) (lf 8707655914397899292686) (lf 16040927409) (lf 16040927409))) (node (node (lf 794689) (lf 116559171977240) (lf 794689) (lf 794689)) (node (lf 173727132655674) (lf 9298077834343338311710) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973385241) (lf 1044951123033391140) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943320) (lf 7010555472807673069606) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 96218878664843) (lf 1135014320695902262) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575929) (lf 819750801236213806) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 1071979319478042684) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 9445804919216218685488) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 8707718990081450033212) (lf 1138823)) (node (lf 11879686309) (lf 927851487487967304) (lf 11879686309) (lf 11879686309)) (node (lf 1153027620231151792) (lf 1135009372222488634) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 1153051261945249900) (lf 1876069) (lf 1876069))) (node (node (lf 1679499) (lf 3211583) (lf 1679499) (lf 1679499)) (node (lf 105564995961004) (lf 954858784151683096) (lf 105564995961004) (lf 105564995961004)) (node (lf 8560262142083443769480) (lf 9298113876334496874550) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 8781478916191355863048) (lf 16846282987) (lf 16846282987))) (node (node (lf 31337759301653) (lf 3482023) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 918828892587393054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 950356287525617672) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 9445831922122285285390) (lf 1990771) (lf 1990771))) (node (node (lf 30239724216359) (lf 1008913529518686238) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548461) (lf 837765192095219752) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 1004406082405629994) (lf 1810635) (lf 1810635)) (node (lf 9445854497302006923448) (lf 8560145025396877279270) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1122437) (lf 3408153) (lf 9003056046445689634876) (lf 1122437)) (node (lf 61027123601455) (lf 1008922877850550356) (lf 61027123601455) (lf 61027123601455)) (node (lf 117111478853765) (lf 1135020367338766414) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 3391821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416606357) (lf 927843783054671896) (lf 12416606357) (lf 12416606357)) (node (lf 14027432139) (lf 7600959383852160712768) (lf 14027432139) (lf 14027432139)) (node (lf 15906726061) (lf 9445588724443871952904) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671579275) (lf 3219847) (lf 10671579275) (lf 10671579275)) (node (lf 11511308769138242404376) (lf 7084369466302363254814) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9002984002601856041108) (lf 1004392886386851854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320661) (lf 6789194542823244169252) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31338833174565) (lf 109962706837576) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 1008908577555300392) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 1062972119417978928) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 8781496949281563050026) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 9445831973799331790956) (lf 10134560903)) (node (lf 131403519221931) (lf 1008893184392282136) (lf 131403519221931) (lf 131403519221931)) (node (lf 8486430125394151096454) (lf 7527136368864564609070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023082331226120) (lf 3424599) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16443220117) (lf 1117002666804314136) (lf 16443220117) (lf 16443220117)) (node (lf 12322920480632667160590) (lf 9298113881832055013440) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040943791) (lf 9445831918823750402056) (lf 16040943791) (lf 16040943791))) (node (node (lf 999903581552459926) (lf 13087637528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911276699) (lf 7600923336363444011038) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 1004407180440879124) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 8781496945983028166692) (lf 16712130803) (lf 16712130803))) (node (node (lf 57728186064937) (lf 927848737299611694) (lf 57728186064937) (lf 57728186064937)) (node (lf 860289795624386718) (lf 1117004865827602472) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 1062972119954849848) (lf 1843297) (lf 1843297)) (node (lf 8657952831) (lf 8560136023695180660784) (lf 8657952831) (lf 8657952831)))) (node (node (node (lf 9195012228) (lf 3195187) (lf 9195012228) (lf 9195012228)) (node (lf 131404458745999) (lf 100067101294616) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455614601) (lf 9150593962542034059310) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 8707655911099364409352) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14295408787) (lf 3342691) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1135043453861691416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248919785) (lf 8781451897892126474254) (lf 17248919785) (lf 17248919785))) (node (node (lf 417827) (lf 136350381572120) (lf 417827) (lf 417827)) (node (lf 12953559227) (lf 8265096195010743402526) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 1099000915631702052) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300021) (lf 8707655927592038826022) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 129204227498123) (lf 1008913531397734458) (lf 129204227498123) (lf 129204227498123)) (node (lf 8657575997) (lf 927837192293302318) (lf 8657575997) (lf 8657575997)) (node (lf 106994141370981130044981282) (lf 1153037515701092412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926620958785) (lf 7231979458684443410482) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 155653) (lf 17249050817) (lf 7674692312553558081592) (lf 155653)) (node (lf 8633859947400709554314) (lf 918839888039215168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96718788228421268288241712) (lf 864791195556511798) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 1062972120357503038) (lf 1876131) (lf 1876131))) (node (node (lf 13422895236) (lf 3424567) (lf 13422895236) (lf 13422895236)) (node (lf 8781505959783715618958) (lf 113261241024536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906181) (lf 9297996782744185028662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016101) (lf 6936777487219280986120) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 900806791724859422) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 9150593980134220103758) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906513073) (lf 7231970431693979353102) (lf 15906513073) (lf 15906513073))) (node (node (lf 1351717) (lf 107213927727134) (lf 1351717) (lf 1351717)) (node (lf 1548475) (lf 9298275992726942973982) (lf 1548475) (lf 1548475)) (node (lf 16711885013) (lf 1004403883113906214) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 6936804525309719674918) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335435) (lf 3350935) (lf 8560172059089269456956) (lf 1335435)) (node (lf 15906218149) (lf 954875282128011340) (lf 15906218149) (lf 15906218149)) (node (lf 1614019) (lf 1008911881190768704) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 6936615357632695353352) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154370575) (lf 3178821) (lf 3154370575) (lf 3154370575)) (node (lf 11289920815357025861650) (lf 864791188308672536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15772278987) (lf 7527136375461634375738) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 7674692286165279014920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84628054252196339615170568) (lf 3277173) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 1135001674701570078) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 1004406080123928584) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 8560136008302017871892) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 107214597963816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592315) (lf 954858784151683112) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 1004400585250062384) (lf 1826971) (lf 1826971)) (node (lf 1007675) (lf 6936768498711723900970) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3359007) (lf 9445831947411052724284) (lf 1351813)) (node (lf 34637770743823) (lf 1135043458626453624) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412670172895966150788) (lf 1135043457082949752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 7674584199774221926408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12013838485) (lf 900825483422728216) (lf 12013838485) (lf 12013838485)) (node (lf 14832738501) (lf 7600977398250670227520) (lf 14832738501) (lf 14832738501)) (node (lf 16980484301) (lf 9445615746041636225032) (lf 16980484301) (lf 16980484301))) (node (node (lf 1548443) (lf 3359103) (lf 1548443) (lf 1548443)) (node (lf 16711688377) (lf 9297978755151535980574) (lf 16711688377) (lf 16711688377)) (node (lf 729111) (lf 1004403881503293454) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 8560081973902582349860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57727649128487) (lf 123158389948512) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372719) (lf 927847081589604392) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1004407182454145074) (lf 15101305037) (lf 15101305037)) (node (lf 68726792364093) (lf 7674728333653995716650) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 131404458762415) (lf 100059182333976) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120437257) (lf 7822320302841473335342) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3473755) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 1117004865827602456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8781650092566125297862) (lf 8265060189303468556360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 7010510423617259749390) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4362330137) (lf 107214866432024) (lf 4362330137) (lf 4362330137)) (node (lf 7010609527555859234970) (lf 7822320294045380313118) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1630359) (lf 1004400584444756004) (lf 1630359) (lf 1630359)) (node (lf 1117028513516142774) (lf 8560226089090658467876) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1400875) (lf 1116999921649516590) (lf 1400875) (lf 1400875)) (node (lf 70922862583869) (lf 1135020364117164072) (lf 70922862583869) (lf 70922862583869)) (node (lf 1013431976714764496) (lf 950367286131720252) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1720442135784570942) (lf 8560145030894435418160) (lf 1720442135784570942) (lf 1720442135784570942))))) (node (node (node (node (lf 155659) (lf 141303956119745) (lf 9445579743632896262200) (lf 155659)) (node (lf 103915728511147) (lf 954870336271843392) (lf 103915728511147) (lf 103915728511147)) (node (lf 141300197744825) (lf 1116992774689718326) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1153037516237963332) (lf 1990891) (lf 1990891))) (node (node (lf 1269899) (lf 3211577) (lf 1269899) (lf 1269899)) (node (lf 4362477615) (lf 138550008840216) (lf 4362477615) (lf 4362477615)) (node (lf 119311039013001) (lf 7822320307239519846454) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 9445534681248343408648) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3260781) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 1008893184392364062) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448521) (lf 9298276022413756923988) (lf 14027448521) (lf 14027448521)) (node (lf 17248690353) (lf 8781496933888400261134) (lf 17248690353) (lf 17248690353))) (node (node (lf 10773348921001831055364) (lf 878304192522305566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16980091067) (lf 105564659515432) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454554312) (lf 1044957720237375526) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641107641) (lf 7674692302657953431590) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1089541) (lf 3522833) (lf 8560226102284798001212) (lf 1089541)) (node (lf 34637904994347) (lf 1117004870861127756) (lf 34637904994347) (lf 34637904994347)) (node (lf 46734412161093) (lf 1008916279237279816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8707502788712033533960) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3293509) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550824083) (lf 954863182198259736) (lf 12550824083) (lf 12550824083)) (node (lf 59928551710789) (lf 7822338323837052616762) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399517284) (lf 9002857859474782650376) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3959644179) (lf 3375481) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136281) (lf 7379481342685233922078) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762089264516544363790356) (lf 1044951121154342920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 127005875298439) (lf 112163272884264) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 837769590141796392) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 1004406082808283184) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 9445534699940041080874) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 9445804926912800079934) (lf 13221798021)) (node (lf 61027123585063) (lf 819741997224149016) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302181895) (lf 8264961095818015064110) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 6494001586253917896712) (lf 7047274567) (lf 7047274567))) (node (node (lf 401423) (lf 3211601) (lf 401423) (lf 401423)) (node (lf 12685090965) (lf 1008911876090232856) (lf 12685090965) (lf 12685090965)) (node (lf 1695823) (lf 9298077853035035983936) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 9002947931467330224136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 120958896783508) (lf 3473791) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638710399019) (lf 7600896314765679738910) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 1044957718626762766) (lf 1777875) (lf 1777875)) (node (lf 16980549861) (lf 8560118002699601379364) (lf 16980549861) (lf 16980549861))) (node (node (lf 31339370061861) (lf 138551552737404) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911309471) (lf 1135012667535654952) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 1071979318806954034) (lf 1810645) (lf 1810645)) (node (lf 139105067245805) (lf 6936804530807277813808) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 112155286634520) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 8265060175009817395246) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 9445498652451324379144) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1117005965339246616) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092016033906830) (lf 9150593976835685220424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960177) (lf 9002776797980024717326) (lf 16040960177) (lf 16040960177))) (node (node (lf 532505) (lf 112161125400600) (lf 532505) (lf 532505)) (node (lf 9224218816401005428890) (lf 7822338308443889827870) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 1004407181514620964) (lf 6510288981) (lf 6510288981)) (node (lf 70926621122617) (lf 8560054953404329705510) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10994736881380117200906) (lf 927848737836482614) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 4362592305) (lf 1117015860944044072) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 1044957721713770556) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 9445615768031868780592) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7231979464182001549372) (lf 1204357)) (node (lf 130303739125925) (lf 1116999922857476160) (lf 130303739125925) (lf 130303739125925)) (node (lf 869299194305118384) (lf 954865387127341114) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1153049062116687976) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3277117) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 900815587817930776) (lf 11879702701) (lf 11879702701)) (node (lf 7969930299079227113608) (lf 9298077847537477845046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 7674674271766769500168) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3211631) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 819749700785061918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206733) (lf 950349690455752712) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362329948336) (lf 9002947934765865107470) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 15369281669) (lf 927848736225869854) (lf 15369281669) (lf 15369281669)) (node (lf 12953559213) (lf 136350985551912) (lf 12953559213) (lf 12953559213)) (node (lf 12765696388744587329562) (lf 1153044111294464038) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9445854497302812360888) (lf 9002857875967457067046) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 9445669817824467091516) (lf 2483200005)) (node (lf 26941189316623) (lf 1008919579315667022) (lf 26941189316623) (lf 26941189316623)) (node (lf 97926681115941660810297348) (lf 1117004869317623884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3424585) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273685835922) (lf 864793387331960856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12249052440094493458500) (lf 9150593969139103825978) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1639378441399468108) (lf 8560145008904202862600) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 66524279021593) (lf 9150368773764572102686) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003002018649834406084) (lf 1152996279988150280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 8781397866791225835556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1035927981061849222) (lf 123158389325864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638307647519) (lf 1116992771199516712) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 1004417077924724784) (lf 1810525) (lf 1810525)) (node (lf 70926889607229) (lf 7674692304856976687146) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 9445777915210640457808) (lf 2617368583)) (node (lf 97318524510375) (lf 918821190502694936) (lf 97318524510375) (lf 97318524510375)) (node (lf 15503843527) (lf 8264979110216524578862) (lf 15503843527) (lf 15503843527)) (node (lf 7986798631) (lf 7674593206973476683784) (lf 7986798631) (lf 7986798631))) (node (node (lf 663561) (lf 3473749) (lf 663561) (lf 663561)) (node (lf 16443187349) (lf 927851479636181016) (lf 16443187349) (lf 16443187349)) (node (lf 12322785372643846045710) (lf 9298086860234290741312) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449731119) (lf 9003074032256896827400) (lf 7449731119) (lf 7449731119))) (node (node (lf 10551816850382935736334) (lf 107212987154456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399648939) (lf 9297996769550045495326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 1153044109683851278) (lf 1777815) (lf 1777815)) (node (lf 991351) (lf 7674692301558441803812) (lf 991351) (lf 991351))) (node (node (lf 57728185999397) (lf 918829992434565166) (lf 57728185999397) (lf 57728185999397)) (node (lf 864796144299327646) (lf 1135017065582231592) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 7010609521500759752752) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4899282953) (lf 3211569) (lf 4899282953) (lf 4899282953)) (node (lf 105015105872015) (lf 136347495235608) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147973) (lf 9150512897748741242926) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 7231916385199915925512) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1243039678052057092) (lf 3539297) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638307581975) (lf 1135023662652096536) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465229) (lf 8265069198701746569292) (lf 5436465229) (lf 5436465229)) (node (lf 17248936145) (lf 9002803819577788989454) (lf 17248936145) (lf 17248936145))) (node (node (lf 303139) (lf 116561319460888) (lf 303139) (lf 303139)) (node (lf 1423205656265465914) (lf 8265069173412979130398) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510288969) (lf 1044957720103157796) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445950812216) (lf 7231916401692590342182) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 129204361732267) (lf 878307492936286266) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862567481) (lf 837765199745728558) (lf 70922862567481) (lf 70922862567481)) (node (lf 942183) (lf 1098994320172548156) (lf 942183) (lf 942183)) (node (lf 70926889590881) (lf 9445831940813982957616) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 8781505966376422457404) (lf 1204359)) (node (lf 12685025453) (lf 1008916280780783688) (lf 12685025453) (lf 12685025453)) (node (lf 1153027620231119024) (lf 900825490133680192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 1153052361456877678) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 1466419) (lf 1008901980485435416) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 9150593966940080570422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677893641) (lf 3359091) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 927836091842150430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 1004399483054063624) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 6936723450620822208532) (lf 7852679219) (lf 7852679219))) (node (node (lf 88858040197222780681601030) (lf 1116999920575774750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 864786790262095912) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 9445854496202495295672) (lf 9445588740936546369574) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 9445777904215524180028) (lf 10000343173)) (node (lf 61026184060943) (lf 1135023667417153620) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670172896167502018) (lf 1008922876307046484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3457357) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443187379) (lf 954865381221548056) (lf 16443187379) (lf 16443187379)) (node (lf 15906480331) (lf 7822320312737077985344) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 7674728314962298044424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12550660251) (lf 3391869) (lf 12550660251) (lf 12550660251)) (node (lf 11511308769138242289688) (lf 7527091324072197799966) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9003002017000365523092) (lf 1004393985898496014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 6936768495413189017636) (lf 16712114419) (lf 16712114419))) (node (node (lf 22542605918217) (lf 109964250415176) (lf 22542605918217) (lf 22542605918217)) (node (lf 96111964126363120197550110) (lf 1116994970222805032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 1071979318672736304) (lf 6241820749) (lf 6241820749)) (node (lf 70926889558077) (lf 9445579735936314867754) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155303) (lf 1116979577059786776) (lf 105015240155303) (lf 105015240155303)) (node (lf 1646665) (lf 7600923345159537033262) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9445480638052814864392) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3473751) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 1135017065582231576) (lf 16443023509) (lf 16443023509)) (node (lf 131405666967755) (lf 9150593972437638709312) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 6936642382528994508814) (lf 16040911055) (lf 16040911055))) (node (node (lf 999903581552459918) (lf 95668450738200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138001528610995) (lf 7822284265248361283614) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 1004393987374891044) (lf 1827015) (lf 1827015)) (node (lf 16712130791) (lf 9002857874867945439268) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128457) (lf 954858789453594670) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 1135019264605519912) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 1071979319209607224) (lf 8657838161) (lf 8657838161)) (node (lf 1720445434587955310) (lf 8707709976285125509168) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 109960357789828) (lf 3227955) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 102266124582936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 9298167915131978907694) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 8781442887394336833544) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1220741) (lf 3178857) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407757334) (lf 94568603516958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 9298113888429124780108) (lf 5436448841) (lf 5436448841)) (node (lf 15906709713) (lf 6936804512115580141582) (lf 15906709713) (lf 15906709713))) (node (node (lf 1351843) (lf 136352529055768) (lf 1351843) (lf 1351843)) (node (lf 106115557187757) (lf 9150539910550412492830) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973286937) (lf 1153037514090479652) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 9002803832771928522790) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102816082649227) (lf 1116999922454822970) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362543153) (lf 954858790057574446) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1153044112770859068) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 8560145031993947045938) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 548869) (lf 141304224555201) (lf 8560136028093227171896) (lf 548869)) (node (lf 8633913990596238000266) (lf 918841539252813888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691421881) (lf 900819992575541302) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 1071979319612260414) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3473719) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 116559775957016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502109321) (lf 8265006136212335362102) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 7010564463514253410312) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080579607) (lf 3178861) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 918821190502776862) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573325) (lf 9298276019115222040654) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248886993) (lf 7674692289463813898254) (lf 17248886993) (lf 17248886993))) (node (node (lf 1315073083908046852) (lf 878297595452440606) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16980091067) (lf 95669054717992) (lf 16980091067) (lf 16980091067)) (node (lf 15101272265) (lf 950362886608748582) (lf 15101272265) (lf 15101272265)) (node (lf 141303956283577) (lf 8560118003799113007142) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8707746011679214305340) (lf 1597579)) (node (lf 8707709976289488486564) (lf 954875284275494988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630403) (lf 1116998272247857216) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7010402333927667777544) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301854223) (lf 3195205) (lf 5301854223) (lf 5301854223)) (node (lf 12550856883) (lf 900819985864507416) (lf 12550856883) (lf 12550856883)) (node (lf 13893197963) (lf 8265006138411358617658) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8560136001704948105224) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3309941) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 6715398556030482104350) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1004407179635572744) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9445579723841686962196) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 105564055535656) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 1008901980485435432) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 950360688256548912) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 7010555475006696325162) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1613957) (lf 3440927) (lf 7674728344649111994430) (lf 1613957)) (node (lf 61027123585067) (lf 86864103194648) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630279) (lf 6863008546213539004462) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455))) (node (node (lf 122889) (lf 3457359) (lf 122889) (lf 122889)) (node (lf 16443138213) (lf 918839882200645656) (lf 16443138213) (lf 16443138213)) (node (lf 15906480325) (lf 7822338327135587500096) (lf 15906480325) (lf 15906480325)) (node (lf 16980484269) (lf 8560226073697495678984) (lf 16980484269) (lf 16980484269))) (node (node (lf 1548437) (lf 3383707) (lf 1548437) (lf 1548437)) (node (lf 136352328261814) (lf 7084387480700872769566) (lf 136352328261814) (lf 136352328261814)) (node (lf 974919) (lf 950362884998135822) (lf 974919) (lf 974919)) (node (lf 16980582645) (lf 8707655926492527198244) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338833174537) (lf 136350985904248) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691372703) (lf 954868679756480552) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980386013) (lf 950373882530496562) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 8560172049193664806954) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 102258474024984) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7674611221371986198536) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520786580) (lf 1135019264605519896) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8191291231262545068174) (lf 9298077857433082495048) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960233) (lf 8560036925811680657422) (lf 16040960233) (lf 16040960233))) (node (node (lf 6509813785) (lf 105564055535640) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150620029098) (lf 8265042151815214858270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023575) (lf 1004403882979688484) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 8781695104366632828964) (lf 2039929) (lf 2039929))) (node (node (lf 10994520702000933650442) (lf 1135014320159031342) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 35738356228145) (lf 1008922871206674472) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564942040) (lf 950373883201585212) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 8781505959779352690736) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 7674701319752812838968) (lf 77978150488493595035746308)) (node (lf 11879686315) (lf 1008911880586788928) (lf 11879686315) (lf 11879686315)) (node (lf 141300197744817) (lf 1135007173199233078) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 1062977070374420584) (lf 1925315) (lf 1925315))) (node (node (lf 1400971) (lf 3227961) (lf 1400971) (lf 1400971)) (node (lf 4362477609) (lf 819750793317302296) (lf 4362477609) (lf 4362477609)) (node (lf 128107132035209) (lf 9298059833138968330294) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 6936804508817045258248) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159251) (lf 3309933) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 1116979577059868702) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101206735) (lf 9298276029010826690656) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362330144976) (lf 9002857862773317533710) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1315106069256880132) (lf 878307491057238046) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953559213) (lf 109962706092072) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 1062972118746890278) (lf 1007709) (lf 1007709)) (node (lf 141303956185273) (lf 8560136018197622521894) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 8707800054874742849596) (lf 1409359877)) (node (lf 26941189349391) (lf 1135019269370642508) (lf 26941189349391) (lf 26941189349391)) (node (lf 55531042086981) (lf 1117002670294368328) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3342661) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308986035) (lf 1008906378532012056) (lf 16308986035) (lf 16308986035)) (node (lf 59928820162629) (lf 9298077849736501100602) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860933196) (lf 9445579717244617195528) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3959644171) (lf 3408249) (lf 3959644171) (lf 3959644171)) (node (lf 35737953443865) (lf 7527055295275178770462) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 1044957718224109576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 7010510435711887654948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 819750800901554310) (lf 113262784528424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228341815) (lf 864791188308672552) (lf 4228341815) (lf 4228341815)) (node (lf 1663131) (lf 1004407182319927344) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 6936804527508742930474) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9445669822222513602628) (lf 1105927)) (node (lf 61026049777679) (lf 837756396002066456) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893181639) (lf 9297978763947629002798) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535))) (node (node (lf 663567) (lf 3375445) (lf 663567) (lf 663567)) (node (lf 16443220153) (lf 1116998268757737496) (lf 16443220153) (lf 16443220153)) (node (lf 61028331806735) (lf 7822347334334842257472) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 9445669789237164769288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 33539064487979) (lf 7822257243650597011486) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 1062972117136277518) (lf 1827033) (lf 1827033)) (node (lf 16980549845) (lf 9445561718239270469668) (lf 16980549845) (lf 16980549845))) (node (node (lf 26940786647049) (lf 864786796906020910) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911243935) (lf 954873077803057192) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 1153044112099770418) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 7010591507102250238000) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1677795335) (lf 3326251) (lf 1677795335) (lf 1677795335)) (node (lf 105015105904783) (lf 113254932480024) (lf 105015105904783) (lf 105015105904783)) (node (lf 99135754527527676485877768) (lf 9150503890549486485550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500738633) (lf 6789194527430081380360) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46730922074117) (lf 3440993) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930791) (lf 1135020364117164056) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 9298167929425630068808) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 6936768483318561112078) (lf 17248936169) (lf 17248936169))) (node (node (lf 794649) (lf 112163272884248) (lf 794649) (lf 794649)) (node (lf 1548349) (lf 8265060166213724373022) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1004410480049553444) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 6789194543922755797030) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 90068884532267569981440010) (lf 954870335600754742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 70922862583857) (lf 1135030259721961512) (lf 70922862583857) (lf 70922862583857)) (node (lf 876645) (lf 1062965523153518652) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 8560226095687728234544) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 7674701321951836094524) (lf 1335429)) (node (lf 12684992683) (lf 1135012670153392192) (lf 12684992683) (lf 12684992683)) (node (lf 9445602264933595545776) (lf 1008908582655885370) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1597603) (lf 1153049062921994344) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3326269) (lf 13624500363) (lf 13624500363)) (node (lf 12953460911) (lf 918829986595848216) (lf 12953460911) (lf 12953460911)) (node (lf 8560226109437932765320) (lf 9298086854736732602422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091))) (node (node (lf 819742003734659206) (lf 3285391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 864785697058848798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206729) (lf 1004392885984198664) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362061512880) (lf 9003056021156922195982) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1026915284114751620) (lf 954870333990141982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139101174472877) (lf 138550008840232) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827037) (lf 1004399485335765034) (lf 1827037) (lf 1827037)) (node (lf 9445854497302812229816) (lf 9445579733737291612198) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 8707908141265799938108) (lf 4630683653)) (node (lf 61026184060967) (lf 1117005970372755534) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115943859833552900) (lf 1008919577772163150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 6936642379230459625480) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 3457353) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685090995) (lf 900822184887795736) (lf 12685090995) (lf 12685090995)) (node (lf 12249124504285802504266) (lf 9298167921729048674362) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16980484331) (lf 8781505937789120135176) (lf 16980484331) (lf 16980484331))) (node (node (lf 1532059) (lf 3506553) (lf 1532059) (lf 1532059)) (node (lf 11511056563710617518104) (lf 9297942726354516951070) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8117540287063797563540) (lf 1153037512211431432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936103172250566740) (lf 9445480653445977653284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8486322024707295297670) (lf 138549404860456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 1135007169977434152) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1044951123838697520) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 8560136020396645777450) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 9445831958406169002064) (lf 4765048839)) (node (lf 105015240155307) (lf 927828389891653656) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165191) (lf 9297996778346138517550) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219401) (lf 3490133) (lf 5436219401) (lf 5436219401)) (node (lf 12684927125) (lf 954873077803057176) (lf 12684927125) (lf 12684927125)) (node (lf 12322920481182758551566) (lf 8265096213702441074752) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13503516619794991923246) (lf 9445795890026731372552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105014031999119) (lf 13086556184) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001394393267) (lf 7379562407478526738462) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728711) (lf 1004393986301149204) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 8560136017098110894116) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727112224777) (lf 918841538044854318) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144299262110) (lf 927853678659469352) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1827023) (lf 950373882933149752) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 7231970450385677025328) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746023) (lf 138546786926616) (lf 131404458746023) (lf 131404458746023)) (node (lf 110514274869385) (lf 8265096203806836424750) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 7674638242969750470664) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1243039678253408260) (lf 3162467) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93694038668630720082395158) (lf 1117015860944044056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436465225) (lf 9150512914241415659596) (lf 5436465225) (lf 5436465225)) (node (lf 17248936113) (lf 9445525677347623534606) (lf 17248936113) (lf 17248936113))) (node (node (lf 319523) (lf 123156241842200) (lf 319523) (lf 319523)) (node (lf 173731159187514) (lf 9150512888952648220702) (lf 173731159187514) (lf 173731159187514)) (node (lf 8120967257) (lf 1062972118612672548) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 7674638259462424887334) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102815948431499) (lf 927848738104918074) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362575921) (lf 900815594529030190) (lf 4362575921) (lf 4362575921)) (node (lf 942187) (lf 1099000917242314812) (lf 942187) (lf 942187)) (node (lf 70926889590849) (lf 8560136024794692288562) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 9002866895261339729980) (lf 1335431)) (node (lf 130304812916909) (lf 1135017068199903304) (lf 130304812916909) (lf 130304812916909)) (node (lf 1153027620096901296) (lf 918839888643194944) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1153055659991761012) (lf 7852597349) (lf 7852597349))) (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 11289668611578869858322) (lf 1116988373152940056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9445561702846107680776) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410069) (lf 3178869) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 954857689606422558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 828737103797354504) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 6936768486617095995412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88859811120685952419553314) (lf 1135014319085289502) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 2072765) (lf 900815587817930792) (lf 2072765) (lf 2072765)) (node (lf 1810587) (lf 1062972119015325738) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 8560226090190170095654) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 8781713131959281877052) (lf 11074084997)) (node (lf 34637770743847) (lf 1117015865977405536) (lf 34637770743847) (lf 34637770743847)) (node (lf 7822338331541218279556) (lf 1117009267364134996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190347636870) (lf 3490125) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12685041829) (lf 1008908577555300376) (lf 12685041829) (lf 12685041829)) (node (lf 130306155323589) (lf 8265042170506912530496) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 8560172030501967134728) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550627475) (lf 3416479) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 7822239229252087496734) (lf 12953526455) (lf 12953526455)) (node (lf 729171) (lf 1004396184921784334) (lf 729171) (lf 729171)) (node (lf 16980549875) (lf 7010555471708161441828) (lf 16980549875) (lf 16980549875))) (node (node (lf 57727112241189) (lf 116559776604244) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 1135009369000722472) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369941) (lf 1099000916437008432) (lf 8389369941) (lf 8389369941)) (node (lf 70926889492541) (lf 7231979454286396899370) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 97318524477583) (lf 1134993975837704216) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 6789167505832317108232) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (node (lf 846777896962130068) (lf 927853678659469336) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 131405666967695) (lf 9298167925027583557696) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 6936714440123032567822) (lf 16040911023) (lf 16040911023))) (node (node (lf 999903581552427150) (lf 107214061027352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911211163) (lf 8265006123018195828766) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 1004396186398179364) (lf 2023647) (lf 2023647)) (node (lf 16712130743) (lf 9445579732637779984420) (lf 16712130743) (lf 16712130743))) (node (node (lf 57728185999369) (lf 954870335063883822) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260921) (lf 954876376337989672) (lf 35738356260921) (lf 35738356260921)) (node (lf 12987084341976316444752) (lf 1099000916973879352) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 1720445434587955262) (lf 8781496952580097933360) (lf 1720445434587955262) (lf 1720445434587955262)))) (node (node (node (lf 109960357789828) (lf 3277107) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715651750) (lf 105564659515416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013061) (lf 9298276001523035996206) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757233557544) (lf 9002803816279254106120) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14295408773) (lf 3211625) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091763) (lf 783713199668396062) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510223437) (lf 9150593979034708475980) (lf 6510223437) (lf 6510223437)) (node (lf 15906709681) (lf 8781478919489890746382) (lf 15906709681) (lf 15906709681))) (node (node (lf 1368227) (lf 138549404860440) (lf 1368227) (lf 1368227)) (node (lf 12953559227) (lf 9298113863140357341214) (lf 12953559227) (lf 12953559227)) (node (lf 8120901657) (lf 1153044111160246308) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 9445525690541763067942) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 129205167055019) (lf 900825483422728227) (lf 129205167055019) (lf 129205167055019)) (node (lf 70922862534705) (lf 1008901985586118702) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 1004410481794383934) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 9445588747533616136242) (lf 141304224751841) (lf 141304224751841)))))))
set_option maxRecDepth 524288 in
private def p34793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e43e180f31c720b14744834f057e43841ba40f3801639dc1118ea507e2011416b822505b23b3476487c3032618941098e670d2203cc29385291d7a109422284ab0d661cde486881d112a0de2079c00b1cee088c75283f1008a0b5c11282d91d9a3b243e186250426399c34881792196436435689071216205440d88671062248c0f587370006003419a80f2a1b30b6476682231d4a3b243e186250d22002c73b853b8d5a0a44871890885af002c73b82231d4a0fc416c8ecd02fa065c31b863d1d8e3b240ed87c3171a2e5c402871884470b64766800b1cee05f469482d7059638e474a80450446065c85886371d7a3b1c29481db0ede2e4429d8b9485b30b6410990d8a1d3018c0d950e3927621d2868cecb1c52024c83650c5835e06c400d86070411430e32f8ec685b319040be90c32196399c0bc800b1cee0b6475290c5057e219c16988151d2a22441f88372a18b399c1a790c4a197399c0058e77213208bc86580631c51432e733800b1cee05f41149099046206cc3328eca9243209448848fb9272216219dc6e906760a4242ec81b10b920be2fd882511f5206634881e89027399c73b9099045a0c2c759433b87f23b3a15fc1e90d2208947644049927621a2005c21b00920afc759825d02fa002c86142bf8092432c87182be8017002c71c86411d9a086c02490b10c6e125c868882f1d2a3b1c3b7861b0bfa42ec73390cb1d7a00dc211817d036206cc02780631c520224490833b1d660c2c74480e10e3a003c399881910252486174800b1c721904766821b009242c431b849721a220bc74a8ec70ede186c86582bf1d660c2c49050bb82fa095487381970bfa17fc85d50cb843605f40bc817b1cce3a2412a90e7032e17f42ff81b1054e432a873c011002606cc3038204a1c7086c0be83490676399c12a90cb040217fc009819686770d341a8833aa1970954101433ba1963a2215fc00b1c72086c8588ebd21b63b34294862b105e3a540be8045032e18dc31e8ec71d921dbc871833b1d4a0afc490ce890e3a43943998879103324e448f433b9c7214a43158e9507be1f0c39b892110322234830833aa1c718f476485fd21b63b34024821b105e3a540be82e905d606d40d88e8900c608a412a82bf1c52399c752808907be1f0c8718374a1cb038414f50a5847e399c114824d0496429286cc64121b1438e0f390e1a182224286fc17d032d437683080f08093012476690db8c82086c86cc17d218543365c38297171943161638e888093395410d817d00924314763404980923a2415f8ea5219a435e3e187bd1d921c0c76750d587e629fa866c21b105e3a543b7861f0392193c8668676a1a7109402686430881434629385291d7a433e212804d0c86110a866c21b105e3a543b7861f001638e447f88191212248439b87310a4e14a42fb8ebd084a013432184450956131c3598ec8a1970afc752453b8b0a14ea41ac859102a23f433b4821904220d2864c21b218f05f4862c637218701140cb50c19272219a024c177001638e410d882f1d2a038438e82ed054621e440a891f21623af431585290e661dbc3b68ec70e123b3a005c21b02fa01240058ec90c7a065a85fc85b217b24ec43d400b8092086c4178e9502fa0b5c16282dd1d4a3a2476687c302f61c7431281970bfa17fc31b8ec70ede1cc448f881510b221e40058e55217a0a841a4834f1cce023c10350bd85d20bac0d8825d1d65002e0bd81c905da002a24ec1471d49002e24e800b054542ee0d9801b040942e62c190b78b9a14e2859c92b115120be0be90b11d7a42cc009802d009238e415c82d305963a247668ea502f6038438e852901ea20bc40a8879054a0d241a7834b1cce3acc85ac257040142ce8588ebd02fa065c16882b905a60b2c2ff861b0c7a38e47448ecd1d4a3b24070852902f61c743e18735123e205443c82a506920d3c1a58e671d66095c10150b182fa01343218196a15f242c856c92b10a142ae3148035031d42a63518097040d429e40d88f90bf542967148ecb01261a7c10250a390ce24e448350a18b8616042f2484582f2015412081a08187251c42240c18182006c061509fa09641541f2902c94cb0cc4193833314c93ade195833515490fd67528ecf07ea3a52735c0530c9e0682717c6dd0c31389e0498699041138867138e211c5e09147354e2184a2091c7104e279cc6389c1248eb6a13b199434a86e4a137246c45b50999caa39dc1158e66a12f07140dc8e46a12b17542c488090bcd424e2ea85070946139a848c13102b1423e2eb9074a11b121423a85689b6336cc6d88568a1171a84102508987b235b2843c36d210b1ebc3d68618a10704ec015449d8c9e068a24bc49d0aa2125a840c4250a6618fc222507d8452029483e507f8d3a1a6c2d9507d949602a452b4135826604d4015507b91da19fe49f88d08cfb19fc2f6867c9193128425a4827904e232283cc5d7089e128c28284e6a0ef1eac0f8838b06d541d622784eaa0e71eac3eb50718946132a837ce4d1cde072473c506d8d3e0822466c201040a04dc35086a30b650d9e453893b11990d961b385b106c941ae34886aca0d3192434986d68d9709e40db46bd8d7a1b2c30c5067827a056a832c57f065a1dd2831c13102b5418671c811f1d29023604680910b65417e0bc8247069a07a282ec1750315) (ReplayFast.packedGroup 6 0x3acc72a83771cce083c04789250402429434f82591d9638a4329844580aa06921bbc23f069a07a40f385f300120692074c00b1c8a05d43168035031e214c48b88330306037407482a901ea00a400a80231a5234ac29385291d7a11141bb8e66888b083c49290a90bfe1a8422284c50b650dde2948ebd001639140ba862d006a063c428892b1126242c359863b1d921f0c1bb837922320d341ee8ecb1d6609941e946b38a523af42938029002a002c722862d088a20542558ec90f861a4435950e18cb61862492c20f040d104e19d82bb1c720adc75282bd1d9a24943b382ab001639140ba862d006a063c428892b12164384763876b1d9e104c1a350d788a600aa492c71b001639140ba862d006a063c4298917124a435c39850e18016391431686f30dfe43da19dc183001639140ba8d291a5639dc19d81b903a2395476383010cbe06d400e806900ce438415a82bb057a18043938e391d9a15a401a862d031e1e4442a868b11d2117484688ad1d7a442e21185290869438673b800b1c8a0cec0dc8e550602060c0e88ec70cbe06d40318e29004206c4114817506920abc15d82bd1c723b3401a862d0a66399c0c781ff109a214430c8939125618c4433889322223b22299c1750112079c435892b10a2063a19dce77067643841a49113045244947338533223a002c72286650cbe3b2c76386232215449673b833b21c2444c114826906aa449475951138602060c29981aea217002c722817504621a4c89181e88a670d240058e4500c638a415b8ea50a66213442889391256219c44991131cce08bc044910aa24721ac49588510311438619d83010306438489186090361448e0c18301056a00740d751098306181c30681b7003a0ad2870ce7706760c0488491232256018c71482b71d4a14cc426893910ce43848938e66a24739dc19d83012212002c72281750cbe3b1c89382b70c46399c0c48ea522462134759893904ea219c71490e181124382895c33b0602060c0da511da23a0c040c18533109a24e443390e1011238a4365827522533b2c759905f8d26417a893ce7706760c0488482691d660adc892cea5224714cc1f090e3909e438c14850e1801639140ba81eb22161a4c1a690e11d9544260c182292212448600d8023036e182415a51098452060c89081b7003a018c15a8e290c1a08bc88451218452181c33282091d9608c4733433b9cee060c72a833b045208d484c8237046638a47658eb301261a7c1ac820886770cec49c884d0a65447615b8ea48a67002c7229117057a3b3215fc639001639140168039006a3af471c84250a660afa88bc1750c5a062219dce551cee060c0058e4502ea0aec15b82bd1c723a947668035030e213c428893b125621d44859117223a399c890833b1d96194c3499100a243002c722862d1d92447e3e1906aa23b002c72281751d4a00d40c388511256242c316911d0d3e1a6487bd0f722354476752800b1c8a05d473b8035030e21444958893121618b404782070412086476487c3223609c475983e106f1446e7648ecb22331a3c3565117801639140ba8e771c7200d40c388511256224c72a8349222a444c733511590ce21640f481e70be600240d0511386920d6475983e106e544461a4800b1c8a05d440c8e6706b20d547598ea507c21f0c1ba510f90a24436495889306e5442e0ba81e6a213082473351078b0615a2882c65f02fe002c7228175031e186c314862d0c5e3b247668ebd0e4a1094881c6bb0c3124a60ba8623031d240603481b4904b012c840479d904a24a23cac7950aa61e720a0c92b120104fe0a0813f0055051e0a38e38a20305e442c8867034200240f550ff82c60cda87ececb04f638a287dc86b10ba211287cc6931d9543de3e18ec8a1eb09ac03182050c0e06da879c23b052143c61a4837b06e63a92421c229029601547598843034143be3928ecc906320c4876c92b112543ae2e987d6a197055c05d492782ee08a40cf81a105e20154759826f1c51210e32982711d95052e114817705de067c0ce865300aa3b2c1398e28828b023c1c2814b028a42a410388298d4216ca40ec92b1215205629385291d7a0b6621282bf898e1112111c4230c5614a421b400b808a002a0cbc93910f103ce4148842801703cc74a82231d4a0b64766800b02fa43ac71c82bf124e0ae4744817b0e3a038440e881510f20a941a78e67032e18dc38c492785b23b340798e95124e1c74865492781e63a5449390cb85723a22493c2bf05b23b341118ea51d921f0c31290eb1c7203cc74a817b01c2207440a8879054a0a8c1a4834f06960ba47338eb3081a249c31b86431d8e3af421190ed1d9609c41e9492784463a948758e3901c205ec40e881510f20a941a78e6702fa065e109819690431cd407a8821124d207616c8ecd04463a9415f8ec90f8618948758e39120e247c39a85270a523af42128643088a12ac40e42bfa1d638e40798e9504463a9416c8ecd02fa18f40cb82150572399c8658e8902f20d3c38e80e1054a0afc43e892b10d543b634786490d5a17ec483893911ed43ae07982d11d29438613b8eb28fa31f442ce87d8a1b3219c40a889106e522ae2128444903b0b6476682231d4a3b243e186250d69206e45582d7922e2492079c00b1cee088c75283f105b23b3402282d70426089473390cb1d92)) (q (ReplayFast.packedGroup 6 0x3acc1f582c31d9a18b40a98349005a3a540ba8e3905ce00d41aa818f1cce213449c886711362e345c4832514c1226e0168e950306002c72281750376075472a8ec70cbe430c0d88e29045202240f342c3805a3a5416184119d4a0f7c6028b8d065229fa1f5c2a702a73acc10e802d1d2a060c0058e4502ea0fac0dd81d5223e39547638e67218638a4122808908223a941ef834d14fa079c19488691276226c0a94411805a3a540058e4503aa3b1c89386ff1d910fae759821d170e399c8958ea5005a3a541f491290582213c49d888d20c20fac53484111d9d44ae1a68b8a970f2e1c7595129801639140ba82c305823b3471c862d006a06325c3c21d005a3a540c18b8701d2429642c8939109a061a5c3cb870402080c852801b0c0e06cc72a511f843a00b474a8183001639140dd81d51caa3b1c32f911ea20b1994714876d80c606da1f5c02d1d2a0fac19e876d2209449e0058e45043a00b474a818302ea06ec72a865f218638a488f8e670d22022412281eb10d624ac42890ab028d447e12a8201003606ca882c2c31d9943be0c1830b0cbe09740d850dd8d26440219bcecb1c52087e3498249011207aa10ec21f1caa0cdc12f820f1cce087475285ed80c617b40c3884d1272219c0c181b3035e19941859128a187097c32f90e88bdb00b474a8183001639140ea90c303650cde10f8e55041e399c7148337048a092486e8eb2866f083c7338089043e39540058e4502ea087475283370bda061c426893910ce07ac34990dd9d9619948954187801639140ba81868bdb002c72281751d660d340f3886b125621440c4862904423b2219bc02d1d2a002c722821d1d4a087c72a90dd041e399c0c1817503aa3b1c32f912b1d660f7c1a681e710d6219c495893910a2224488283750072088475e8ec9084a18d43e190ef0c31087e1078e67005a3a540058e4503760cdc10f83779c520ce602a824102ea0ce40d085ed0be6062419d9130867305d442c885b127224ec4268869031217bc8984337801639140dd81751d660bbc10e8ea506ee24e442681878312445c0c386291d9a0afc764421f805a3a540058e450376087c1078e6706723b2c37b821d1d9e00b40058e4502ea0fd41108ec90c520624427893b111a0cda19cc02d1d2a002c72281bb02ea1a4c12186532202067c49c885b109a24ec43481eb0006441210fc26305320ce410f86f71d95087e0168e95001639140dd820f1cce05d43498243220224e4426911f15260fcc7528189043e18a4764511f805a002c722817520c206241649126880301842b443399d9e0a64174802d1d2a002c72281bb08020ce41969061225e0d241a98ea5223e445c3de885306ea225648b8894a25f03940c1800b1c8a0ad438d872505823b34752862d222e1ef442982d70e610ce674a8401001639140dd8a68866f00b474a8339066e1db4830911f85923b3286ec02d1d2a002c7228221043a3b24752911f1caa06ec86e82e9225d44c6044824103d544be0058e4502ea18a40168e95031221444958893109e24ec44683f3066e41841648ecd0f860de286ec20f1cce447c72a82211d92087486e51018486440286ec00b1c8a05d40168e950c5206ec0c48853122e20cc346860d030644bc1a482b501ba039486e51018ca6440286ec00b1c8a38e401a90dca25f002c72281751d2a3a9431481bb0312213449c886710a224ac44981e904863b2c37b8ecf07ea1efc1ba511f805a3a540058e45043a3a941108ec90c521a34303820f1cce05d488f818f000644ac75983df069a43640f6512b8306097418581b0a23f0874752868d001639140ba884d1272219c89581ed0692447a895c60703060224714806304be06ca88fc68d001639140ba81ed03d60d341148eb306164422882c02d1d2a002c7228175031e061c31181bb1d8e441472a414b8b8614e2074c00b1c8a095412b8e551d6606ec0a5402d81d20a9c0165113812644aa82fc5d30fa50dde42c886706ed1ace0058e4502ea417c0f38ecb0112099c71443578be606920a9c153077900b60058e45222600b4764800b1c8a0af4766862d01d20d240ba818f10a224ac44983571cce0d541ac8ea51d661f0c1f1837486af2144495890b109a24e4433802d1d92002c72282bd1d9a18b40748349030605d440c83571d660d4c88f8ea486774304426402d81d20cec09b802c86af091411f86b31c52018c72a433b81d20cec0058e4502ea0d5c1b1835d1d4a399c75982bb057a38e476680350c5a063c426893910ce417c896c6ed1d9500b66948d2b215200b2456c8e9115944ae12c8204805b0cec110802ca24f18b4766402d830600b434c9127011e0812893c0e906b20cec88ec25b2239449647d884ca23b3b2c759870308271f6c767402da23a00b40088e6701d20d2419d8183082524a60058e4502ea08a413290f903d1104e0058e4502ea1bfc3768ec71d9624a4349884d1272219c0f482290486104a88ec0a1010e399c07483490676002c72281750dfe1bb47638ecb0d2607b4435892b10a224a4889c035057638e2494c00b12523912888c175031d43de15d814ca15312f426485b2902b06fc72a46b3845208fc209c1af1ca90ade86081ea81d3002c72282bd1d9a18b415d8e39006a0adc752833b030605d40c7884d12722164433841301d20ad417482ff0602) (q (ReplayFast.packedGroup 6 0x38a410e82f100aa21ac42e81a481d30b0476480071d6608a40168e89001639146948d2b01d224ec427886910f60874733818106a60d2c752820d0289051e75290e5028d0d4e0168e89000e3acc12a8e5505e2002c7228175053e0cde002818e843b05d41a8881881d3001c759841301d21c2476340e990b60b04764800b1c8a03a474a82cf1d4a087401a82d51c7103a60038eb3045200b4744800b1c8a05d407481d51cce0d4489188188583001c7598229005a3a240058e4502ea0afc37f8ec7043a3a9419b8e6706a20b0472a825f1c5202240f7886b125621441ad81d506a50d6e005905d1c890b060038eb3005a3a2437f8ec7057e08a40058e4502ea0bc40df82c1033d0cde003911c858344940c6421d805a3a240058e45000e3acc1a5822902ea063c426893910b2219c0f482c11cce395412c82f1088a38a20a9c1a5001207ba003c153000e399a0a9c1530016391412b82691cee06e472a400782a6002c7228175000e24ac43585ed1cee06e472a827704ea0cda003c153005a3a240058e4502ea214447c821d081209741328e551d9606ec34986531d2a001c766849d06b63b22003c1750e3a001c0c7449d801639140ba85f08813087443e885102a6002c72281751cee07340dc8e951caa09dc13a8ecb1c52087c437889d12221024764911b093a3b342f8c2d5215638e224ec00b1c8a05d43e190ab1d4a0b3471c4409805a3a240058e4502ea1024766871d031e001401a82a51c720d3c24e4409801639140ba835b857e063a10ec87d02a600b4744800b1c8a05d42f8862d1d9a087471c80e1054a0d3c752835b1cee07341a9435b82a6002c722825d1caa06ec1a9c2cf1d2908760058e450c5a3b343148ec90c5e3af402584c72101054e0058e4502ea054c72a826904ee09d47338ecb1c52087c435892b10a2061a0a9c1531cce002c722818706722134714893904f643747654007800e17ea0a9c02d1d1209c47658653214a249a016c00b1c8a05d40168e9502a639dc0e68353109a24e442c876d1caa08741ad8eb30812399c13788431c5110261ad8eb3043a1db472a8353109a24e40168e95001639140a98e77039a437419c90fc843b1db41a9802d1d2a002c72281531cee073410e9099109e24ec43a83fd05210d56021802a843b204c714876d1caa08741a9884d127221640168e95001639140a98e77039a060c0ba835501263acc8368ecb046e194c204819f07ba0ba41e948138eda395410e8353109a24e442c802d1d2a002c72281531cee07340c18175046a0ce402a8e670342194c765808f20d91db610e8353109a24e44338183001639140ba835b1d660c2c409910911361db41048e291cce087c76586650361204e1ad8eb306a6213449c8867001639140ba826904ee09d419b8e668edb018c0d743778d32023c10c820686b70ddc114802d1d2a054c73b83e700160d6c7224377805a3a540a98e7707ce002c72281cd06aa0ddc7334355805a3a540a98e7707ce0d54204c02d1d2a002c72281531cee0d6e0e6835a86ab08740a98e77030608ec11c90d0843b00b474a81531cee0d2410e8eb307ce102473383551d4a443c1a945ef8cbe1db2204c02d1d2a054c73b821d1d660f9c0058e45039a0dde116835ba1c60d4e0168e95001639140a98e77039a061a10ec349005a3a540058e4502a639dc0e6817506b2399c0c3884d1272219c10e8ecb04621a4c0f4421d805a3a540058e4502a639dc0e68e67030e213449c8175043a08a413b91151ca908760168e95001639140a98e771cce07340c3884f127623fc426893910ce08742f785f30d223b240168e95001639140a98e77039a1ba43738ecf1d8e1dc433b421d82a6002c7228e67030605d40f681e901124264409910482a7060c10e815306a61acc7338b87001639141ad825d04c60ddc72a435b82a6060c10e83530d66399c1ad8ea508120a6a359c08f21690d6e5c38187109a24e4433815306b617b613290f90d650d6e1ad8ec9170e061c426893912521bb47658693220217b472a492986b63b245c38187109a24e4433800b1c8a05d4714821f2259226e0c1912086b72e1c0c3884d1272219c0a98183001639140ba86910d660d6c00d80870116226c0f546b3801639140ba822904c607ac0448e2886b700b410e835b170e0284021906114c1104600880a086b71a440058e450c522e1c0c388511256242c1ae4353970e054c10e802d001639140ba834906b20d4c7338ea5030e213442889391256219c485892906b63b24314869103da021c0448e290d660d7625586ae86b7054c1ac8e67001639141a98ea5069200b45c38187109a24e4433892906b60d7410e81751a5234ac854841103ce021c04486b31c512e1e0a9802d1d2a002c72281bb03aa39548778ec6882334ac694815306ba0d6c85483591cce0d4c10e802d030608a4208801b0116226e714824904823b2c72a8665061606da208c2291d4a1acc2088e288d673a540508011008602ec1e1906121a91046124912c858308a412a86b31ccd054e0a982a705810b0e876885085830b041ee815306920b0c1bd8ea5221e061a161c349005a3a540c1800b1c8a06ec0ea8e551d8e197c0d882551cce226c433893911220b0a1f5c58b0ad10b0e1ee90f085833acc10e802d1d2a0fac16182c108210b0e0058e45043a) (ReplayFast.packedGroup 6 0xe443ff8b9307022bf44098b97216e20345ca8b890eae298473685ab13422e3a5c8c51b085a14aa4d0c5c910262e5c4068b950e5a1cbc4d08b910b0214e2736c7ff172617241c08afd14c2204c5cb90b7101a2e545c48757029a26845c7d065171724b44a389450edb1e843b6488180760282434c94711011ffe434838190321ffc5c98391103229842e48131216e0f744068b9517121d5c0a689a120ca24b44a38881128a0e041d183b7101e433420d49a190262e5c4068b950e5e04045c8481390322684403881293431ffc5c98a61217e2e244068b950baa20647668a61065a161c5c785550ba60e6485b89a10262418c5c39091029a0f245c5808b010608040398e6d1d3e3abc1a782bb1d19435609b908ca1a3216449648d9928e23642a550b7901a2e5485b87e9172d42de5308819073242dc85fc16315f942de85b8b930baa1f9c2e485e70aaa17a40989091029a022c0218515014142de40687ef172942d628f90b6a14b175428b85870bc5228645188a0a13303b40a6508d8ba60e7c0a65081929a231e48d88c6a0c31d3c2e587d2870320345ca87570fbe1e7c3d087a5172e2e2c1c0813d170e0f0c082836914c20a7419682fa9d9b201c2e385e69d97017c03f4667a10a199a744c3bf06fe105272ac13110f138e629185b28ccf0f2c1b4836b0566199a602c681180a1e9c3e945ed8baa16242f64d2b8a8e11ba602c6850c321f3e35b87a90f9d2e1e2ec8b86971b157c2b38b878786419a0a5c51f029524a62d887d2924f0bec442c933110920f6499883c92471d743ad8618922303ec01549018ba61eac1c687d291f324ac49148f184923f7a469c51f0a7114d628f8534810b23cc47840838106004404248b38e7a1d2430c489b854e0d9244cc7a306e21f22446c5d30fa9222e153836890f317641e3811302b520365308879171a20340b28afc90ff228c445487b8b161a243cd487988262e4c406886982d62bf219bc33711a1104e2ea85890825219e34c820490bf23ac42cc94712892146153831890971eac421c5cf0d8a1f52420c75f02260a9c1a08318902f1d641d387de901b176440b87ff172616242f3880d10332e340b68a60902f1724409cb930fff05bc530476d8eb20ee43ef466783fe18622fcc07b093117de0d4831e8be31d641d3821c8583175416045ed8b92179a24ec44f0935111649f893c8827172440685e6881311c41dec8d106b724fc45943579266234a1a9c3cd0226419a10ec7a10fda08743ef893d066f24fc4a442c18b120b0216dc7390e861862166c8f310950b062e387ff0bcd0afe47888f3126d08763f682178f421f220f3c5d52141063e3a5818d8b0a1e5a0c5c13b02b5061e01c818a828f160c2e68536828b19a43338568810f05fc3348900800f1844303805d036500160438e77001639140028ec703a2061c427893b10ea213449c8879028a001c7598229005a3a240ba8291074e0f840a34005842e079c74a8145043a38e40c6802d1d12002c722817505820a94002818f0c5a0afa160c02d1d121c7415fc2d51d9906360438e77000e3acc0c68ea507c20514151d10d10f9087610b80071d66002c722817521563b2437d86e71d9e1f6c7654217800e3acc0438e77031a3a941f08145221d079e0038eb3010e39dc0c68ea507c20514114802d1d12002c72282eb039a079a106c8f3108106360a280871cee001c7598229005a3a240058e45031a3a5417581cd07ce079e0c3884d109e24e449d8899111a43fc1de418d828a00b4744800b1c8a05d41678ecd0c5a1c741668e39006a03840c782a5032e21320a9c635211a1a2a0a2c00701d33acc0168e8906a2399c0c0834b1d4a085c6948d2b0289021e0038eb3045200b4744800b1c8a05d40438ecd0c5a1c7407483510696399c752825904aa096c7148e551d9601541788653034a216442d89391276213443d82a3000a03840c68e3903760b3474a40e9805a3a240438ecd0e3a002c722862d045205d40748e6702a6395412f820d1c5202240f7886b1256214443e83370549054e0748e67005a3a240438ecd0e3a002c72280071d6608a40ba82f1054221fc48b885f10da079c71482671d961a4c329815283cf022402a835703dd03a60168e89010e3b3438e800b1c8a001c759822902ea096412a825b1c52395476582f100aa194c15090bf0349021e0058e45010e03a431486231d921bfc7634087800e3acc114802d1d12002c72281750be6083472a82f1010e3b2c12d82671cce38a41a880550112069442d893b10d2079a043c02d1d12001c759820d1caa0bc42f985f90d1a08a40058e4502ea1a4c3478e671d92060412c8211057e38a402a81a510b624ec40b821d06920d2c1038ea5010e003c07082db1c710876114800b1c8a05d41068e550be600b474480071d660bc43498e6704b238a402a81a510b624ec43d85f70541083612a826121f2399a074c0071d6608a40168e89001639140ba80e9041a0bc41758e551d2a0954130825f1cce3b2c71483510c92022476381ef10d61bfc4958ec910a21272106c20d1d96098472a864f0de63b1a106c5f5000e3acc114802d1d12002c72281750ca6395412a825f1cce38a41a8808903de21ac495887d054103a61608ec9041a03a4765420d800e3acc114802d1d12002c722817504b609841338e671caa)))) (q (q (ReplayFast.packedGroup 6 0x113c2735151a172453e89587d2a29b112426a5139808210fa49fc115127d44c62c488090bc541ee83d852aa23322ec25b5113a102134a886c8bd11a943f626c90810fc143e62de842d227214b2470c8e1129d43d60808750a1e3043401550e98eaa439e3d087dea1cb155461050c5855203aa861c63f088142ee25184e4a1571624850c5c90bc9117e3ab85730a361cbc2df8e45125a24bc46c867f08be14aa84bc131211942462db87f50e5e177c83d852ea11704340755089877a11b283ac53d21a60b9a836c7a50fbd00b6016800b05c1419631a84409d9b1fd475bc72f1c8939b625084d29cd718d421e4e59889e124a717c05f0ad1308e2ce8534980b18e431d87930ac6124a4a3c5c30bc524fe087802a92771a5471749398ffa3012299c22f0a6523360c088cc926715bc61149318eb239b2495c5d92111061e3178186924b0604862491d830243d248dc61d22311ace10786b292330604492491782ee44c2489c3311d6d24260e1909682f705ec8724905839639aa47bc18121cd23ce0ba90aa833b05dc0ce46cb82fe1b2a150c17b05410a960bd82a4853f05ec14f41a182ee06820d2c1770349067e0bb819e83d705e40f541ed82f207b20f4c17903d107be0bc81ee8867108c2194435884610d221bc423086d06260ba81888a5f146c297452b8a3614aa470c8f311c1208e4798822911f24ac44748a79276229a427c93b109d23a649d8908917b246c45e48659236219246dc93311b5239e499893091bb24fc46e48bb927e22ea38fc9470e3d237e4a388de913b227448c48e5913a2412457c89d115d20ae474882a9067245c41945fb927217ea471c93912251c7e48e871e8bf723dc2fd459591ca1652470c8e70b29237e470859491bb238c2ca454b91ba152a46dc8db0a95208e46f854a801f208c00742b78d2205e43df906b056e241a0d1c177034539163ab90649c4f143483a418b8bb2062a0a3c51f028d30a62ea8ecc844700dc11145ef82fe17ba10fc179043d309e0c09112984b05fc8744c218bb2424260fc1811c4d30760c0908a972b0604836443d884a10f2221c42508851cae291872a81d7149407541b582fe06d20dbc17f036d08060c082008bd317542f445e58baa17922f1c5d50bc506ce0bf81b2836305fc0d841af82fe06ba29ec51f0a7914de28f8536895310a4254443f884a10fa220c4250881139e2eb84e68bd717542f5445b884e116a104c1810411080e0c08202840f0604103420583020812274c5d709d113962eb84e489d7175c27544ed8bae13b258bc00b1c890ad60c182b482bf17640af41598bb205620adc5d902b514462c38510928b0f345ca437783020dda460c17f218522a610590ba8bcf0e0461285d50b9222a43f38945184e429460e85e70bd2155427790f90a1e145487e88b11842307c58b89470892128484888c101461352611c4fd221929fe2e490a4928b22a445bc7e70bd922a62e485d514fe0e048a48c2700e2452c60e80830ce622a476985e909de43e428785150e1622c46108c1f1cb2251c22484a1019a43c2454c33522963074339857f0b9217544018c290eaa1e843bc892d125e24d44a3893f1236251445b87dd219a1b44610850f0bca42842a88c2309ca146c2df872f0b5e22a28a5c5c90baa161c28b85e4a293172484a514780b201ec00980bc82c317640b04c058ba61d1c1cf8c050f2945161d190638bb2418a29cc5850b9a147c0808538a28710b42365141894212ca29cc74b0a7105762ec815ca27f1ff42e98747073e42e43e987d9225524f6868877491a300ec03d48a991a224f429780ed029a0dbc1c288a90f9144f61cf87d2984b29fc0b78c249343173428f810113411f6635f874d0fb1304623e85688a23175428848a98f46304240ec81d115122fe47988be9147228c4a1435b88922324236835b117544ee0cd8f96a2730ef4235513790261dda288c5c50a22179289ac32b0eae1dd2899c3170f9144be2e28507099544b63398778a2571ea43d38618a253167c893c5b10fad22d649988b4a2471afc89150dd8b8e4372891c6b70c3141d63709074a24317542e388030bcd447e3bc892d223b251c4a287de90fb24ac43e511b8f4a0ebc3ac87dea22b0cac887c7570ef144363398075085a11c2884d0ef116141d62ec80b920e914b628d852ca20b17542f3510180ea3a0287fc44908dd43f627790a50a1e145487c8c1d1842307c45880a7089212844a390f0a1f342942878c1d219a308240fc00f11d2207a871c6310c31235e0ef8e4a907f426c41f48a391e6235a416c8a3105939661c0808321c63a02724ced11c9206fc72c50f191821352877c947118143b63d583871115438e03880751501219e0c08866a1bb200c8524e6d876e39b2866c6730af601d422484f708dd42fe2aa85670f2d42e63ae86810f2542de0de8e6ea0cf1764833508f9ef2077c8374e6d83360bf2695c50d211d2e5e4a68871923621c218bc31712792446409877486ab03e41aa4103820624425cac5d9022604f40b04b93900a0a5c20b4b8f85ce0c041724317927e24ba18ac3150ace0c5a5c4cd2b0ee52bf62ce859f06d1298628d872f0a5d26863a7853886a717641a9481989be03021c0c38115fa058c53048138cfe24ba406c39102990e061c08e5510311ffe3aa821c8b57147c85c43819032) (ReplayFast.packedGroup 6 0x309295bc5d70bb24ada6d0c2290bae176411682391b42354495bc09300c6031295ad2b51bb236a40e88d66a56b4ad46dc81d51ac54ad60e681db1ae915266d78d97048e36f217ccdc10ed636e217bc2f90a920bda959c1d103ae39ba040c58b01014ac6018905ca55f01a403184e6a55b1a641088c26a55742bc35752a98906434a953c6d50fc14a962c285cb0e8a14d2951c6dd08aa1392874c7e921d14a8624486350082110a25cc56f09714a7e31886390f25134e4a6894f118e021426985410bbd4a760478208a537010431a848908814a660b58a4ca4d31d54934529784b6081294ad2951e9a3ccc0e38e46a52b4a540dd81d31cad4a5674b81bd1f0d4a4e4da929182de255a947c5cb0b9e22aa946c63b0c7e1f4293fd27f03a207140ee8e3aa4ff49fc0eb81bf1c9949fe93f8e3ca5171a7c8eb528985ce039607282b4a50f06fc0e28f3ca50b066c1c052838c7a437a79fc1bf038a3cfa940cf89048a3b8a90fd21f24ab05bc92a527f83963ca2365c6650d9549f62e18581220949ee32d8764a4631d54918515d827a0da41b2915d02b949e61cc841aa0db1d5483652778b72177a93ac0b5015e00aa939c51924e31c6426f8710a4df173429a51198a261b1438c4849a23223b2423c5cd2479164642488c7108e029c22488db0b2213528f0d1e106d11af635e87d4a4db16742cf836aa4d71fa43d092698eea43443ee5267894e00aa34bc697095149962c1849aa4c70edc88951a38086468a889c6d50892128488987e4a10749440af815d0222420a930c08b017d497e4728856a4bb04c42e8814ca4b70f0c20d52598f4a447292bc13d02b949560b58a4ea4a705ac27f8a549c3f1d5470f5251827204340ad524fa36610ca845c139211549361e1815ca49704345c352498ba60e64923c1310299135e25084d6a48b1b1c3ea524383e20d92909c109242543c608890f0a48315c42bd8ad69047208c3bc51fb8b8a47ea8b1c44922c5152e84d854aa26f15c489b852ea47f02e40ae523d826e0dfc0a644b98b7a10b425c523b8fd21fbc65b4c47a476311c1dd83b11671311e59383b3188d48ee1db83af07722ca291ccac102ce2d4a916c577245948de3638226a46b012c45552338a1a1c5a918c7591561217e42f85dea45f042c0848a5ca45b15c42bf8af0891716f42974479891611e42b4522b8cba196c2b440f381e60492914c5b70a5d15e657985791a1144362de84b7221a14ba8f2c63323c9387e3f78e1ea44f05e40c3522583120b0e1618378a393472409252238d8a1b1c050511da23a177a910caaf02c62d0290fcb5102c62afa90ec5d907b5387e2db917e9c37386c3e18e1ea43710b429648a39146085a90cc5bf0b8233ea49ec7a1127a1f7a15fc775057e177a90bd21714ba05ac57b521782de48560b18b80983b0da460e8364a427041c5a1521195f2483e0b18b82a41b10b48d4520b8a1e17a2904c21910cd481e57d8163170948161e0920383e20daa900c16316f921fe43f8950a3ff15c48fec72f0b7e45fa8fdc5150bd147e672291f7a1a2446a493c759124e252a21dc44f0a1a126a0a3c43b01fe051a8fac5510bc547368e68492a0230cd41d89010a3e71d343e8516992421aba421d0dd0b8e14543629169108547c6362907092771f4c3e885ad0f4e24ea8f7c6d10e2147161a1875f2389447688e88eaa3db173c36284ca927724ec27251eb8e5e1dd28f4c01300f9003e457800ea3cf024c015491d812624728f2c6310fa1478e05c84eca3c3024c60e51df8bf622928eec59b0bc5476e3d283b10fbd473e8e787d0a3b31fbc61a51d7811e081241cc8691071475637091d38a1213a28e8c05d11a1473e37f8794802b008c00a80a0a39b010445551cb885216ca8e4c06d092d471e3208750a38b202c43d51bb873246ea8e1c7550ee547062169022a37f069c01550a7a14e0dca428c5550aa60efc42850ed827a43b28ddc3bf237546f63aa8774a37704dc3d5888aa3730c5417088a906c907fe0ff836a9fa7073c7e951b7a36e2a1c2bc8c3ca36f15cc2b68a88a36b44448d9c8af10ad46c63f391aca35f18ec220413b827602bc0ac51ad8b9244128d5c0a7229912e6295910d097146a62de88c9221a14aa409c8130ee5237e3d188de9047208c49b51a78eb2236c4a550a7a14e224a8d2c63f0879468e0238536a343158c24d519f889e13928cec4a111bd44f62e9872d2279466e023843ea3331124736519782c2465605680b30055449e2e991268d97018c3655127a11a0e7c89351938ce644528c8c13502990e1e3d583870fad41c62849070971301d43398b88a31f19cc1c0518d8eb2439a8c5c6431155462624d8635230f011c45551858b2612da8c1c581134146061cf87d4881310b42de84090a5945fe488852ea2fb040429b517b808e11028bcc8a30f8d456e8ad894ca2ef02d46105175811602828a9c50d22a545ce0898c20859f0b54167814ca2e3010403e516f80b201f28b6c7a10fb945ae2b1879aa2d316b426580470885459e3b082ab0e55459604680a0a2c7152c84d846e928f16044a351618c32457e25286d909c945763d78c26a2b7231c26b51598f421d543ee5157827a0582079c0f312a14316304875088e311c41dec3bd0a55043e08790c4a2ab00ec050801b00f9138683f84e10951443e196910ea2a7)) (q (ReplayFast.packedGroup 6 0x4c2270dc7b30baa0cfc1a088111c354b3e20792c71bc64b3c6c581c1037207146e98d6d1c060b4c70487bd0f86382c37d8e04a59f103c85e8d9d1bc608e496392cf1c0e087c435886f10fa22749698e090f7a1f0c7058e050df61c047018e01262f133c83452d3a5a637846b682d5057a07440e78d5b1b8a4d04070834f05d20a7a969c55f0ac20b4c163831926854b3e6f192c70bae157c2b0932b213a199470281b10f86382416992ce84734b4c11c822f1b394b4e6d782451b2d42f685e87b30baa4c5c9aa833f25a54d569aa92c6a62f4b1c98b9355842637829a7c1db03ba348a9a1cdaf1ba607040ec81db26594c5e98b92c0a65b4d046c55317a17a103c96385a50b460b4415d82d506d2249499493510df64ce46238daf037235b285ec40f01464b1c9988de126564c5c70d9343265a0d143f690bca6874cf46e0532d8baa1fac97ec7e918f542f62ea93529c370cfc4458e1b217a36bc6e08dad07ca4c22445c5a50b46222a85ec5d50bb242f4971cb2b18be059c54950bd86e24bf41f78dfc9c3717646288b2902ca2a42207c7b3258e17542ec840f07b20f5c96f82e906920a9c70d834106062044998932d25ae4d3c9a890bd1b0636546c883f9047a4d4a85ec5d5217a06e411a8d7f26864b8c9a9c7eb18bd42f602a8da51b7a4cbc127865305aa06946ac885b217a05ea9a8cd6b1b5a06e46c4534f881e4d3610792dea65b4ca4108932d268606fc70b8ded0f7e383a70dc40f258217641ec83d7054e15842af831b25be07e49638e1b1b3d4d1e9a381df03a635d29a3cd2f03aa345a70dc1810f66168c2af85d50a9e064c99882dd1022459c99987989b3f083c6f0440f9b3e10342078e1b1ba24b1c6f092c105ba08946ef87c31bb5386e6cf840d081e4b1c70d81c1268e4cdc6c45347a58e367c207840d1bc24d1c9a5c2dd25814d1e9638e1b03b607640e08d9f081e10346f08193268e4d2616292c0a68f05f42d1855f0e56089470993392666001c69887c31a654ce66c787c31b254cce32f930c9c27383c3e18e129c374b1c6cf840f081a37846d692c105ba36fc3e182251b75378695a8de11c3636a40dd81d32671378695a93471ac5367e9638d9f2666378414492b51c364d1e6b381c103b2357499a8d169c3706e40e681cf1b0a4cd46914de1a666367c9638de11c364d249a382211ac54d261108da8a68f4b1c0dd81d304424ce695a8d83266a347270dd2c71c364ce49a1d3431afd4ce60dd81d3265a0c2c16f933900ba4d1601e807aa6734ce4692533f80ba06ca6f0d34704424d146bf933f1bc14d1e95a8d631b5219b40dd81d32682360a9a2d343267e386e70d8dd0a67f07540dd81d326894cce2d285d90b2e0cfc1ed9333059e4cfa9a2d34126594d0e6b587bf1aed4d060d881af0cbe0174697533f843237da99ecd7f0372073c6ca8d39267701740d753338b4a168c95ec36d05764b026cfc5a50b4617649988d9f067e0ae46e7c36d07b5367e9638d9f1ba2086c6d693371b9707046c44d9f844a367a6d1cdc11bc207640ed81c11a72385c99a8d949b3f4cc42d285a30baa17646fb82c706da367c3df8da3257a373a6cfc5d50bb2372c6cf5331a58e08541059333265a37dc16993372662386c0ec81db267201740d9865f1c1e1efc70b53399a621efc69c53379b5a37440ec81db1a4a37b499ac05d1c33197c0d94df79c3237dc6fe87bb1be14cce9998dad1bfa37c40e087bb1ba20b4c6fb5333a662070470c82d31c37376c3df8de09c33386c3df87bd1c314cc66e087bf1b754cbe9938daca65b36246ca87bf1b1d4cae995822725ae4b64994532b8bae1b9c84e9329a6524cac6ae81d11b194cae0e281b91ae94ca66b18db9037e360a993cdc10f7a36fa992c5a30b2e4912991d3230fd61fa45f6532397e21fbc5f753219aba08dc6bc531f815202945844d51848e09146a8531d8b2e153c16282c711a54c6e1f183ed1b594bee97d8dad07be36a298cc5d906b20f5a98bd317260b4c1411d9306a60b4c146d753179aa2381c11c8dbca62b36bc1fb8de2a62718b438e8730a6231764987c3ab074e0e9459c530d8366008430c530b87720ebc5a353098bb231441d98b2aa56f09ac95b52e180a64b82983c22904a209346a092b71b054c16114823d046e352c95b8d8aa6070174980c66503654bfe122808903d5068e02981a2a5fb378c1fc8e0aa28f175c2ec9146818b175c2ec805901894bee1f083e71ba14be62eb85d901814bde27f84f509fa33a297ac6490cf14bce031808b01894bc602a824f25c14bbe3df8e0aa5bf176496f83d8a5db13cc88e52eb87e636a2974cb9b07662bfa973d0ad03114b960668d3aa5c70fe437d8d7ea5bb35ac6af85d70bb2030469d92dd04924b441eb8c53069a35b2970c65303414b7e96883d6a5bb16942d185d912560f64623838306d5311e2ec8c4698a7175c2ec8b29014e314a96dc45d0a314b662eb869f0cca1b9296bc5d70d3e196437252d581262e52969c34110214b462d285a325a11e5e2af854f0f361e5c34088b2a5a30a9c1b652cf858e0c62966c1a10cf24b2e4728862a593084c10d8d96a58f17542ec92c5a5862c340b78a46a58705ac0b18a72a58316942cb839b02994afe2d285a30baa17642cb814d058a0db490f4dcb9b964af61a7921ea5770b740a652b98cca) (q (ReplayFast.packedGroup 6 0x352c96f83e50ac2157c15b931906364b640c085d907ae07e40fb834905d208e49638de105be0b846b28d79042235dc6cf8da30c16197c0d693471aea00f448d802b120e03740cb829e9b4706cc986805d0c664d1a6cfc5d50e7e1cf44088c531afd367615b80ab1a964b7c96381851b3d352e1f282b701564b1c2af85611116352c18e85491ba635b40ea81d31ab3380c99a8d2687cb0adc05592c70b4a168c2ec83d907ca352c6d18dd31ada06ec0ea81d32659352e10d83e5856e02ac9638dad1bc2084c96742b781564b1c2d285a30bb20adc6d683e507b236bc967854906d20ae49958dbd260a4bea1f2c0ab056e08e496385a30baa165c1a083e510221b1c3eb8dbb05a60b549958d631ab236f431488f30d1e34fe42b89210d590f961a080ab056e08e42d285a30b2e370462982cf0fa50ade11c92c70b4617642cb82b70dda1bcc37b86f90faa0f941ec92df06820c0c1058c531c2e36540df8d7e98a7175462987f10fe6343a629c5d519be1fbc67043e58baa0f94445854918a50f961f285d518a7378c7058e0107f6177466f43e5a6ae32c215bc5d9056e0f94703854926ae314a1f2c2b707ca1c2470892c70bb20f6496f8303041636440df8d7887cb0adc70e934d1be6381c1f293571a7d0ade2ec85d7018216942d190a30436083c11092dd25be0dac2a48de31c1638146ce8d4b0c52022412482b699ab175c63186d519a9428e2ec85d7018208e43818709041e16942d192df06d615247028d9d1c06352c30e909da0d6386e851821e9b474d542a4d0bd213a0ec469f40ab853215240558345067e08e496385a50b4636f499582b91a76360c6d1840d26ba36ba6d1d3251b82386c0cd92b69a7719940d8454981560d1419f8239258e1b4414c8549264a370470d92b71a76066c6cb8da31b054ade2ea8c7d0fde31fa70dc5d519421fbc64f4da3836206bc32f805d1b721c4468e821503ae358a69dc2490486344c6c145498da210344028daf19624c1c2a44cb18bb22cdc1dc8c4e815702ac14c8dac81574be41ee8239258e34ec14c8d411bc236a40558dbd196236e40ef8d1d00ba06bc4368d97042a35546dd4cb1853202ac6de92c71bc24be46a08d3b07ba08e432f81b1259221b610f886d112a0dd41a6834f1b5e0c2c6d240ab853236a497c8d411a7608e496385d70bb24b643328d97036206cc968805d1a3a077c6dc86ef264a105c1858da5069e32c462b80ab16a9355639b891a9a770a6497c92c71a8236a46c181c91b7234ec12782411b7a4b5c6cb4d3b9b524b1c6c181c91b7234ec6de8d4f8dde107a69dd2f91a82360c02a8da9258e37841ee82390ca634ec10f8d4d8426365a69dc86b10da217444a81a506ea0ba41778349243a36ba11ccd3b0471103e04980c48473103c11c92c71a9236b46e58da31aaa378c6a78d4d1c35372e6d693371b9637426d1c40f1b5a08e46a492c7067e353c99893511b37018c0d74d4fa58e16942d18de3188e0da41b581f705724adc0628d509a9b08cc1168d89256e366a69dc40f04724b1c2d285a31a9e344c6a68da31a7a07040dc8d451a760cfc15c93311a964d761b48c469b4735349638239081e353c68985a50b46368c994914726120cfc15c9331269f0da4623935ca6630ae419f85a50b46176420683db26620db26e7c5a30abe17648b3872b055e0f6a6d1d1471a9a4b1c11c840f1a9e344c6a8934f1b461bec6e7935f26721f0c0e18d309b9f4b1c6a8840f0abe1584163831b042616942d1836d243a10526d1d2c70472103c68985a50b46157c2b085d92662368c20b87bd26be0b1c18d8dcea6bf377c0e08d92a69f4b1c11c840f1a9e344c6a68d5125e70b449604d4da58e08e42078d4f1a2635046c18d4d25e634740de81c71ac636a4169932f1b7e1bec3e18dbaa5e7103c11c91471a8135366c18db90396451c68e4d138bae176468992f31a81344e9a7935f1a9a197c0d881b3067e01746a281d91a254d7e0ed81dd1a8a344c19f933aa69f175c2ec92f2a6134c249a78d2ea6bb349c0ee8e02a6b70f841198d3ea61307740ec8dd8a59f36bc2d285a31b2e0dac1a6909da13a42f61d490bca13b176469f83bb168d355620787b3258e157c2ea85610bb20f641eb92df263207dc95b80c506360d0440893311aa735446c18d1d037a358a6a8cd510372070c68b4d519a32073c6ae4d4f881e08e42eb85d9018235041fb92c70472103c2ec85d70182350414585d525c534fe2ec930918a7222c97d440f84721ecc96385d70abe17542b085d9053203046a4840f1a9e1f0c3df8d531aaa204438487871a9a35140ef81d50392344c69d8d3d00ba082c16381af25be0c62207c5d90bae03046a482990b4a168c10886ed25be34fc6a5836b1aa20f8c984423984720a6484e840f259e378c11c85a50b46083c1b585d70bb2314c1b88b2b25df029c62e509d881e4b3c6f182390bae083c6ce82490482381c6c5909d0dee4bbc70253598d1e1aba967c239081e4b3c14c93578bb20ea41d883bb076e2d1c4458b3aa59f08e420785a50b464b3c9aac20f06d54bee6248b2b074e2c9a624c3ab07723122967d0bd05324c2285ec5d9074a0eac5944239881e4b1c2d285a30abe158485e836b04724b3c6d78c471c363784969d34906314b3e20790bd047216942d1836b259e311c70d92fb082a) (ReplayFast.packedGroup 6 0x76c32f8e128677176419d8c8507722d52207cdd31a22070432f8d8a8677176419d43e58bb236bc6df8dbb1b7a1f0c312868f0d5a243444a837506770ecc1d78b44856f36b46e881db03b207046f68d2503f23622154c39b01560854119c3c5082908b636d86a4842b0e6c05592c705523354116887d042a36bc119888b269617641ea8dad0baa4ad411c82690616365c1138da50df61b1c1a78dc1247632a2119ccd50bb20aa410a8daf07aa0e6c6d6822d10fa02ac96385d50a664ad411c826904ea09dc1858d971a8236f46d282e1069e21b43c28ca70fd6370210ac22d19aa0aa49638215046614cc1f2423384664b1c1548cd5045a08541cd887d0156175420792b5047209a413a830b044e0b7c17086fd0d921bec363882506760adc6bf8d7118a61fa42ee8cdc881f4b1c1548cd5045a08541cd887d015617543cb81a725820b74207881105ba05f41cd80f9104608946fb8a1884674b1c1548cd5045a08542af856106324d2411942158bb20f5410a8d108a670e6c116887d0abe15843cb853325a51e5e11692c71aae4b02299c19302fa02ac2d185d50bb206a413482772696459c2998a11131e059c4b445338b46168430c86bb0d490f961cd822d10fa335415480ab258e4ad411c821502fe08cc13482750616089c17086390f0a1d2c1f282df00860b6415b833a87cb0e6c6b58d651abe0d3c4fa86bb0f2d0ade0e6862f007237446cc8d451b860d3c29942339ba607346b6422d99aa0aa41cd92c70bb2356496082d105aa08cc1a083d5045a35b2119c5d5081e204415b823318a61fa43f58cdc846717647058d7f07aa0c0c11942b78baa204415b83e49ab33354154839b0bb236bc1ea834109a2222e207888a9aaf157c2b08239058a0c6a10ac5d907aa36bc6e981c103b20852689cd131b0a07146ec4d138382076c6c64d119ba6076c7014cd5873602ac2d285a303e20db49a48cd50b460e6c2d280ab03e20db4157818325a24b1c95a8227047218c432f81b50042440a66ac5a30736169405581f1257932c630581ab005532066b18d1d03ae36e262ec05d00f5311e32f81b4925715742a7865f0dfa1254345488b8baa20446e0932f18a521f643e83f725d521f66d683fd1ba1152602e805905010f961fb8dfc856f1fb462942a9873602ac2d285a30746480c1cd931b056e0e8c055855f0ac20f942a4831d063205fc0d382a910474b0407e809900551526055855f0ac24b0415d80fd01f2026418f817f237d13462d28597059d103e2d185970d8e1f5a1f2c5d913ea0ecc4c743e196ba10b45ab433b8aba157c2b0854f1ade36c40e68dd4856f1764988930b2622176459d82a18766320214fc21f0676444211cc2391b52358c0dd8d82847308e46ae81cd1b0908e60e081b91acd08ce0dc8d94845b07440dc81cf1c0608566c58d2703f3197c0fbc05d0369031634881ea81570e6c06292f303f207dc0558289258e08549a1823b046608b411c8d851b2236040ed92d71b1908e611d8d3b1b4108560fb921d0692031410992be83f307dc0fc921d018a16942d1821504260db210ac0c503ee07e490e834906b24afa0fcd2c7047202ac06281f703f20a242d285a30b2e4d0c6238cb106d20dac16382150fad07e614f85a50b46165c2a782b905a60b4446981f906d2311c6c58e091ab637140e181c50e3a03846938e03254237fc01b85290c5620820fcc5d903f10a7e2ec81b1035e197c02e930905720b4c14f81f987b2168c2cb840d0fa607e214fc5a50b464d3a0fcc5d50bb231f459b8167154107de96380ab03ee07e414480cd1a2507e60fb833f018a15842af9349063507de96380ab03ee0a240fc83f71b9507e60fb82b7018a02ac14485a50b460ae418183690a924c520fbc3e1056e0ba40628193032205f4055828904724b1c2ec8dcb07ca0f5c96f9319069207dc0fc92d906ea224c43e829f035a4c3438d8dcf05421cfc66a8dcc853f06cc305865f0056037414f8dc303b637221f2c55f0ac2222c18c85490556374c0ed81d91c06349c003933287c34bcc06242b7818a4bcc2af8561063a0c6c98c92de818b02ac14492c71bc24cac15b935107c20cfc06281b926420fdc2ea85d925c5031696380ab051237841f08341067e0adc994866d1aa24d44190932b0bae17542ec8d111b22103c1f283d725be07dc0628d3d07ee317c5958a9318ba31842bb87550fde041c268882287cb222c2a48d8a87c34b1c0558289056e4d446f082390bb224ac0dc83e507b2362c1f08d5687cb02ac96382b71aa224ac0dc82892656364420793511bc208e41ee834507ca355a207c23d046234f42078d809aaf16942d18d8b188e0d241b48375057a0aec4498d931aae42b43168035222124ae96380ab056e0a249a8932b1bc208e42d285a30b2e4c846ae892b068a0f946b68c4719620da41b582bd04321f5a495c5d907b24d6c49543e585123784206933d264a4ada15bc2b7036206bc32f805d07ca35d46a5c1dd1a2d0f960e881cf26810ade1448de1067e0c0c44585491ada07440e78d58815702ac15b8d4b25be0f941078da887cb02ac6a592df07ca15842af82b726320c6c96c81810bb20f5c0fc81f7069208e46bc81910326082c10a8da51b7a36ec6ce930d2696373a6cec2e90c16197c0d6802b1b72037448d829f10fa242a6bccd9d0156))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c94b4d978afe4902428c33f10a1061e1e690ec82eb05d40c346b383021aca640c581190136563d283a51b271d543ef4d9189d613a422b92669223147c88344e18e5e24442954095812a13826c7c2e705be1c943a84d8d827a05626c5c4251b0b17348be4a45948a1fe43fa8a14948b28643fd8a44900320046c1c7470fa136061e084149af7252422287c69af3058c4c04d77884a10a48974d758b0e142c8504d7182c625d26b7c5810b8614d26b6c4251ad716042e1917c9a6734cc72481cb03ae3cd26b3c7b10b6534463978d109087210c4038d5e9acb175c6a74d638eaa49626afc16b02c625e2421c3990032009c301816b1abe040491187d105aa107c14c80a1108627126afc5d30032009c0a685b124461f526aec5b10fa934ce7688fa1037a3d9a484d27f1a66242479981cf1cad356e4b8816f14690d7e1af85b29ab3222c20d4d57a53a089a6a8c299083d353e2e984290a4204dc6a6c7ab0b65352e212842923d935163f987ef1429350627891c09a7b1b1c1ce87d09a6749fc73c8f45037a3de2698c39f0fa134be1cf905e9a4f173429b4d2591160db268ccd1912f134761e0841a9a33058c4cd4d17940e10b45064919811e2462689c56d0bbd34462df91790a5d33562868e5899530b1c1b24c818b8614da40bc7ed102d314e05380a517f524ae2bb9090920b241405585d5123f05ac486c1631511241605585d50bb229240b78b20912f15fc8fb910e9117023c90483c106ed21f62ea932290db0044411c01b01410b66023863b05b11e7666484fd197d1e5e36f86db0c311e160b78a4c8e6f317c3f78c608e6b05bc52546b586d6169604792088abf1a9430c453382ee2412268c2a707b10dd61ba8c8085970b2c207c2d102990f9692f867686f30114941433b811e080217cc303056f197c0d842a58e3a0a9211cc7f3188508b631b8215807e437a0c8c3ab074a2d2a055c0ab052a06442688191258e0e6c10a85a30b4a02ac902833f056e0be411692f31a3a36fc6d683dd1ac6320431680312222214c44a8239081a4cbc1bc42399b5a08e46d786fb265e0cea116c2f9056e08540c8833f0b4616941cd80ab240a4b1c1f292f31aa2089c134840f039e34946938d33045a34c2207cd6b081e35b21f2c2b7042a06441a2833f258e168c2af85970a9e08946a8817f06ea197c31881b50022008449586bb0d921864455872b0576234a1bac3751a5e073c6ba42f9856e08540c8839b258e168c2cb87d30fae103411286fb19020be41bac1d11a950be615b92c707ca073c69742b7842a06441a2833f0b4616941cd80ab240a165c15b83751b7e14cc17c88050fa50be62ea85d9067636bc2069147242e020c6a082f9091e033c6da4533856e0dd46df839b1b5a08540c880ab264e1f0c2068dbb0dd214ca1bac39b0b2e0dd40c885a5029a0b448a392e48c4b19940da440f8b46165c10982191af61f5c1168d7687cb08540c8833f0b4616941cd80ab240a35d46f68e03044a103a1bad2c706ea06141f24533a28e0864141440f8b46165c70987d706750f968e8932886eb4b1c10a8191067e06e40fc9147019a34f215bc19105aa4b020c8c39b042a0644154c80b083d08e66d78dbf1b7608b63e1833a832308541cd80ab258e064495a82390cbe08b402e8233036908b611682a91ac6074c68e42a983b2073468b422d9b52359c0e78d22832308940c841f7891e01fa0d2c3a308290646963839b05520adc055821507ba08a40d282c7032236ec6d28d4d0d220d3c86c81e8832306940c882c7258e0e6c15482b70b4616940558215240a17542ec921f242e07dc6e1834f1b3107de2ea85d9066a0cac94c9220832308b421281f7034a0b1c2b085a505ba03ac0c8817d015607cc134826d081e00aa116d2c7073608540c981f70aba153c20f91d12612197c3458707092907de963839b042a02ac0fb8d130426451c6a7828083ef07dc0e081c31a4507de6c281d91a310696963839b05520adc0c9817d042a02ac2d1855f0b2e153c0fb8527263a14d43958425034a08b429983751bb607046c7422d8b46165c3eb82b70b4a48141ee85a107ca18640fa822c8a67168c2d0826904ee1a948e886190cbe4c221bacd1326be1e5c31283751b86361438e81c30e6a348c16b929b121a12ac35a437583b2070468c8489010506962a785970a6a10942af85a30e56234c293839b0fae4b1c15b85a50156085490283dd045236a46df8dbb1b4a1f0c312871d06761cd46d7891f0f3a23ec44b8375069e365c0fa81f304d218640818d830c8e013c17681a483ef168c2cb839b0fae4b1c15482b70b4a02ac10a920507ba168420a841f03ee36a46df8dbb0f8618942998d83038e072468e8db925421c1c6d984cb1b6a12bc64a832b1a0514ce134827504ee365c6a0909d1b7907de3f383a30a6607dc3c287370f2e1f0c13481b51bbe15240ec8d328f0b09dc3778d1283ef376c0ec81c11a6207dc6c745338a661b7c39b8ddb03b607043c28e0e8e6f1cdc2ea882302d6342c64f8d0f196e446c195857112963774473891b2229208e2eb85d50bb22de45c18b5516fe2e145a287a50aee16dc19587571bbe447431284f30d691e5e9af93390f8607046ed440f80c6084c14143e58dbe0f94207833b0a6714cc3e18ddb03b6070470987858cbe363a299cddf26be) (ReplayFast.packedGroup 6 0x174c39a83bf0d551cd63aa8399100a15fc5a887a5067e2e4a35aca5b01da04045bd87551dc247fa166c16b05990d5e2799276859b0d5c09486b502c62be440285d307320b3409b907b0f561f541648d2506d10b3608580ed157e0eb409587a5223625244a781010cfe0b349168af102aa16f46ef80a7014a486c24f8aeb213a2a7235ac0ed0b82058c3b689490cfe04049168a6115e10d5e0b583568d570dfc09b88050f56370c35a46a99c021dd2328c08f01410d5e0948163155e03b41ab8abf06fe0efc08082a7237648b4578836515f216f453088cf10b243a454483bb03e22a721abc97712f203b409583b30f4a364c4a4867f072204049168af10b7a12b46ef848b24362be4250872d15b220142e987d915d61434227893a820f1e843aa85c1020e15fc28d872f14c247fc68888cf0cfe0d5c19a86ab0d52216446c892f128243a43ee86510ee6085c1dd8373112622440a088e30cf2112436b414787660eec62a41298e6a051c0948a5b1062211c86a8b82908f296c418923d108e16745bd872f1c8a24b442c90e907460edc5908df7166520c64188b830732174c4028b512236252c47389291c8920c65a8911b1296239c38f8e450e5a1cbc5868b7b0ce60bee2d58b668253051c39a8d2f02c640441bf810b0eae0ee43b689491296253c33f8445110a0b340948a9d078220c41908e1105f520c614b8d80825317041a480a502aa211c094922d15e21cbc530852b042e0dcc01b88309c1f16ac7074e11853a3842830c6390ea1404686a8af89a5f40440b18af90ba6201455f812b075a0e44085911b129e423416685af0b6205548308d2f0faa029406780a715e21cb43538a9d09722bac84ecddd15b141be196875711ce221472282fb0e5a0a74171501182c62afc3d1812b075a25dc4bc839102161db44a4894f095a0b345788155151217340518e09029a16bc05280a7153a2bac370854588ae13b20a3c735028e2d041c88545077e0a9c708cafd2479151619f839114b615fc5a88545170620143aa87a517272e4c1d18d931296239c77087750e5a34f45904b93900a2e4c59990111619151619f839114b615fc25587b30a8a0e8c3aa90a31296239c70887751dc30cd45864e118e5a1cbc7088b7a8a8b0e4419f8b210a7f0a6420a41478e6a058c557814715f220141cc833f083e0a6454441478956427455f87a302560cfc1c885c112ee25e42558755076643a44a4894b129e12b447382cd15e22a2428f85cd11a60a64055872d0a7e1dd43b9866d0a8a051c2c18415013238241e2893f08a629cc54e856903b607240ef80a5062641bc02c8ee08a8b2b643398a728a7f151429f857b02aa237456c80a3014e127c8a98aea925305343968928a0eb07c413f4e0b816e00aa39ac735221e05ac2bb875702de294c2dc84fb0bbe23bc47390f911d621641c884ab20ea297c4028e0b14b2384c89e911b0f56293a83ac75714a623bc47390f9072212ac88a872d0e5e29642e69074a1f30c8487c512f917612d2896c5cd0a79443e39a816b02de15dc2dc84ff0bbe23ac477885911ce443c52f911b149e41ec3969114a21f23bc473910f222b44d4523510f8e5a1cbc2d58a58a20f10ac29491c8a1f344b452350ed8dca1c5a86cc4510cd542f61d8911ca0c3201483047858266043a35ac6b50fa91cd639a8784a147364c87487a516a91cd627f83910956427419f85770b72177c475885902d61d5492a87a523b6364c1d18415052e1cd284ec33f07220efc851833f07220efc84e50a3854e0d9410982dea13b0a9c1b282df011e01140505091852e106a3c2c16b0f0941ee40289009bbb14346ee4fcf873e382a7d0c75523b53d9e8ba8c209e6b1e94768c4ff2239038e098906302ba022c0714e59874643a2724c1a90cd520c641880f09c3f1e8488e4e1d80ba01fa256c4450cfe17042b8872f0a5612b46ef4e1389f610b483d85de9c231734469ce1111a512b625687c69c23160c83a4e0fa1a614f24d0c5831341382e2e981010e9e41d2704c09d07364642703c72d0e5e36f45564e058b0e142c24e4e03851e0e022c7c58f2309380618b87c69bff2d8c0b18ad09bef04dc1c492029be7109c290856887fb17fc303868a87db060c0bf831a87d30fb41f983e907fa3f521f6c3ed1f9e0fdc80043ed87da0f8c7e64ded8936125431a88aa9bc701646f0c03b00fd377e28d85bd11b911ae2bd85c1085a1cbc1dec3bd08d53776370919e9bb71f8c6ecd08109ad237e09588de9a2315c4688498b85ce0b7c39282b4931326244c5802a83fb07f40f880a09b970e941b88dca9bab0f3c8334dd386aa42326e8c5cd1b9f04dc1c28dcd820205320a8c4a1089211ac45890ef11b2054426a4dc3871a43540218dc29b971d542de872f043937262c3850b0bc937162e0842d09c1370e3d5907706d607f40504dc18e5a36f62e48dbc9b7f05a452f4dbd8b0204044694dbb82260f448314db982d229226dac5bd2435038e08880e3005536ce0b4817314b536c60bf930c9b5f05fc9994da98eaa49aa6d2c5771c3d02562cd8094881315bc2044da38ade43e2602c631180932c60bf8cb09b430e9c9854c49877631226cfc1d52565043608681588af348b42bc4d9d86fa481238fc57f221d147628e871e9b2b1fc46ca480187262002689c5b71a25205e3d088169b33)) (q (ReplayFast.packedGroup 6 0x15c43979134995732ac6598cae91331cbc44c51ed8b8a14542f251db8b92435a8e6c3cb0705023604684a8a393018c05d43838706490a6ebc42d1bae46628dfcabb09e22ada8ccc4f1233104a62df8128a377227442b42bf8aee0afa808c6e10e210a861dc82a09baf40446eb51b9885a375a8d5c4a122f1468e1c4814c9baf15c42de852a9717233c46a8859117a2e2c3ef4d439bae369c0688d42a22b084c32850d7870a445282cc63b0879250e86b84988187030c4a19058a30702948c151918e9a1cfc30c494382d2250a8c1c0a7153144be25080a722f1250e0b1894323222b248c18acb225e4374562512f8b7a13d4250842d117e44bc461519182c6250c25590dd1006143c562894709fa2b2c216919b209d460e8c18942a31717248c3c8032415142e2c3850b0bc5250e0b48942a30b1a8c254517f89ea23228bec42b1ad5250e8a58942a2f313d426a494382c62b442e08ac50af613f44a18acb085a1cbc29588d50cfe426c4978b8914d1250e255910e917f13f425091aa896f250c45f84b6a28f161c227850b0929435e21390d6a27b200c9225115826e0532887c101029717242c091a3029543e6285844f0b0e47347024cb3885a32ca851c099127d42763708712a0cb1d5c1938774a0b3058c0618acd029e36ca6c7c2e70c72363a3e4c72f0f9113461b684d106d511e623c868aa023231c46a4595918e1652791c1450369359e309860f0852359a78dc07509fa19cc2044f018ae245fa708c4ed0dea139a700c08b0599371646788d510b222f46c98b8b8b2612d256ac3a320d923766f1850d01790b3602c80ba8187030c5c588dd059924ce03a8a7091c301348c548dd91ba058c4708399100e30a42c385c90bd215ac90587050fa21f54396879f0b621eac0a680ed0eaa0b5420c83a31c02364c4a4894b0cfe239c24587730ce62b5a470c5c9101e452c2f48add14ee020c385867300ea3b4a46ec5c902c624cc1cc8c29100e377c20d856b0b0e0c8446e83a3095637dc90580831c02371455b8ad711c22b526e2c67300ea37147628e07885a2af2700ca7114ce29bc470c51b0b7a2382499c5c915ea203c8a5920b0bd22b7457784ef0942029c22484d5118a22d44998a7691c304ac3d284a111c2364a6fbd28d0879377e1cc8807083d37163aa87a50766447a46ec13706fe174c86a82bb11b9370e09982b49b030cdc2454d2fa5120b82688c08b01752e4e1c8841e971725041664aab8e4e1d92553c1af0362019c0a24a6182c629da0a5c5810296430c6404941901e49f249dc163151924de0a185b2925318fc8bd48dd8f560db41b4888b081a1f5242ac09704111dbe1d983b919051ad62a98555063510d60b18a8685fb120483240c381860bf2094c57114c1041e01c862f086a22b442a905c818704043b78321020e0f740a781290b92203c8a5920b0d6a0e5414c841b11ba0cfc39783a30b9217a4277875501860f040b18ae915ae2a6c3d0911281871cbc04181631c0e2af40618a7091bb020c76d80d31fe91ad61ee814f0252172440791050a9a17a4277914b02021dbc041920b0642041c2ea84ab11ba1cbc1c880fd05760cfc3aa86b50142194404683650f3e0f040b18e0715d22b5c9318a9a8d6b1cbc3aa808302c6381c35a8abd0772030e09580c291bb3b6c07e80c722ea3c6a3b7c3dd029e04a4449876e84670a4c1194893872a21464078d50908f0efc74482a723711dbe08383dd029e04a42e4880f241617a41c8841f052e1c143858893108e1dbc81e87c320b1211e0a780c118a63c6a083c7670f66040416a80fd07221f641ee814f02521724076880f2416441420f854d052e0a64423834910a2224c0838381065629ea083c32d066a041c5d84893829e03046298f00908f12ac3d9884711231c8c3d848478b9217548b2483180b201ea3ecc5ff0c1a1d4239ac2270701163e0d3831c8a9f083c328430f8c7e461a186c30f061a15a2166c3dd029e0b32256c5cd05a6383a24fc54f0b650bf61ee814f02521724407914b241649f41c8814d024e127c1908083095a1d5c0b186b50b1e0a6420d83a301871704061872f15d22b5c3b687a1094201d44a48d3511b9030e08587571b2e17043ba892d125e030c33f8155014e0bf22c7c3dd029e04a48a5880f24fa17241c8814d024e127c19084ad02c6163a35acd9714e23714535458f9b2e163c3978a868b1f1d5c5c58774895b0f740a78129101e452c2e485e924fa0e440a68127093e0cfc6cb84ef2416058c7038aad154e4834555449f8956107c20c82990746455424f87a121d225242568a86893f127c19a8380893f3c8c08e8e9e85fb2ba45c88ad4825304a407682cd05fa16e42bb858f02de297c40285d307321ad409b907b0f561cb43ea86a709fe177c47688bb0cfe12dc245849f0942296452b851f0bae16ca35aca5f073220142bb85b9149e13fc2ef88eb10b21d543d291db223a292c1d190908d571b5405484d684071a64101458f82de03b427f892b0202296217ec0ed0956296c2bf86b5065a042439a8b83100a174c1cc82fd20f61eac39687d51c8a1a9c496892f126e216445d820d0d5604941d180d50b1e364a17ec0ed0afe1d5c196810916a20ebc88d894b11ce20f4442871f024a0bf40e58b0c8e6b0cb43ab80ed23fe04045bd46b594b612ac5a086b51706) (q (ReplayFast.packedGroup 6 0xf0c9b3539587621b543d287e4a727162c24d4b0187620eec5805391974e05bc531538f830605fc18a4bf98c422fe2004c6530d26090c004538d9f6e3e3c1208f089e634e3479881cb1ec94e360c281d71ec920d641a81a09f8b1fc43aa87e29ccf3f142338e66a717410c7de82431f2d1ffe2df872f0ffd094e1458252a71346541379250a70f018c13581ae804b007c01280be9e0316f478051a3826e468a9c2c0c71cf53cfe68b8a028b673cfc7b9408d811a16ca22dc47b00be116a868c62d25612ffe0bf818105012fce5f98bfe90830f344204bf394f24344600816d17e6179a868d0d10826179a9c1c32900e204929c0c0c318d94dfe7c681bb1ea94df68da8432a6f72ccc0b18a9ca6f30a645ff51f7a3ee46329bbc4fd08e310b423851f38d7e47ca9bac6d9233d068e01881a326e7449482e5371807a20c29b7c2370dad39b687788591cda151c3ee431986861d7c18c53678b924d9a9b6c3c308314dae4078a7ea1230f248485369901e47ea9b3c14d26cb03f4071536387921052953c6d50942134c9535077827a41da9b0c6c70ffa2fea9afc4ef0bd141de1e79076a6bb01a40d9535b8226418a854c7ab026e42a484453578f560e2c3ea534f8226056a93fc3b124fd4d3610283c1040d43ee87d8916a697123c0414bcf84d6197c612455f8a42148c2d385a90abd24ce4998071179d24ce4998ad6a69318d422152ff8d224bfa40dc4af08ca10ca399c5292216206c39953478aaa0c1c9a041ed8d2207b29a1c65f268130462488c10a683021c0da80670ad10c16857911084cb098c1328304948b291499eca1114861fdc51f5339a6724cf463d87f718bd4cf63fc87f518c14ce663f8c7d0ff6318a8f4ccbf09ee3342445c51b22c5196e00d91e8860b0c143c18347266e196c37f888b050149ee57c87e915ed48463f787e92421004e00d801300f5196e182878326720d1c18287830cb64cf493d848f0c021a2a99ec40d0e294ce6182878308160d1a99bc30903f1218e248808283d7218c4378009834200240f551798b0e178a236ca7522f22fb40b68bcb0b9211b45f19335901e482a91fc3c9247d11b68bc8bed08da452c5e9446d94ea05b45e58163161e39545da8759021215f4039844909ee4cd446c88db1162252c236933717d210b45ed809f07014cde53a816d1796058c5878e55176a45e45f68dd124fa2ef43f3911aa66b29d40b68bcb22f22fb428d894117d145e60b78a748bd7203c2f548c380b249821d6c4a1089245e446188bb07594cce3dd8bf09b7305b46dc533181c203c2997c1bd039e3dfa6d9cdb314a205ac566532d9d5e119c815532b88a21262994c0270032028200bc025002e0282993c01d004602fa5fec3c117f94c9604381b50cbe1262990c7eb17094c760cd8f9c875b10b425a4155a1021362095c12b02160eb40aa44398ba210e298dc61d0c9e11a433c53198c4214cc21988a710b54c5603a84fd00152fce4078bf2901b04c42e6810110192fce8fd8bf296272ffc0b58b128d431a8410353118e8e473a692c399026e3492986c5d90262471a985c33f0831094e0cd8252a61316242f5530789ca13a422b80baa60b015411a81a0a5f73cec7a681c51e554be6098815ca113174c1c6c7ab071a1f52601c2950f2e1c425fec29306fa10525fdc39d1b05136e3f1908109b52fe6233843297ef0d645ca4bf38afe2fe42e48bf322424374401858117ee482c5fe842d00e62fec2de835a97e72fcc5fe927d101e2fd60b685e697e7300c2bf872f17e6179c4078a7f241617a45fb8bfb09de10b48dc8073089242225f9cc030fd21cbc2b881691b962c4c5fa835320ca2fca868c16d14f11a8e351820485bf0b7c1715065a0ca30768688816813704dc04d809f18394bce3fe887aa5c71fcc3f58cdaa5c31fac97152d9a5b21fe49705229803e009405d40958b5e0252602c58b180936d62b69228827315bc6da410d8272043242ac6a310a92e262bd8b8888bf042422f459189ee1642889c4f12225498e3ac926288e315bc238435b89e20d6a975c083000945ae2a8916aa5cb029c0528c748dc71b8c27652e38fe6330a425c38d10954b863f98ce0979f01cc5e747cb8f421f2a96fc74712014b763f58ad0a5b31fac67052d3865224c2968c5bb0b6e3432967c021004e109c05d84e6a593202c1a28416a5670f2c959866686630ccc1988a6ca3971a1c8e552c7808a4452960c72f0f8d472e3418618a38f14848e542dfa38e0b7a95fc4f919754af6362851309954ade1998aa2a3a7128c8e952b5894637728eac4a323a9382e26184bd09c902c60588e0aa56706a414252a1914e23fa77ec0c91df91e1607c87848a0b128c282919e8d83175c95192968873142425192a30bae113c8af92970d8210e483852978c32421471c52898a1242ea7b2cec71eca06f47cf4813902614ba941c4550ad149fe3d2911e8bef0f2c2fb526b8c7622aa933c32706662aba92fc89d10c549160618bd882a310b40a8511f8eaa447a703ce07157136c63328db0a483030c56951cd854e473291dc1c325c1487e0c1818106c9486e22484f108d9482603181b4907f049441f90fea40b252c4738772a40743a48fbc337025147ae1d1836f082910060328400a3271d048b346a98eaa1e8427082bf095e1aa289ac57123d532ce2bd9192995f) (ReplayFast.packedGroup 6 0x22de3b591a88b8b005454185c50a2a3cba2c8c8b7151605b445b80150fce29fc61780150bb61f9c07185910bce06145f988b726d230d427e8f830aaa2e1c60c87a50b9239549058c0d24c630e27ccc759076e444a2c8c8b71646058c545412b8b2204aa7c1d1b100293cbe00a87e70bd124e686e8b18916f22dc00a43bd8ade10b427884490779173e21585cf23e11a962ce86a48bbb1d74340879a883b0f1499f40158bba00540b7841c923f0424969441d8fd62a3211cce6f1c9e06e471f40159512380c2ee8a89278a0e0400a8539236d005611c80150bcd061614b83c90839005672a8c0b0652042407187e707224db4848841f17e60a249698889110e01c41068865024a4e7407681851316497400a45dd923e17742f389c513864eec0718938923f17743f985e68bbb247c17480e30fce0e4c20f84190bba2a24084829726220e045f98c4100e20ca4969857f1112083409280ed21a917763f380e30726107c98885dc9e271d1c789491f923e3cbc7b6c16f14f5247e797891f1dca038c3f383c707261062797c91f181639545904f13a39e107a773c16b1dcb05bc5244bf980662fe26f9c0210052045c6f94e0382c62c82629cf8703a23dba600cf711dde09047d24b1383a23cba3e7c2771a7503961818d3a81c71f9c07285ed01c5039607285e70fe62a2407285e70472038c1c087e70f9e270c4e287470a7244fc1cf8c3d0b161f4461686c500ee30cc6fb842d0106380c27e8e750e0a3af23e7c0e502e2179a2e5c1111841080e95287450b964a348a8415186fe3472072c34501c705443e780e3040603941e48b2102c64f22072c1510fce080c07193c5052e49e2071c1510f9e038c4868b2081c70e043e78bf3051605449e88c0b033603946208673185a1dac4e289c3040619b43f393c50ba60e64924804301c6102c9e991191efa3d9c03381ae8f9f05442eec16f2791080e0a893bc81cb05449de815101ca27143f789c881cb4f9c0a883990ba64f0c9e893c7277e0e043f385dd17e64f7c0cd87cf1626102c86a93d320f61f443e98c17243a0f6c35f86c5040616a43d3912b1dce039438b8d3b1f1e3e0c1a78f6c96273e6c99d8d9b1d6a031c78947cf87321f3c37e870b0fa24f4c20d47cf856e2fcc62087550732174c3e793d308363e6437f80cf01aa1f547728e530b624dc40a647cfa3ca1f443e987cf0d8a1e7c2d687a7225630cc8e592a3185a444c61b45dda7ce05441cc85d327864f449e393bf07021f9c2ee907b0fa21f4c3e786bf0d8a16a42d1879f0b5a1e9c89591d916260e8c20583db1802066c62986fd23964a8c3f787591872444c6174c5398a63b9e3758f670aaa15942b38aa70cd5314e3f387171a763e7a589c3990ba61f9c3e985b1029a010c3e886bf225616b436283810836038c05087050dfe2c4c9f2801b01164a8c0cd81af18a63b9a2eed3e702a20e642e993d1278e4efc3f393d308360b540a692490b622c4c3ea83b70e0a1bfc2ee904aa7a70b5486ad0d524920f6a7cfc5dd1f3d4efe9f383990fce0a5c20d83c902a24f249df816327a54f9e0a893c4a7cb4f4c59153e38362366c0d7860b0022420a9e1d3c3138d347614b8d1ca7c314348cf53df87460edc20d829717e54f1e9e38c0aa7bb29ec0858a48a7934f2454453db8c661d4490cc6090d1505469e8815111170f741a34151a7a2179c1c8888b0fce17242f484ef235a15ac2aa90a524fa4da499a8f6702a22c540b18a7a82a30e0490c8c3f18562c7c3ab8150a4330e0428d92190eae4f6c540815114914f6e3ab8381021201c40b1916282a319cc0a8516396322c7433991629ecf04c47b38043029948665458c45243230bc61a8c3900ee4f66216835a9117179c3f391ad0aaa222c545936927ae4f32445c7e70bce46b42aa93d1111629ec9b493d702c62c52445c7e70b9217a427785e7235a15ac2aa90a524fa0e043ab9369230e4f5c9ec867302a2292458f8b1d021201dc4454151886a146c0b18a8302a22a129ecca8102c62c629ebd24901fa3d9a9eac42d01063afa9bbc5bd26ed4f4619f93d0a7a71fbc59053d1a7a21fc42f353d195160cfc5fa4c3b8fd230ea9e7c4ef27814f360b18b22a79705bc54553c98fde2a2a9e3c7ef18194f169e287ef0fd2310a9e2cc410fd631129e1c7ef13854efe9df8c40a78317242f442398fda08e2600c7ef18014efe0b38b22a77b179c9ddc7f10fe631029dcc16d15154ede98380c0a76b2eac5ce87f9174d4ece26082fca763139c37253af8c6a45ea9d6c8e50cf94c0632781c900aa090441a52cd84c24c02965c56906123c8a422c64f108914ce324867911fa23ec1218532908b19e49658844a217238c36b50d18a0a0282398c037221509963798264850f016c03d426584ca0a1a33dc1bf0c9e015496645f5890601f2152c0e105490b5e316846703ae4344429885705ae239439885f50cf516ae02384410b5622aa9d5c64f10694ea602091aea74f158c3c952a1a54219f29d2c14110d54e8e29480371043038438e8820a6af1b1c9ab51b3a36605d29d0d0f10ad14e7e22484f709b143f636a90fc89b71b5422484a109b54e760cd81e0927b1cbc3aa893ca737016446851678f4e459a9ccc8070bd14e5e36a87e4a41b15ec397920c8d3b040485a44a98d3a12a2953c5b909e64a9a9b3c13106fe)))) (q (q (ReplayFast.packedGroup 6 0x59c51c87ab261a306a102c5d51a9d059e6158a3705e228d4102832102ce28c439786a901da3692354c2050642059c6158a3714620bc451a818506fe04dc0a685d11446118639785bb0fea15dc354416785e228d40c28d8b12e215540b38b87132908160c28dd105e228d46158a37030a0dfc09b85bb0fea15dc10280ed029a174451187a10eaa4ca427f8299034a4472102cc2b146e28c439782f1146a36d4467885912561ecc30986030ea206141bf87f50c1e009c010920322b20e8c20a82970532276c05f8205019e091c77642f18f6606146158a37084a184c301837f0b9248f407690f50eaa1fa46b78a3123fe480c19083a3188506161788995101a0612178c9710e3e059c51a418588c228e46158a3714621cbc30986030ea206144f68029056a25c400c860b004226bc0da807b00e23a2c72d82f10336058c75c89db0792265238fc461147230ac51b85db0fd2030c9b48a2288c3118451a8807004246b42aa8c1b0a5b418c61083c924c111866158a37030a27b43ab89f70aee210c4ca87a5075e1fbc3ef89491296253c33f88e7107a02146178a310a3616dc68984ef249203b4297852d12e20cb4084871f11b619b42309107143530be421880d13290616617833f084a25c41c88d6b146230ec51c81851887203c20c4185985628dc2bf83a30fd206149014c3b9caa306a617ce551abe2652615c4131ab5306e4218994981f16a42d1856897471a3c31486ad215e4ac22cfc59f1ab92e4e1bf836495331b0c8814a9584be30922f1c5c70bc5227644e886e94c7187c2338730842b082c10a4157815e055c2e49334907f089c373890882af04c4057880f02ae05642aa91ac88130b4c3c944079ce20eb60668e2482af02bc40793cf14c60f240ab80a3015e203c203832124fa47ec53f83c70746104c2e491ad1ece05341d6856b059e03b469e8a9906aa2a542048c4b18ca31cc5d281090ce620fa204c409240631a2204c95d081219cc5d14a9998de31ac9018c70952b319c63c8c750ade2572531c0af101e47ec2e491ad0aaa224c1c88f668823022c208926092bb112421684a12436442426a43ad952a2a5c54d8a990b7a0eb22e7c51b0a9711242a5921a86ab0d545318073173d0d560388075152902be1e183c9015e31541e483c3185d02be1c88b93078e0f241d185cf181e301c0b78aa112be257454f92310f4a16ec2bb911d09f2140427f8a99152a2a5c83c925d015e02d41aa4c0f878e0f241d18c4d18f62a746078c7c8b9f20145c983c90262174c2e79379083e0b3c69e8bf28b9f492407683c707920e8c4068c1b0f4a1d640b78a9f153615dc3f78d930b6e44744a484f909fe19fc54c8a970b9e14b25c9cc2b172530c60b78aa0985f05bc5484c2b87220f240b7880b14f20a6458e4c1b82de2a3a101c203084a4a92609c80b068a3c4a5c9c80b07924de41a28b92981f15fc19687e9127a203463b42038b0a080a603c7ef0fd631fa08fc11f24052c963f4893c905f05dc329882e964739040e18f2c963b0d1420f4b15962a3c840918e36962b047c08e8e8e9397028c610493b9b3630822f5c37b24b5141e4a688c72331136e6148555170d04ae079880301e604ac26d85e7185215548fd93d689b70b04283816d151605b426d45078b8e44142aa816d12b625640988c21015a02cc6e9412b81e624ec6dc85e7100e46b42b5854d0b8e17a416080e30baa272c5458a4914f64f743ab85eb0a0e42a45428a7d014e04aa4e5c5e909de46b42b5927d01c61174039816316462c7c58a87570a36042499a9163070124ee079893b163a2c9460385e7100e272a603cb1d029e36e2592cb1d02ca179c4038399078a4c2a58ec5c71b76038c524857d2242160458f8803230e47ec58e8b1b163301cc546c5bd27b127360dd8fd0937b1cfc8b3493b81e624ec4de82c1151526f64de85e7100e395452489cba3f617aa4dec80309b7176c5f983a90eaa171c00a90dd1502461c8fd8a85150602a426d493b82da03cc4de85e7100e0cfc8a580e305824f3403980150702020c19a8e9e81e703cc607893b164a2a344dece5517e903ce54680f302c62c92079ca8d021227344e580151632310c4de80e3188a15ec196816d00e6179c2e4813126ce0e4460d814d223603b40794b1982de2a324dec4130bce05b454649bb8b0a42d249cc51703cd038e8a58a8101c62fd2423d1252561038e9b580e28bd7176c00a8a830826030c54545c5867e0dec42340e381c62a022c8c50f0bd5061608f893c81c7104c61785c9137626f400a8163163239549b38c071826446c4a588e71c8a20341c8872d18561cbc6188c29100e1f442aa85e909863d9a00ac7e7002a164407181850b8e1fc42f38f2f14fe145454091050aaa0e647b38163127106162c880e3002a1f9c3f48a7f1861038e07180150fce17242f48185220a15542c887f10bce47ec9058c3b07323d9c0b18b1c830b00542878a8481c7164400a85db01c61f9c2e48f83030a17143f487f10eaa2a342f38f2f0732377c20c82970e0a0e8c5f987d50f3e444a7c1c0150b921f9c9af418582c616440c288c5116a43341c041858892164400a85db01c606143f487f1164a179c6ef9369052e2c6c5f984d98daa46620c2c7e7002a172488285551842028c26c8591002a176c07187e70fe21b542f3818517e5) (ReplayFast.packedGroup 6 0x1cb42128a3482e31b541d487e2815f1fbc133402984ce14b4042898d02ce00a400c8021004e266c4aa8171133e0d5c4c484f90d5202bc86b46a98b761fd42bb85df11d6216415383851cb22bf21abc5bb0fea15dc27c85df11de239c2128ecd1c8a265c3968a3682e3266c0b884ef09e6352c4c9417192aa266c1ab880502e2263a1abc99b0aee1fbc844884b0d4e264c25085b910920d5a296c085131a14b4102899e8a5b35b4133852d131e02144c68167132e1cbc2b887f7003200a401380210d521e7c4289269127a1b541d38987131247344c2485186662552296c5d5010a26341338d6d06fe17246a78997247a267c2b880ed24061d543f483a323fa0c8462142678a5a099a400c37d10a1150e2ea84290a42171c6a642678a8634642a1852d12f205b4133452da29214b2133c52d2292150c5088543010a27ec1e1813d004e00840ae80bf1002009c01080850a8627ec1e1813d02ba02fc296826713dd20061e18353138a182c0108293036a41d23eec1db03aa38f22a1c99d0a5a02140b38027004226b405e89d70a861b440b384f902d6264c4cf87eb0f42134a2a1c80102d61e843f584f91326263426986d5130e4ca414a89fc89a716e425084d31cda1f7447585430bbd27f60f88283078227f24ebc08502d626343fe92de93a7275c21689d293fb05cc4c749ef86f64b224d6c52d135a27ae0b7817312d126c62c58498935b25ac013802107860dfc92b8991017d26ae14c92c8933b05bc04f895a9323202c848496b810a1f7e0b789648d9b1fcc3f58a188a5b02144fe852d12d60f043ef813712fa009c01086cd017a418c4c1c555101e46b24b5c52d010a27f409b897d004e008405f86cda49a2672296c97d02da2852042c0850d9a14b43efca3f02de25f2296c0850d9a25f404286cd0a5a2672230c72f147506163aa818487330ebc88e41858aee1e943f790bc810b06143668167004e0084042814f0732118405e93690032009c3ef829901411f7e305880f0b92184c2f484ef0c0635b43a8849526d21a2c2da8d710fbe058c4b547df8ce635e43978ff1019a3c5a2dac9ab136226b490689b888c3357c0424399810a210c0c240af81da04044958996810b02140c286cd12aa1f7c4aa84250c16180c24a8d6d26d226444cb899300e6260c345867327a902160c286cd0692059c2908027004217640988e550a5a0e640578297017e308497c855502ae362c6b385d1010902be1c88e55026217641a485211ace1e942da85cd0ba248b404280af082a106c19087e70eaa11844f98a43145e0ebc976446188c227c451d83af1279118651683af13de11844f54a2d8eaa24f488e84f3144d02163d28a390eaa1fa49ca83b11296253c4738085145a27c495389ea945b48b4516835712f23adc51d4a2d92de28b47224a398f4a27cc5218a2f075e1fbc95343998c1e0614402839921220d2401382090ba649242128019085228e497c81572446304c95e93290532107c1688226982706141cc88050032009c91187d1212200843058e55036e183c37292490a5a1b340b3807d05ba304c94986d51a65304e30586030d1528e60138021017d14b60c28021101e14b48d648999ace30a4296c5550a591f7e0b7899a830b1f7c0c28a39092a237a18bc317113128d62c1926e892b109400c84270042161c28b8494862f0c5c89a47df830a28d43ef8c1293971cbc76d47df9396200c2e486130692183c3d8930d0fbd272e8fd86cd02ce05b422485db12de25f427b84a10fe23654061894d12aa231c8d684d50aaa272a4cec1631339306e1d287fe982706140b6896a92af25c44ab4a35946a28e60b98184945b1cb42128a2d0e5e289c51bc101225928d60c288df82da25e20c2c6cd02ce109400c860b0c06008450a89a9030a1f9c46f8a0300fe1a2c27b867300ea3b1c75f8a351a8a284251ac51524fa345a24ac07b0929237e0c286cd142a35143f48a1121ba28620c2c9f711be17644d486cd142a0d2421285210c16180c09885c92296359c8908a030d16061440185810ce6345c82848df91be263a518c5831b15288e3978a0c9437320416e8d6e93ef286c50849af8226057a4b8c07300e226aa403c279017d20060b5899e8d9b201c4b889f7135e26044b788010d9a256a4d7c16f135d201e4d789f7100e05bc4b74807900e26bc6af86130692183c3d987b10ba24c340b7895492e326bc4b88a1a93ef26bc4b889f7143705bc4b449f7868a12ac0b389af09f2201c00c80211016276c4fb879500f61a2428c816f1302255c4b587eb00ea3b3a4fbc9af13b61cb43a589f702de16e44c0897512d61fac504c56d1c2527de2128019084e00842c586890bf127b61c78d5093b70e4c60949af900e184c1a4897114220d14014839113b6395415a89f1135e202c20c49af82ce183c013860b0042055c1e480a90daa1b9405f81b7135d276e4038d18935f3bec77f82ed1dd126560b58a10900f25c44ca84130692201c4c7499592e2104c46fc16312d122e60b1896e8967170428d842d0ade237c45c88cf09661eec295497192e21f7e0b487de92e305cc0b6834912f2201e2ec85210b9204c41608d668fbf05b44aa471f8212469c88d44cb884a10a42e884ca8d5317542e48137238d059e0b38a0902da25c2178c42d1d89061628a8d4a82cf059c51c85d3030a)) (q (ReplayFast.packedGroup 6 0x30745d7832d179530761928a651769304e31181d720b92ffe65c87f319c92fde03090ca8af315e4916856d0ae62bda5c8c227002928f66cd8f109473193c87d4a379d5a3abc3dd8ea886a340841a88ff8946b05fc0c0827e86a30d447de4a2f945e394241ac0550c9e08d441a4a2f945e3e3a365c6cb1f2d28c612082491f2528be0eb8f2c945b35940144305879e465a08ec629060a1aba07bc11d01ed067e11b819e9443120c89c49f58302148c29089f4941335a40e88dea93fb27f40e881cf1a5927f668a81dd1ae527d634c90e293d707144f549f386160a8a4f7c62d22210bae18182751b350a8e3328277036d067e329819e82f70bac1a582a302f527ae32793048083010493549e98c4606fc327867893cf117404149a1846e48ea4cbc9a1132e4b6466e495588ce25520fbc03b00ba07da4f2c2990029278e2478de093bf119c5e9449f8a9a127a4ebc1bd13a7194c978925f0dad27360c982e093431d9c4d049ad8042009c05d49a1932e1fbc3f48cde933f15bc5c8499d885a34324cbc7f30fe21fb4687499589fa3af24c9ccc3085a336a0d1c6530345263e22e91ae931b05d42969026931307a41afc36106bd261e3b090e092df118c2e243399e0e3ed47c683391ea9257e4b7895e90bf16ec2bb885f1171261639791b892df00a421384290a1e139436886032156462c0f389e513ce277c3aa87e90f4222e42b8872f0b7e25244a5867f088a239c29587c70ee61a9c336885121f2274a4afc9e302de257a161c2c32221201e04584df00c6201a4b5c567268d2556019931889c316fc27045c580721712101c7fd040518ae31593a2877b16f41de495386fe4db240dc627103524f64d08fce8c5f16e450444378c5e10da072c27701c9236e25293748e6318ac39848b98fd2456244cc27117ed1f7e21487de812b169c04a4379844a0de204bc09723091a8e04b86a290a335dc014484b851a179a424cbff2565210e084906e902715c440944e18ae21382400c5211acd1f7e96780288bef1d8c2fb47758b8e44f2150c3ab054112b608084ac886f00e421b4765a1024e7a20ec65f083a07e2399c3ef21e51aa62e885cd11551716317924f02e916d602e92cc8a7b0f4c0ab83da8a6f011c16c84c724ca46ba13cc279257114b6314905c8a3b08bc04480c4892b241c48590c1215a0314001911088c33d340e58f2a8473070c0e08238889718ac399426784ce112c84781db03b2395a225c2671c9e3dbc0ee8f8684cf099c22581c3038a3a5a225c2671cde072c7e84267838207240e38e78842f099c10b92fb038207247a2426784ce314c0e681d51ef1099e7958f2903b63cca10bc1b9037e2732102c629256107a613992d482cf2dec5c1872f1701053e5b18b5d0e5e2d82057c2310d260d3c0f4408588c2290a014c0af005202146af40bd818628a2042c029029e099c3b380850c26182c10286031ada1d442e485c50eca17546f98587247a059c00c8027004201f405e84ab09ea028434581b50b6a0a6440082d1121102f60149369117102be1028029029e099c3b381670c26009c3018021015e085c50c8a111ada1d44506872f0fd2030c05e8a07014e145478a849509ee280a210c6c721110e262e387ab071644f2102c02902d208140148843132908161028084842f05a40144085805202140b18964815f05ac014c085042e00a405789fb0b9204c42ec85211ace0e242aa91208713021410b85210052176409880af13f617246b38803005204c404280af042e27ec2e485210bb2359c1338965071227d419987f1261a1e7c83183a31b26252c473857f0eaa1dd4396839f0032009c91187d0871300a404280af042e27ec2e481310bb214840108898842f02bc01485d904ce0e244bc8d4f148614b472a8b8713e215543ab832d1b1628ec10b80ed06f71fa48ff4217815e0e2413380290bb2353c2968b870aaa362c51d8e5513e20dfc1e183dd148625e44a9808502ce108491e925d15fa28a414e87e90e5e0cb42bf8da90da61e842df851b0eae44d4270892d125e10bc1bd84450896085c28e90a68a5b0e2405780290bb2353c521826712f215fc3b38a11267a0ccc29689f10eae14dc29e8a3b0a87307489a453d8bb2353c52184250b9a14f439690648a6f25e44f8875714220ccc3b3933d148603b48ff8101147514d6038828b1d0114b61a98028871300a41a9838888bf1cbc6d443898712099c01485350aaa04f42a191ed0ece10943098603004246b424a8d8b0fce203c5018751141a25a450c89e91a2e3784397845f1d850e2613383890ece222a1c4c2670052059c29a8555071246b438690a0871335b48f6813d0a86006401385c90bca145c0508d970fe2468c1c480ed07d20e8c1e7852d02da25848fb89748a6b00a401380211baa02fc6c6452d930228f44f989e70eaa288428d81090daa112446d894b1f8902be01489eb010a02bc3ef437b8eae042446c43578a6a0b7429b40af8786495c1a980af004e008405f8267052e0064010807d0ece182c301837b082a06d4345929112120ae41c190de815f05bc057896b04ce17641ab89750e5e353c4c040af946225ac1e180af0bb2099c0b380191caa0dfc6a7816f130225d44b085bb0eae14b44b784f312560afc0768321247a10542a7926c8a5b17646a7898124ba03b427c892a86af) (q (ReplayFast.packedGroup 6 0x2b6a853cac500ea29a263acc7514a601d4523507994aa13f45294c7580e231d2839d073014a4bba839cb5b01522caa832c0831f0e3aba7e8ca65068e40321f0cc4b0b92452c93e9095233640ac7e8907907c13f4693e919b205605a40b69064965b03340698f111bc63aba1edc1c5112d048e5968fd10246104c0a3902107b64714853412382463f4614b8b1c8247104c0a3902107b60d0c8e2841f0246296a596d0ab0b9229fc9058b2d20e60a5c7e8507381823c440b19072965b29fc8d68581233640ac2b585c90bd2482c6da8dd50f4a2cb414b8fe3083e106c19083a30106447c757932d03ba2c12596d02b20ca030478880cd1fc6048c3858083204240f499683b1165942ae855829711bb3f8c06c80cd01a640d47888eaf00b2022c46e50aba0de42aa857d24508d942ae0a38b8116664084586828b1fc6102c806833514b542a60398bd0a14f4b0c0418eaf02c6423e03a8ad8a0e741f483941238816020c80681231d5d42065868b4116664cec89d507b819a02949bc8fe2a0f3058c83a4db596e236d45be4dd59baa2d3a83acac701862b3a839ca9701862a7a20cc34308311b2e115822f04621b2a837d06f0186485a837c16315c5419652a8a59085a294a828cb6b085a2dfa7f8c163158d3f4e0668f109fa3020c7e7cfe301a63aba414c85510510f861f08b589f8b070c79b4f9f876e46327c3c07300e22f027c1c0731d8d3de64a5888512613d9e1d883b719050e5e1cb88051aa1376e36a84f50152376a7a6c50f03cd0aa614c82a88d97410c3658f1089e739c47ec84651fad0b0614a82c087170e2c3639072860b04f41824327864e4ada269c4f309a50c5e2df83169b23194c9b7444b806e112a4e6cd4f1b210e761ce89cc9e8b18749ac4a6587ba299242fc7f510bd2c962b88b2492d7156c4b54e6d83964c6a639c4271cd9304e0188c128f5b1eb4639481b8066206a46dc0472765168628688da812b168404a4265a66e0992799d21f26c90c5e3fb83168a67072c2994d258f563492798c17f27c519ee311867a9e5f092498b4f2980da3cc2790c4f124193c5e0c093889e2b0c9c1998a4c9dff1d8c77f4f138f5a464a77fc5630ec2458259ac4cf049e274a283d2e5166a02a45bb41718daa141c0b84efb855a422a635c6d518d53bb62eb8763250533ce2508cf29cdb180c3098e6c8727109c21483929dd344ac3ba4cf389e24532192c32519e53b3697187ed1a153b0e13686e499f71b5467d4ebf8df240d23ccc75f06821e62638cc71192a066c5ee4c93a53a2e42636cc6d1926066c5ec4bb389ce00a2192c325065e2eca0c7c75f0682063a4aec56f09e225724e6c74d13993ae61ff90008ebb1d743ad8a98964f0ea45934eb787520e9c6264e8b874e0e946414e6d8f2e10a48f180289cb30a3c1468ba69caf40b47aa81bf1f19384e14491ee9c0f15542b387929be71a242c58cd49bbf0ea41d28c549b4f1fb43f98c9e9893066c6d38aa71edd2c9e1ee83a718922c9a6ecc145063537565a4842d169505162b4814526b9228e451852e9b6b10b45b44da3889213c46d143e7a0420f9c8064cfd851a0a3c5d448f19dde23c47d24cfb8152094a679ccf3155d33e68df8ab899e70c8c53942ef9f9a3f541778f7099c704ec05a802a87131ecc1c4812a998f1b5427a8dd9117132b627b8cce99231fc46844c6b81524e7a5b6c1b91ea92b8622886e484fb07c42ec9157050609f42aa85670dbe4d02513c5ad0b5e0da2512c3fd040d1d969ca86d501521d924d5c7f30fde336226dc69f0cc61b921c9c4ed00510e3e1c789aa85831b24388415582aa33e40b78ae082ab05546ea880f198d05561c9815519fa136c66387e90581136e1c9815519fa1fdc2f68cfa8727377c5b6815519fa289c5128a7f19c6375466387a10b9246b472a9367241617a42aa8c91195a33cc2779063075e112463281568583104c67d415582aa377c5b6415585822b846f990dd19c6200c3aa85c709b636d499a8cad09de33cc2248393212231ac9ca86d5015205526f9c16d198d377e0b18ae085830b0467d4dd582da2b826dcc3a326b536d62e393989b6709d46124da9837e393a04bc09706bd0d5e8698356886f46cc21b4da59d5e3d7c0eb903c9b2f0b6c3e84d8d822605626c5c46d0fe2359a6bcd2dd159935de9718cd69ae72f343f58bc89ae31fcc3f88c7a9adf1fcc4d94d6797961fbc5e44d658c02486230fc61f0ed620d26afcfbb047a3baa6aec65f2411356e6ad8f4f1e9207647254d5b9ab63a7c0e68e809ab7074c7e94d4f884e10a427280288d43023c1bb86a10fa91dbe3b78b41075e2d426a6c551274d267e2de899e9a9706043cb8b949a7b381c55b4d178e2a196438c47978dc200a43cb41479a2e051c1d88b329a5b08d47b5463d8c6e18f49384d17828e2d4268ad1952105339634082da98f317f48624c7580e62c125cdc1370f564d52580cb0125d12e665d68b99075e2e6a5d6c3b1076e2eb2639c2af0e55319e63381d303b23d12633cfd1039e3d32632c0a921f9314e2df87a10fda0ccc3aa872f226644d2625cdb3189605bc0b18b5e989705b46d94a65975e29941978323156131162e983869887044c1e89196987704c487891771ba530be2ac907f124530ae28790aa985309cc02c84df183b024c05f4baf975e29a45328a74975f) (ReplayFast.packedGroup 6 0x1c64070d29b205612bc28085c480a3176c28c904100763f8c7af84cd00a249cc3e58f1080a34a6c378902b208605d4347884d11c63644017ce1d1f2d003e757827d008a00bc10d90c9207a0e3c0e581df21b642c486f8f97201a411481585fd11520ae4168842300662a547de8ff91e4e3c440bc808901c2298c028800e871f086c1c0407994723e5a017c27d1d5e02b47f1807903ba076481e900d0c6e0b4415c82d31e4e3fe482285ab005e0384815852901ea01d441b88af0e6101e67f18eaf0bb601e432b8fe31d5e0e3c22e87690f6f410481e861d1fc6011404580a104263ef434887b71f2e201c38847b78456193c33c88e503d50e3e7f187b71d5d01e67f18eaf2082195c7f18eaf0ed2176c757838f08ba236c8158033008a022c378904300f23e5c32f8c2507ce10a46ee802880f3014c4d08861105601e21f3c17d00c642f46ae438f8ed218dc022817d0116146437880a1099a410c34788231f2e197c0318d5d0d1636cc3c2838f068200ac1f389a89047268492f8d9084fb3abc056827d14651ede28c92710ed30324788465781ae40d213ec27d208118f6023854e84fb3d7c3148eaf04fa40d441182050c7a213442b88db008e238c49088e5207a153c7de876908ba195a3b4d0350bb6430c28c90450df2133483590430b761edc32492f520d219dc2ba82470ed24472411c70b1b49195e97a86f9208518f681590351d5e18a40ba885711ca18f203cc16f00f118f638586f9207a410c23392f484fb3d7c7578dfb1bfa13bc31e902b008e09f46d281bd03a64ebc24284751f2e40346f6865f12d624441848aa71e460a54411427d808e18a4757820510ae248427f854f04fa1aba31ecf5f0c523abc01891b510351086117822b1e2209e47cb441988c610ca208c03f22dd09f63488fbc83df18ec8bd41458f064d02056c27d0b9202b485280831d5e051420881ef1fc60e040e781dd1ebe431c81e41ef83de1c149e041ef882208a42e490a501063abc1a49041070210647cb825f04ba098412a8f1106ca410c7de80890d1e07bc4378921084242c4654902b143641144998529058a3c9a210cf5f1b4a18a438593af0d5e40d4257902a883306f40e58f5f219240f2208c2950841051613e85c9214a020c757841908223f8c0a283808823172485280831d5e0a6c99a8411018e3c420a2cdfb1bfa073c0e181d903ba3d7c7cb900d207a0adc32f8637060e0c24345858902891066056827d08321082225c5c9214a143c938863d2612345c34544219fc617248528b2c883308842e490a501061064107821b1d5e3d7c6d281bd03a63e5c80682b705f2226a20cc20f043641047de82990b9242940418eaf06923d7c102884d218207b40448f11212a17a4905844b01820d4c7e843e19d5e0284064808b1e210e0e7cb868f13a50c968558a5284fb10640568353083202b46fd832521220e0c13e8c1e87070f3c8108dfb04fa0e9c605427d852a0f3c90f8c7307060ab404e919504f90c9620c80ad064a0f0c4a985eb25f20a64832915d0576435c2cd926d0822022c6cc93e0864b0c946438c5f218a2f24788819b015241947cb8cd11a7634aa192c0ad1fa239647f1829b084239646fd8dfd20ca0c942c58aa71f2e3adc202889f10b20f8432b819b102e2fba32bc16d155d106620c80ac80af195c02b81a08d6727ac7cb441991ba106414b8c4a8833312c9bd86b3147a0efc20c906e947b4dec359907b1e22058c87146b38d660efc98546b3961a2d04840819b1d5e3e5c0638a3c8247332466b842d197d02b60918131015a46b49e085c9229615542c0850f029a418c610919b008645bc75786b304c628ca359c14d008645bc757926100c63e5c5198eaf20561c2c37c86b3207a410c7de932d0c4214ca519c0d31fc5112e75782990e16086c7c38da514d10a8e2788a32815b048c1518dbb054608a4091844b1fc602b474590211ba602e413d826f04ea410c7de90a91f2d374e788844b0f9703347f140ad88963f8c84881311992283c5088ca7190e0ebc88d80cd204225244a68f11088a231c05680b9016609ec6e98cd101b2034c66f8cf3206a3abc2e087cb197e1a9c2478710a1531a4c329828f01b2034c0f590351d5e239428c845d0906123c815903d0c424bd2225c297052a112c13190211d16307a225c295052e08a47888c1f1d163f441929021201a09747cb844b20cb43840418eaf1ecf01c4854444b8ece1174344903d0cf63d7c85882d305a20ae481590451e4e3fe438e844a983f2f2456680711d5e1b2e00988808bdf016401d92610a1a45ba151c1230d960a8c6ef85ef02da2b8c55f87a51ece307c8704f67814643cc7b38aea854717bc1518e551992329c1d887a5159a42d460f9064a16b028c66890f31ecf376c2a390fc983f143481a80d527363aba365c12322e60a8a2f7c2a31caa0f82151cf67216a3f8c20d81570d963ef41518c1f03d21c4482185ef21950a8e78882a3184142d67b38299216a366c7cb9379250a302a85acdfb1bfa3c4461092f90aaa055c5538f97048242d2151c111047a08d482182a31f2d43ce06a88c31d5d438e5578d9b227629ca870c08314e6423c75750cb846e3e5a862cc8718be366c89d8bc8a17b1e140154f6787a640846ef8f6718bd42d63598fbc87c3317c0b68a9c8247048c1f050aba482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c48542158c3a12ac9558c128283096c34f80ac8237001c379802e800f001c1bc8007001e3d7c10a903d02363e5c26184c7028240d481588ad08c6240c4f441418c4612ac26184c7206a40ac01c84188237410c10a903d0c923d7c3118007005e003c25581411f7a130c2639035205600e42318433114a22b447189031e5e19e4788811b1b4905060a08006842b001c37f802e828300bc12a85a48137072480682d10572026c793405788d214ca003d043208200bc00784ab00ae40f47a2890712164304859800702823abc01f827d1f2e08d410a820b0c82190c1c0904520560724111900d05a23c9a13ec03f115208d67de821f040320c47884141800e410c00784ab1e8a242c8598bf9205600bc10d90b0800f410c00784ab1e8a242c8568907218223ec0178f5f18263abc0038fbd043e3c4408d8f97037e002208dc25f00b249842828de2800f003c2558f45121642b47af8c131d5e050448388fb000e3e5c0df89e925e205d422e8f11205601648b840079ebe304c757802f04aa001c056c20f23ad015e01790c900ad026e7fc82230e3a477a02bd041208600bc00780571d5e3d7c31484ab01363ef40568f11043e21bc4909358815b18a46f1845d091240ac9ac8039103a10ca04dcf5f0c521a3c2558dfb1bfa083c04785d1119a08a412c82551e223e5c329934b206a4d64267910b120d015e7af8629208600bc02b8fbd01363e5c9c58053037a194c42381a0813700c431488c1053e3c4202bc02f041e015c7cb81bd0701015e047802f041e003c12a838104020adc0e9900d06060c0404d402f80ae0de401740579ebe3f8c056903d03a2015c81a802f001e12ac08d40ad805e1b9c05641f9899212f41bb835f0b4a00ec07088310509038631881810b4a01740fc8bcf01c102b6017837900ae40d40178fe3001e12ac7af80ad207a074408dc4c712de40aa056cf5f00ae40d47f180ad04f9038601d8377027e2122056cfe3208600bc7e7800f095602b47cb81b9098e03848158fbd0b8a117408d40e184320e02056c0571a9e00bc7e7800f1bf637f40fc817f0076022c6f1893f08fa12442b486b90ec2472a02bc0e1005f02b40178fcf001e410402b903c833b19043cb40578c3a3f8c25581071f2e071432780571f7a084c1c04107807e3172056cfcf005e02b411640578d2208ac8b481ea805f3f8c08390411fc63d7c3148fcf001e12ac01d84c1205600e402b903d03a214b42e2884d10ae117447d89211e8a1abc82186911f7a30a478889eb005d015e7af803920823f8c314866d03ee3e5c0dc852d0b8a10dc42688570ade23ec490935920861cd4277806d1bf2023c6148f11046a01549828057033a195423788b111b20bd4179902111323fe2070c4c3001d02b604f800e80f31204869400f815a003c07082210d9601e2070c37900f2038481a8fe300760e3c050808b04f90e3e03c80e1206a3d7c7f1803b043202647de838f207a0744208845d07c240ac21282d90c761aa42f984211f2d17ce0e8822b000110860bf805d026a040c0a640018c46193c4f488fd11fe23ec42781a100024172208c1d1275240ac23183e0871f08647de929b20560e3c3739042871f00ec6fd8dfd071e117423e849107c207340dc900d1f2e4cdc143856887c313fc2e2438f8076046c0dc802e8237489c42690c1043e378c78840e19ebe3f8c01d85db02361944070411b8bb60864070cfbd01c21bf481e862303a2046c22e848325ea40ac47f884f244d046e11886fd207a074428c93a9099a40ac83491bb244d01e603c903501aa3aba03cc70500f2011411283e11fc501e67578fe30cae3abc7f18f5f039e00c437e903d0c4601e422e905d0c46073c42b88e525ea0386375904280f33d7c3118eaf1fc6073c375904303de40ac99692f500a323fc4278174801f02b4007803b00a201e410d8013014101e68208f5f00f2038481e81bf23a23e5a070cf5f01c240d4314929b205600e4257811b08ba4df208dd29b205612bc01d854f1f7a1a446f186f31e221abc70d904281c300ec6fd8dfd0e1640f40ea81bf071d037e184856880f3410431480df206a038481e807908ba1c3c2da8f9713d223fc427818880f340f4820803b0a9e3ef4348870f1bc616d403c8f1081bf00ec2a78fbd0c521a44385903d01be1174241902b0df205d4821885711ca4bd206fc70b207a00ec2a78fbd0df2410c3248de300fe3c4402e90fb1f2d01460079041015a176c7f1805101be041c01d8dfb1bfa44547de811b207a07140ed838f9f2e403402e8383850e01fc23d848d2595046e348848f13c614646f1805d0de213347888f972086147444e8d9081bf176c06f803b222a3ef438c90351fc6410494d902b095e1c5421084f917421b845eb40df9fc6037c22e848f0f6e3f4a06fc03b222a3ef47f190410a3213342088f1101be147481e871110d61b74370885d267e1aca06fc22d13c61bc4109805d20864e2c1c140519fc6003c6fd8dfd1ebe01440e681d10372403481e8f9700ba07e499b830718223782028d0411ebe003c056805101be046a13ec0d11e21046e7f1810781b240d206fc45d0c5237e42778483091e40ac81e803902ea041c42988570ada344c419892111ca23ac47786790cfa239c2f9864b0c9a1ab446c892b226a046c06f80f080a341047af8051206a) (ReplayFast.packedGroup 6 0x4ed45d383dd0fea00245d4868906a9112e16987d0846f301c97e8c7c83d7011488a823701a639847548eab1d4e394400482430c3a1a4432481eb1242239448d87f70ced08de11b863705a60b4425687d1086f16ac219c0d31c6e0d647568ea30a522faa1f0c3e100e62f52210c2f917da1fe45f8429f97860a7c5e64237808a445411b842101a60022210c3ff051a3a3c8048f85200e187402984198fe24eaa11bc08b083e08da208c50d0052472a1f0c3bd0fd63d9a1dec7eb14e500267308eab1ca208ac148887710e621748608008875b1fac57b4237808a445405082370cda05f44d48bc30e2a236c14f8bcd0fa22fec44687a70e9e1cb43d48d6723962f1c2878bc1077a2f1214fc29f17961a2429c8bc1178e10b47518f8714d10a7e3fa8bc90a1e145c6b58bc517823c845e3423787fe3a3c80590091f0a3ebc34782370ca607ac3f6882312421ab4358862709ea400c17e9004828b05140078007053e0802064c2b9071e03241d6438f9e163c1476e8f0f1df20e0e3dd862a86b33aa43dd8eac867b069c85e4309a6a6318a14fc04501160284184804501161c440318c47067e0a7a184c41f053e0bd617a8ea703b2401a17ac1dd03b63a3a14fc65f184a0f9c01480b9005210a431b844b27c21a2c9b086cd1a3105160078007028a1c42100c0d30759051602290c7013205146a783e700623894068800a828b431c02280ab0c6e44540be865f0abe0a7c16987d105ea357415b819705060804445865f0f22051217cc7f70ff62fba100c29110e6430417c820102ae0d143458517258908065e680c904023c2a17ac65f12d60c241a08478853f431c04c865f008a0bd412d8db3053e0fbc80042f5a18e02640228637222a0ffc14f819707fe0a4443b888f11b6197c20f82f485f33984754851d1c490bd65e182f50ece1a2c53f8d6685eb2f2c19e86890a722f047c38bc705db10b4751429f8cbe36cc1f384171351096e77e8e8e832f357c118822f1e1900be75380c91e11003e0038b91001e00bc79e825b05da0a7c7b8928703763f6c7e681971fb24e6c179c0cf1ddd065e6d58dad013e065a176c02f05da3f6412d8fdd1fbe1a3c79e800f053e3dc49438fdb25363f5c177c039095e0472176c25b005e003c14f8f71250e4d2c7ed429fa3a2096e0178e71000e00bc5c88f3d001e06f47b881d71fb62f3c11a4197811e00ec12d85d1050e218c25d89e3091e017c02c8569050a1e0c1af8a24805f003c017829f05da3cb49438f57032e3b7c9a580d11ea9065e02c89e3032d0bb68e8802e853f003c0e881b9273647447718f8f269603447c6427d80ba00ec1c142559c4a034475241f783ee39040ee8f5683ef07440e78ea6805f07dc12a802f1c8109560fb800f039e0eb20fbc00f00a2001c5c8808f04d605dc9c380630366044c3038209079a419a028cb23039e06e4728400f8e2a003c0288e711fbe3cf412a8eef0e22236c0fb8fd705da3dc212ac00f00a239c402c803b1fba3f7c79e86290bea3f5c0ba885711ca45bc22e848f25ea3f6a0cbc0d91ea9014638a819700a203347864051800e003c0cb8eab172200ec7ad827d1f2645bc22e848f090640e4814805113d1067e8448996832f001c00a8197033e033476f419f801e065c12a8e40832f001c0078b91033e065c388423d8c92194c7c7419791b60a7c11e81971e16409c176d2f1224a05d20cbc23711b618a40cb8175019a3c1211ecf8b1dc605d411e884f10ea100c148429f91b607dc7518e2502ea08f442788750e660a4475083ff04d20be4747419f833e0a7a152c7db20350a7e0078ea904ab01644f18710833f001c0078b910e2209f40cf41978d1e215c427892110ea065a0cfc8db013a0a7c0ba819f10ae248412a429f9d46123c8b7419f8c521a3c0ba84b1109a215c42788fb124221d435687bb053e08dc0cf85f105210a7e728848f1bc509f65e7871084b7174446640f781ee3f62102c09f0029003e00780d309563cf47ee8fdf0d1e18a4955820484ab18a49ac421588ba11020bbc26b2391003e003800f01a63cf47ee8fdf1fb618a45d182050f76215c7f088e525ea117423389291fad04862578fd681ef032c777403181ae0324783400f8e2a001c00780d31fbe194c7ee868f11b63f5c2118f3d0c5200c40cc8177172203dc4c68ba303463f3442688530f760ba417682ef0bf620cc7f08fcb0e360b241ac8f1f056a048406e80f081ef236c0698f3d1fae3f747ef8031131a18a4211868f10a6215c4178ba31066248438d87b3042a18cc3c5875105aa149c07b8f1e832f1ab43f68290801f001c0cb800e846b031c7774223a256223210acfdd1fbe3f8434787bb0d5908063dd8f0e832f2e445e780d31ee100be0648ede801f031c0698eee800f001c01786ed001d046e2b4809b80760a1a007c007005e003c820811b207a187425581411f7a05e434882151ebe086c10090db216241148158423032e3abc2da8f970c9e026a0cbd0b12056072c0ef8bf91f2e403445280e505a20ae40cb8f271ff20d441524201842a3d7c10d804502823ef430e82231d5e16d47cb90b120561be481a8463108a0802111c2151ebe086c25582231f2e1be481a8e6d11fe229c5fc90b12055088e13c8f1101963afa10ac1411f7a1a4425582151d5e16d47cb81bf02823ef4348861d0d5e)) (q (ReplayFast.packedGroup 6 0x230c4a1436386c617721c7c5d927410d86017914906c10d8e16990b886c3001c007802f0de249cc00a822f045a01140be809905eb312c12dd0f1184108be3668a430fda08ba12ac213251508b611682550e321a245c8827304b509561168b9104e609b437882550a2e100c18f8d7284ab08b437091490a3108b65c8869f03024a749458137013a08b498487191a2e071c96b86850d121b9412a859b05ea00c476584e685eb30946f18051276a0a340698bc1179213ec752425584aa096e041803084ab02546128de3252e014412d422d97224a2c04e869f253a1bc412a822d0a1a162c37290b90bfa198433183630b2e16643548569050e4caa116c6f105ea1724939822c85eb095417a90950a310bd63788b910d3e4a743b385d724e2137428782f524ae312a17ac0e506be28246b48def1bd6351c6c386291069096e36689b484ab2e4434f825510f6143433086e484ab2e4434f82550a1e096c0a484031af2020c58a425b97221a7c12a84dd0bae1bc494e813704b60d841af849f0ab21e6a12dcb910d3e095428786dd0de21e540c081eb045e22ca12ac6e50a3216242ee422f8d9a2842017c02f040a001a116c083040107a612a8b90828720642f581e8805f00bc0a1800f000e096c37086df045e08b438c8201007e070c954828708b61464246800f083e106c16980e5078a0c7c16882f4863f033478481c51dc50bd6003887d07ce03342b48aab071d08b6117800f000e050c017825b02fa1bc431b84110f2e148c018803f25361244143822d08fa02ac2b487270e42001c20f82d1019a0e3a117c007001e050c017822f04b7096c38c82f5258e08040e182372606032217ac4df103239542f5841f083614f4930805905a60a2c40682d111c210ca12dc6590de2104453f82370516096c018933f258e03260648eeb04563b8a12dc637008a107c41882d305a212b421b422f84f6106a064c22f1a5900be0a1800f000e265c2e490a50106104438c850f0052096c17a80070106434c01782d305a2032217ac17d04f209ec022808b01420bd41a3893f03260ae418f87610f2d0bd617a81eb08f1096e0038997001e050c2e490a508221c64287800f0822001c4cb808321a6096c1ff802f068e0b4c16882b9071e45cc1eb907307de33f480c876b203d0ffe02280290b9205f413c808b103204c48d690f1029a154c83182d1058a0c6c1e9425b932e172409b84890182103c017c2f504b600bc1ff8771179512261a9834705ea100c23ccbcd0fd22f2a208c6590c6e1a2a155c1e90d3e21549d84143801e001c5c8808f02860aac34f85d50b9246b42a69335083612a4138934d06be355a155cb9102860aac2f5847908210aae04782aa88f32e440f88014882308dc14592c486c704dc16742ab972a0956138841a806300c412a4143932e050c1a385c9214a49f40418b910d3e0aac9ed8c790e32143c372827304010aae3c285c9214a49f48cd80830baa023c0c093c10de2143c322802905da0aac17280fd127e00ac882854d0aa2154c035831f012e07a2155c2a70556352a0a1c9970b92429493e80831722023c34f86d1053e1c640fb850f09520bb40a1872d18f21b9413881eb17862f1c5e08bcb1bae2f120a1c5c9011e0b9c170814301f2226488285530aaa127c18e83630e520ad21f3cdeb1b0e351c30f8df485db1a7c3328ec2853f1bc49e0410783be072473881071ee101e610986a0806f0b4401b82d30b563f5a019c93f0635003e007871109921c44176800f0e2a00cc7ee800708223f348a4841f00f1071e244847880f31c4438a8fdd008a431c5fd809904263e9434480831ce20eb403c8fd70c4e3f7c14f81c707ce3dc214fc29f0a521fcc5ec43e78a663bbc1f389710d9a25e2299c68f043e21bc03a892125c21ab43f68cbe8a530a7c766842d25c22f42208c8db08210bb600787110992003c388871500663f7400382ed0a5212042084529800e434c208cfd7006f0b4401b8f1e85db107c388800f0992003c38a8033000e10441688f1f089612f428b90d301063f5c64082d31ce224cc2948fe0806f189c01b82d305723f841768fca88231c4431b87151fba3f3420885170d16020c32f8e711ee2071c7ef8f710ca6014c8698fd70c4e011488a8fa50486068442d88e920d61fb43f48cc100e62b3a208c7110c6e1c547ee8fdf0d1e05f44cb87b30ba61f5486388db0f4e1ea41098fd7082214647d286270d16133483586470cbe241c7b888e304861b5a210c421179210845e687f51795088e4cb82230a5b351450887f1147d14762b185f88067001c10280328887013429c84428993027c86344bd932e001a25dc4ad11c105de049817689634b8465f44898fe61fb46804479999a1fac66443ad8b0a17341ab4355875a2bea17ec573163107ae1f78eb8806700cc38841c394fe020a0e0c2db12461e6c2a8866a806700cc9a58714828b0b748464033828a003c00381eb0066070475381c51ca107060ee81c31f1d00ce003800f028a07ac022803305fa1c52019c0331ca23a8c0e08e8f05a60b4415c81d986b23ab471b862b1d0900ce0e181d91f223e2c7c280330c4e0b4c16882b91f2a3c747c082ed8a521eec41041eb808a44540f58281032e2e8438a871111b6431c1768ba708f24d843f78ba885db145c6b58b9f06aa0bb45d244799756) (q (ReplayFast.packedGroup 6 0x1c2c4cb81c70d021a249d7836100f2102408384af1ea640a47d98243276a06f40418ea2820f05e43c58083024101e64cb8d4f02fe2a5415b933f03661d7c49f8069020e265c6f4819f0ad20c243c8878900f1088e7c68e5101963b8a05dcc1d017613942b28b86840f083c00a41a1841e0a6a0c6c18d1f263dac1248ee2833f40c47da824904863c1c4608f8c831b063451882431e1905e68188fb5200a3e349bf8178833b0a5400a418d9f76093c775417984864ed2090d0311f6a3a947aa9033048606f43dd8baa820f12bc78280cb1d4501e681883f51f6a3c1c7aa9033200a09243dd81d3175500de27f84f519d100be28084f719e9003e03c8037005e001c007829f0e3214540ce85c70faa0a7c38c850f00523f6c86e87ab0fa2041c320912b0cca1d1c8698fd71fb6112c0418fcd1ce2099c3b889de820f05e40c64079806e172484a803700f21c6428a8517005e3f6c7ee800f000e04840bc90d31fae49f40cf8fe105a63f343b8810717d22f6c2168bd2833f1dac3dd8207133a340a0bcc2291fba18745c88f3d04da09cc93e919b1ee23bbc7eb92870c9e015401c9373034104862e485150a1e145c7ee812121a63f5c0418e7108ce067c0bc82078ed61eec678419f8b020d5a0bccfe10fb231e437241219fba2e4479e869f24fa466c3728fd718f23f843b587bb033e0b5c6818cf11a1a25746834079801e0a7c01bc207000e003c017807902423f740ce86df0dc21b6c01b871900520c640038fe10f761e540228fdb0c3a00a43b38dab1b5a088c22e858b0a261e4c88a856312463e9432181790d223f5c24c842304fa3dc4327867511fa23fc2fd88a70e3a1cc47e582bb1e3d088e1b18fd705a20ae478f862b1f95081e03c8b1d000e003c0178079006e360c09087191fba081412a8fa50d2201147ed861d0ece081c22e858b063e143437285ff21be02641f385391a7623847b883c50c9e3bbc33a93a5122d081e0e3822f06c614641d68fd70dba1b6411683191d9a3f8421687bb03d34b846774037800e003c0178079024207a4017803683d300bc00786f11fb23f7403c800702421a241b18fd7095e360c26481c682432e440f4826d1ee209cc777805504e208a47ee8f3d0c521a7c3b3819d0dbe1b840148d97040e3f6c20d8120840f4a1c9d541218dc200a436f8271011e1a7c34286f10d1218647ec81210446027c1034223826e421415783688243071c9d7812083d32e44945809f013a0634844808f0d3e3f740ce82230bd607a47ed841f068634ec7b89287258907a632c86850de207a43ef8619056634ec7b88c710fd631b2111cb912516027c04e818d21123f7479e86290ece071c0f48fdb0e32088c7b892870c9e19dc47f884f02ea304c7eb8e710906020a111c66504f24cfc77780c71ce107a634286f10d123f642208120828706f47384079800e067400781430dbe1b6c3708029005e01e40f484171fba088c7ed871905e609ec7d24417a3221f4213dc61d04f63bbc20b82d3086e3f8220bcfcd082e1dc413b93011ee109ee022827904f63dc420b883105a639c47f081cb0ed64cca179c22904da084c9638f71216212ac2898fd7010625547384223800e003c0178079028607a401bcfdd006e001a0a1c007001e00bc03c82230285067e3b587bb18fe02a468341439fba3f6c30e81431b5636b41798fa5033e3bbc22d859f0fa2174c3ea87a70896190483f8fcd0ee24c046d88f7088b73bbc7d282371802091405286651a764cfc7ea8e551ce203947e6877103be2c3a0cfcfdb24e2067c20f846d05a61dac7f042f384aa050a111c02f001e001c03c81431fba00de20f84c90c6e00da0a1cfdd1722063479e928b211217ac04e809f046e088c7ed871902863bbc05284371fc20bcc28682ed263e4a1c7b842f38bd6430c7eb82f3010639c2179c1d708ce2c12111c5eb0de23f641798e0101aa39c203cc007033a003c03c86df044647cc4cb4079805e003c03c8006833f09e44618f71039639c203cc45b0e323f6c0cf8dab1b5a067429689970b3e1f442e9844b20fe19040228fcd2322437c32386650dba027c7b881c900f1116e0cf819d0cb218dc111419f833e063221bc76b0f76343c0b7835480f33f7430e9089031a146422e867911fe23a42e990890f663f7483580791f4908ae730822b1ca106760be8181172106365c8869f1925051639d818c805f003c003802f0ba61f543d387d1028a067421b4443888606e40e28f5688873cb40e88f8e833b05f40ce4437828a1b8401486df0ba61f5434d87d1172206048c841458fa2174c3ea869b2112324c2cf8144886735c439b440fa18e437c1a287490f2910267c684af1f15100e8168f8d204618849d543ff88121e6a017c007040a00ba1b1c64308850c7e2c58362845b12c42168d76805f00bc58e822c863305f445942b3877e24fc1598318845b00bc0078007045a0c7c38c8689000e4c240e3863722f60eb420183ef9aee12c427e91c086c337bc6f384af1bc90c7e007831f0de2001c017822d008a0d842c583ef0142006c85890df0c8214743c943ef8b1608b437080290db61b7c378817d11661e4c0c98922863f003c003802f045a0d8400a85170b16143412a86f1008a02641b186e50bfe14e445583c507ce34ec064831f27690f9e3af834110f50f16022817d264e) (ReplayFast.packedGroup 6 0x1062152c4cf0fe62f848ea8d2b17b213f45e8429f831a2f241328f8d1eaa40b402a86230fde4eaa132c4ff09f22f0c8e98bc4849b001c37f8705019e395a0fbcf93207206fc7ad4197832e23c207bc1f71e7a39c40eb8fda806300c407b8e70846b265c9c9811a84030804203417582ea3902100c2010469092e23392a117f105d60ba8ea280b7016c71740c981923002123c6890105091603a8cc2828701440a18f3c845b33243f78cca840b2e9c3f58baa83b3162c9c9849d15c101e606a8078837700ec70e419f9f1a3ed412190308237067c25840799cc208b4755400f849a0a9480381bb1ead001e0038205001e001c4f280788137026c81284691d45026e23184651d4d01e604d8007001e01e408d86f304360764130829f21b6265c1a0879483b3001c04d800f00f2046c007821b008a42c486d86f3000e21b44cb827d0f2a0b4415c807b03b1026e003800f13ca001c007809b00f1067678481bf1dbd05068168f5503ae3a9204dc11b0de6265c13e809b0b6a098469d834105e5026e08d827d132e1d9c0a086f30df2067411e82070076026c3ca8831271a0c241228623037e09947b58f911dc63e5404487bb20d6241c48590c111f207b498983491f020bfc1e9409b84fa081c01d8831047a265c3b381c7271a0c24123809b0c46062419c885709fa4eb204dc2a5037e1e343bf809b1b123e446c384090ad211dc494424786124e34111864f056e38941208e608237167c3e885d32576046a122c2451dc608fc7754245849609147b5411b93ca174c3ea869b0b5a1be4123829505ea091c04e87d10de6046c3a38d8b1062081a08dc247052a05042e990890b3e1bcc18c831b02360b5c1328bad135e2c02132cf031f1209047d8411b82821bcc103811b271a0c240df92811ed5046e3e887430faa1a6c2d185a90b3e257c1328c2f1b2e198c18f878d02350c7e9798082863742242cf83d31b1a0f5a18ccd8b0866081c9c68309013606fc7b58ee3048a3e240ac83d686133ce479682411dbd0a96152824c85eb199437292af0365091e2e987d50d361f4414d9329002e1b7c8c84079801e01e43e890db001e001c4f2824684ab21b40458d110142010c924424780f2003c00382470e1e005414a85d30faa1ea484487d11232027404c874704a90bce1798f571c82077c7a542f385e6074c0ea8ea685af2e743f98ba684cb27843f989ce84ab14b46c5843305ae05fc8e8826504a90bce80381d71d1d095621982f304aa40e47db82491e110bce0bf852d04b60f5a16bc2070bde0632123c00f000e01e400a82950ba61f543d387a90b5a42243e8859f23ca36bc3858d4f052a174c48c809d0132091c3a28ce50d121df43c5934905ae009491484e50aca0fb41e9815a85af13a40c682d6848f10cc0c6824707a62fdc0a682c905e60b3c18d42f39a9e158c4c384e500490b5e4e889d913ba35044ea42b38fa2167c16742a5839206fc7a5429f836206bc2fe801121bd06867668d7680f301e40078007043601142a7886d0142022c0d0829721be103c2fe81b3031a08da0d0c079001e43243878007132e011410d80a10122022c86490b1002606842a8856307fd076615281d9053e072c81b903b1e4a0e0c7fb429f9f223e5478e83831f01095612a81d71d5638941288ea084ab3d6c76f82511ea1081e1038a2e80f3001c007819d00f1081e15981bf0396390203cc00700f200520f4c3bd14ed067e3f681e880f3067c003800f00f21c3c14c8207207e40dc7ac8fb90c9209543b382b71d5217bc785829f04923e440df93b4856f188c0eb83e518250956210933903ae092475485ef1e15081e0078299033e001c12a8207053e063411e429f8132027414c817f07260bd213dc07500e24b84847424f9cc23aac1248e24847b0c243f687f318f908b61218e50840f01e438785ef0ece026404e8299045e09ec116824f08ba14342c5926100ca126413e8d33047a0f9c1e982b30c3a19d447f88e9040e0a7c412830f0b9a468a159cf571d4e06f47c7429f8f760d647ae81d72075093e5fb822f049e09f415281c7053e07a429c8178853f14e414f42a5a04a3a8c0e58f8a853f1fac3f68123096201d4751427d84fa0ef40b6816f179109f65f78173179908b612393b5045a1f6c699424784fa091c7c9823f1f7509f67d8901d04863e2213dc17f04cb366c03190bc84ab003c14c84bc849f45ec28c843f0c0a17346258ce3026203ec0a6424d9f1e3cb40ea8f84848f09341238f6a845b40647c481cb1d41081e34786ad123618a47ab41a189da26c428c419f801e081c0034179845a10b4766412182be312a083c66b08a202ee22a851880f31c2c03c903f205e3d6405d8fb90d26041c14c829710da38647c8824302423c2c26789d711a23aa2090c29910da0a5c81f8d1102ae0a92083cfb90d261c2c8178df11bde041c114829510da04847c881791e16133c59a89d703763aa4804803b00fe11f4248809b04ca15a20bcc26305490486385902f11823c2c4cb86890196378475441078e1640bc0838f9104864ce49da8689037a020c75441079182197c99f8f0b01963aa205dc0791eb21c2c817903f011e083c2a7886d00763aa4083829711ee02b419d86a31f221a3405d81bd166a3c2a083cea90e1640bc0d0825901963c2a03cc9e5033a0a6c103809d0132)))) (q (q (ReplayFast.packedGroup 6 0x311c07b8050810309ec01b8ea280ab26f489140538002002420f82eb0835013e3638254806f03840e340318136014a004c00123a2001c152800900621bfc991870506f20152004c04f054a0024000800700621bfc3828767006e16941bc822100aa081412780c910da06cc2fe80d680ab050406a80cf1c4900c602782a50012001c01885a50dfa065c0ba8204809f08043768006806f3c2475380cb2059002600091d1031a00244cb800702f20de4382804f031a002413e8141006e131c24b809b023500de0278009000e05e41bc8705031a000412e827d0282024417982210d9e21b430381b5060e0482004c00702f20de4382818d0002098402786c50012362c00b814109fa13d427f80371a5633443f88d04806f33b43f88cbe8013001c0bc86c50ba61adc35f800102fe0de4382818d04c20e4c12e804f0406015416c8669092e13ac0048141013600dc5ff4009892e001c362808101760674004909e831b0a5c0bc40df860e037a0bcc00123a208020bac37901ed03860bc811a809f001c070804f04ca265a027c00102ea017401d804e82eb001c37e86ff0061038600386e707261bf437f80010062038420e82828287147c16c40d78c0e1b3a064c4ab098e092c8148f0504923eca048c0070c76024404d8234812315442b1929e80ff13d427f8cd080df2b341968c8680a740b4004cea508ce408a000c007002a1b1c00486e70dda0de414d818d0d92024499180c9011608643758695000208140f48053273607641f0822a80a71bac3768dad1b563dc47ec8fa5047e13d427f84fd1faa26d45f08bd117ee1d7427183ea8003002400386e70dda0de414d80150d8e4c8c3b3818d0d86014c1ee86eb04521e5c3ad807f05b207a40a18001052221dc856817501ae01bc201400185363dc479e8fdb09e60002064c007002a089400480070dce1bb414d80150d8e4c8c3758057031a1d743618219019208143cb807f05b2050c100418d936e1fac4d94143810623442c5805f092502ee5e087f317a1014e003837900a501fe2c2873b0f25015e21384291765014e00380090dce1bb414d805184ca09f200bc22d0fe21fcc67f4009800e0de40288007002e002426187168013002400380170d8a1b2403f8053052e004c4334053800e005c362805100ad005e00b805100a60a6c9918b1d04f9014e00380090d32005c10886cf0e0a01440298c05010601fa02bc05704f901fe004800700a21a64103819f04f9014e0a19322802f001c03f8009000e1b1c047805100a60a6c00481811b16080c38b80070d8e4ca434c81810d7e248c363837705b2005c48082db0f1a19ac99580ba80a7001c0048699033e001c004805100a5015e0048007255a093402b4053830206341018767255a1c1436385a5011e0b641148257040e02040ce82231d4a014c201418d8d3206340cfc297015906363638d8b0287023c1034051800e0de4028409197ba1fac5ec4051800e014403fc07f001101e616d807880a30244028800700121bf46a781430432063400386ff26a21a6431886cf0d0227d437f86fd1a9e07e20c6c0070d32060431886fd1a9e0a7a048c051000e265c36386c50012023e047888080f344ac82f405180f202440288009000e1bf46a78d5902871a2400386fd0c621a640c0827d0d8a080c15b8bc3061241645e391c11781024637f800680ff0ddc68e85a480f3001c37f80791ab2002203cc0070dfe01446c5404f8d1201fa004c009001f0de4003400980f2003c0278091002a001c36383dd040a032417a80d301b200242f7819e8123013c007807904fe08a40ab92c480f3003c027807905320a5c01d8091031a378c461808b21a101e6027800f000e1c1403c8091852e4e4200bc7950c721b1435b8017038101e603c819e801f003c14d8051048e013c0078051000e050c04882f9046d050e01d88310501003e003804f0dfe1c14103800f03ee395c20580cf00761f6c4188f0281231b1435b86c70d7e050c9a880510536005c994886d0076174c09a807f24461a0c8e58091225638e20a1c6c70d8a1bfc3828297001e07dc72b840b019e1f6c12a8f02809f013c0a182ff05ad0c266c582b70d122f245e184fb17810b5e13e80070d8e0b5c42582f4853f174c14f42ff809e050c152823d05f30a2c17acf711f4a090c7ef42b79b16174c6b7829e8287050c13e82a584ca001a14fc68119ca453a0a1c04f000e0a6c37e81431fb22db47c6429b88863dc49438fda8287013c00a8281000e1b2413284ef05361c5a028c14300a23dc214dc9970d12378c0f7811b00a213ca132c6c70029013e003804f04c7088414d405585b6453a027c04f04c608a400386ff0e0a015413e86c51b161d9c040819d205a3e347aa862327564e6c0298ea4833b1b143f989b317b2080c27e84f517a22f8422793930b16010466a408197922f0c27f90170fb640c202ac0070dfe4e6c103404f831a013c02a4057833a3b8a02ac007047a1b1c14d404f831a0e4c00386ff0e0a0a5402a8d491dc6351c7758f0d1dbe3c1c7848623037e09943f989b300ae389401d87f104fa362c9d586c50d6e174c35f804f1246459404087cd0f2509961328bc880ab001c38286ff031a093414f82a51f2640e47ad903100aa188c33d93ab0a0213f417c86c517b10a960c682a51f1a3d5481680550c46) (ReplayFast.packedGroup 6 0x27c2098321101e452c99a841b07462c940078ae515b6141c4ae8aec87cf161c6f643e5876a392c0dc8e5c878b39c43de8e7e876b3a049978f48835f29d45928a7682170df408583c3243e492c92b81af013a0a820d7c345021639541e181af170e0f1440683e1013a180c30989b513e225e451f895f010a1d440cd828700e2396a085c3e502150d0e2b9852e82170d1408583a3068617341e28321075a058c1c943ad97022e0c5928b7a87272bdc57c8b2515e1042e1a2833f021508de57b8a5b01862b8a085c3430ba20f141d6810b078a0ed2085c3c506860df457e829d24da042c107841a82170c843f38a5b0ba2173411b83bb07d6042c64e8b2519310d0e1e28343077e027c91e8345075a0e4c1dac16316662e041f68b82875b4c8c1f3439394b603b419082371ba22be457b87e9075a0e4c64e4343867e0d0a11bcc7b046e4e021a1c343247a0d141da43ef850e38bc03d43b581da027c1e2837d0642374415d8365041e106c3f383e7241e0ed45998b8107db0e7c5a043b5a42e0e4e3aa80c323fe05521a1c3c5076a0d0c57c8a5b15ee1fa41c943b5878a0c841a28dd1153a2be452d8aaf15ee2bc41da8b2487d734040618d0e87cf42bc58643c5878a0f961e0837d03e249b45c982bb24790f161e283e502de26041f043e582de0f141a28e55064220341f0895f12ea25841db8b2512f90f8604e8b870aca156c2aa8b8d06fa0f0c90f8099071d0f1619f816f078a0f1e0b58a5e878b0d140b7832125320f140b58a46878b1fac1e28a5d075a2a7a1e2c7eb02d6292c6e883ad076e2c9452c43bd876e4c72085c10b0772249c3b643b3923e0edc43f918c875b042c7bc876c873f247c1db8885129643a21cdc7e9193d0e4e061809f15c50e46407841a870b18dc6d743838f56367201fc28b189100f601f803d05cd0dde3f7932086df0e8c076920286c70e8c9014339854a2e5c19c43618a024afa1acc78f12110d563f5835483670f240d94357830618140be86150ea20b821aac7ef19410cee2ed87ef06a90ce63ac83b7272d04f61e6813d045a0c1c4a282a723c10cbe11685ff03261b0c6ab4327852e4d8a18fc5bd08e101be933806e863708b46974319845a262a18bc22d11a500b6116802c84070cbc10140c98fd20322144c22d171d06661448198861318a424a4307845a226a180c56112d50bfe11691f285f300243ba42e5845a0b92171c22d05c50b9e11682e685c308b417041ef898e07ba17ac61718e50bce11684d085d708b442142df80123ba20bdc3df02f50b6e11682de85af0e1479942b7845a363a152c3b719f508e60548cc6834706f40d14199833208e2150c0b9005246520ffc7af03fd06be6cd81af0222455a000c7e7000105c63aa8170853f05bc53e429b876e2a8a13dc2ed0e2109a627c8cc484cb13fc0c241d9874a0762131c3af07622a3a130c16d157d08b6116839b07222fd40048a8884bf05bc0b98ad0845b05cc116425d8e9616143c9425797ea2a2212ac16d15f1093e28084ff197109360bc80c2849705b456d424780ea257211ac16d15cd06fe2b78a8c82370a3c8804009801217b408d418b837e39720bcc4a109e212ca0a0c50f2781046e1c881410236062a0a2c57d00e613f48a1411b870a05b41cf80090b9249f48528169047e08d41b7814502360e6c0bc423f8fe21fb457d4235801247ea0d4d30f035108be3aa876481af16fc06b422d87220502102c20515f508ae0b28ae484531f843f187a10f4a1d646424225904e253c6ca4223844600846f042239bc2196c008801f00b2096a108c28f06461012103c809159d067e0cf8b70840b297c0618ae68407244c1948c8883f32ad488d8aa483ef43c483141eba70a3bca0f4c26904d64be20ecc3b307622caa0e0cb0302c629a20dacff116b106a615081a88367494468a41a99b422cea0cfcb771b6a45020cecdc114b1065e0b68a4e831b1ba46a741418736179a004c39b00120504404818b82da0e6c545417582da2bea0a0c1450282452c3f3836f07360e140ba8515221e05b40bcc17903162a1c3ff8dcb07464d6c193418b82aa306c55c4179950e1d540bc8dcb1a7a13820bcc155062e2ae20bac1e701220e8c3ff814b82da2a1a0a2c39b025505061b78803070a026c0b4914b023604860f381010a2a052a08dc11b074a1ffc065411b949e314c5a740e182da297a06bc5c102a903560b68a56819705b452c40c98ae21cbc2df88a2817f244c5d740bba0ea294204dc16d1b7d02462e490630aaa1792040c5bf0f9101e62e490e50bc901560b68169148d014e0b6816914b9013e02784ea80a3330427e8cca809f13a42a8859b0bc9003e038807515b5002640785e6800f117434540018002003c004800704be098c0048007001e000412f8063009e1bb43828299152a366c2fe86070cd21b3c85d80c1017e044c1e3818a809f0024003800f0002097c362804e801f003c9cd8008801f0004004806300a6014470c82a5001e03dc13e4051802a001c0048053000209d41bc805100aa09f44cb80f70d12046c37e875f045e06a40bf86c91532071c0f784f300f20c043c587910102308c3954079932e07ac0a283ee80ab000402881a9000e014c0bf80790a5a015203cc00100a206a4003817f0d8a1b1c35b86bf265201e2028c00706f20004004805300c6)) (q (ReplayFast.packedGroup 6 0x55c610819b0516098a077c0710afe042419083dd18fa342c0cd828b02ce247c0008889110e0834432812503c60784077867105850926550839315ce172499a914b15de3e6456e41af875e1fbc0b38c3082f339545618c57081e0f04038828b196e10348a581c3195639d208cc00f1caa025c1ca8299013e02744068321023205e40d789a3134a2ed45d881b317322c920d7c7a3075e06bc84882f50366203c12489b2835f06bc1268ba917b605bc5f685c9266a452c5f18f9917a509361248b2517ce05545d285c9266a08e45ef424982de06be0d78a7082f3025c1ca8299001e395404e8119101a04c41908247049a05e412482a505361f9c17d82bd19390bee3f3839b057b17240e1807105160af214dce550536327440781c30a690a6e72a857f05350a960ab839118990a6e1d8927f164a19cc64c914b1919092604b83950532003c04f809d0232091c12681790f4620340988321075e09243f3841b02ae066c14d807105160bec67f8d0900021d6448f87bd1106221c442867f10ca21c44a5899f03c60a943f28ced0cda3414368923285f71f9c2e481c3057b0b3c1e2429b801e0a641ca8097013a0464123824d02f21fa412442639b363932124c3af1caa09240b38157072231ea124c3af1caa01c40b3815725f23cc44188e7307b6394a0bcce55101a0c841248e55101a04c419083af02f20e4c3f385c9220a106c167855502ae30840cd828b1b360df2126ce55101a05bc190833b02f209265588aad04c62c920bcc3af02f2059c54f424785320e5417a83c903664be40bf817d030228d4418883e82f30c840b38b251535059e0cd824905160af208cce55101a04c4190811902ce172440791050386053416790910836155407682d10a7a0e8c6108d9b02f22ef49018bb882f3067c038828b0789059e08c840b02de27ec4fc81b3073d046655e896312ca06cc14d40a78f4a059a007c00f082e029c00783f4814f003c14c8395012e0c8496285db0b924cd49b5880f26d249f420d83a3014e2c3c5928b0a814f029c08c816314e904660b18a6d14de29ac1268a70814f058c533400f868a003c903800f014e1d540bc87e706ee2e0c2e4933526d64da4882927d16f22dac63a8a5f16e615ac5bf8f1b20a2146c08c854a82f3025c5aa8a5f02f20cfc5a24179912e05bc3398b8326d62daa0b3c5b91da1029e00781670fce058c19d927b0b924cd49b5936924fa2bbc56e8ae715ea029c1234167801e058c0b583ea801f0cfc04f800f0fce1fa40b38b4314ba0ddc5b88b81245e01c43ac85c9266a4dac882927d16ee2da42b58b7d1b6a173a0b3c405013e003c3f387e902ce100c2e4933526d649f417d816315da2b6c0bc8af285f7058c572416782de0cea007c3950532027c19f840502ce003c5a18a5d16e248bc038875902de2e042e4933526d6203c88281c324fa2ddc5b4856b1a6a36d42a5400f82d6485c2e4933526d6203c93e800f02c62b948558af3037e2bb20b3c33f0f460c8420e842102ce17249b5880f220a49f420d856b07462c9488f867316c9059e11b8b4123f2225c39681670ce6040417d44218f4616ec0b783998aee2954526875509fe0e6220ec32102d6030c837880f24fa106c0aa83a31649106674080cd1c65101604b841d0fce108420c84050fce10642118b5100e24dac9b4927d16922d2c5a786730e5e4dda211c7e702c610665608abf0b924cd49b5936924fa2aec55b8cf9083110863fa9238883b0cfc04b9255083a10142bf816316a22ce403885c9266a4dac407936924fa070c08487571a6a2d345a48b4b1baa152a20ecac1149e2afc06193691571106655c84490ce611ac55e441788264b12207c16f1585102e0b78bba88132e0c0618d00880f101c0b7920e880f0f1c57c440582c62d4a201d21515ed0ffe39791f887d7027c10242bd881a0af21cfccb5157e320c1cf8c5487cb1d543bb43839ffe0d3c7e1429b87060a6c54843c1990a315c1db824887072c94560437d9efa1ef47b843698f7e3b52124c28b0336092215ec2bd1efd09267b989251a76366c7d38fe704923bc215ec9251a76366c7d48ff304923bda04bc097026e0e0c1e082bd077e103486a90890592349215ec09706fa1eac1e08137057a0da21e0c137012e1eac1be8c451202103410c836a876b0b44707419f87ca0ed49978fc4812f0df404b83c103e20d94936813721ed042e2b8845e812f042c04b8983170d025e085837d013e0fac04b819f07eb2984588419f8b9204dc0a680ed08260c840cf8163161e2bfc583837b04722c2c58485810b21067e52384130bb629d40cf8a6c87d70df42e48137029a102c10782bb1725025e085809707ea0fac4a08b7e87d7042c2e48097013e0df409b814d01da058c1f543f58216172404b809f06fa04dc0a680ed07d60c8419f857302c62d1459b80710212247c41c812487d7104c2ed820515ce2bec3f38a7f24fa2b7478d8af4812f042c04b83eb067e027c20985db1ba2055490087e901862cc41cf8b3e87d7025c085809f08260faa1f6c0c3152d0fae2ed8dd115e6055452c819f8fd2030a04bc33f07d615cc2df852706fa042c2e48137029a03b404f84130baa0c84168837b2426203c8a59335235a4f0420d800f0a9a13bc09280971076089c45d86a702c6067a1bdc75506f50fae1be810b0b92) (q (ReplayFast.packedGroup 6 0x21c428286d1256a092453c42339eda023a0a8c75511d623b44778859088a239c1198321226904f6047816f027a091c047413d82a2023c2b685b7002a04c443c812b14f6140409e85de82a3023c0b7823704a604c443c880b011e15b42db801514f614042ef88eb10b2446c53e815107860e0453c8f310779094e773808e848f05ac5244237a796023a119c7a121d247ac040413d91de239c6598380825705bc04740e382d6023e00a808f0256038c12382370e5e16fc09e80ed0eaa463c409413d84a6023c09e85e701c600242e4814d026229240398233046e117400a9369101e466c8aa82f11635094e047813d0bce4da412380150186058c5414247811e04f42f384131516023c09e85e708264f34129814b0a36023c09e85e7082627244e3824701c617240048015026221e49b3814d1516303460c80ed00861c7c88d84470892252407c8c390cfe49d409c90931869094e119808e848f023c09e85e701c6104c2bd857d151507fe92882a125f104f604785c9027a42549dc413d827a0ccc047812b046e314c1f18b24827b023c09e816912b604dc11b85c902560024524814d06de0b5a09ec08f025629f41d28371048d047e1ac819e811f095c0478c4104a6302c0ff80f3151204f460b801502c60ffc590880d0295023e1298c0b151204f460b80152236252c0b1883d164214e4047814b01da15cc08f42539512395470141ff93b607fc60b813d827a2a220ffc015121a2c8472a880d24922a24605857901da446c4a5883d023f047c1c0408f811e305c098908d01e608b492e886d186620340a585730a363954605801522361c7c4a484470cfe0ffc62081ff0e5a0c3c4cf8c2d0b161a24468849883ff0d14116925d05ce01148ba8c21101642fa09ece03011f270c4e2808f1816395409e408f97ea08b44e283c305ae48f492e926d258e023c1c082e907864be411689c505ae48f4936891d15fa0abc92e8c33014606540798dd1029604dc4e18015076601c45f9923f03fe096461b890912ba472c616419587860b5c924413d854e1e141168137002a21040c38113027a25141e688110bee0c140ff83650cce0e041358c27032a00ec0cf424d8b76387a124c2530701091e09587ff046f052c119c0e308ba04820a5c14b046630f44e089bf002a179c20980e3187e10d458f93671caa30545438c09231e225a119c16f150d083676981bd1f4508266bf8e1703ae34e20f1cf291eca205458b41d38f42134a0d9ca5d240629620d7c07b034b20c42e541578b52168c915912a828f0c2c170403fa2561af2007c03f001e0e5a01fc00f1126003c1ca82a9007d025e03892ea807f025c01f8e55242d049609b836a822b4e3c04e809901560cf418e40ab813a428a04bc097072a055a04bc03f1caa0e54007809f0156102414c84151d120e8c3b3816f012d02ae04f803f072a003c11987671caa02ac0d282991d12051c8748949129619fc47388b5046e058c5b38b6f130a13f45bd85cd02020c5c3968b89161902ae04f803f072a003c11987671caa04941d183bf0532107c0e981a5046e058c4cc8b3316de08e4055832f16ea14342278eff035e17340808911022a38220d7c7671dc20eb20d2c03f1caa027c1ca8125077e003c11985bb02d605bc52a8a4b04ca293a01fc00f112600fa0b3c3b71bb5047e0849382807f00fc1ca800f055100fe01f880d242e00fc406811e82af003c0b3411fa422047c910811f007e0e540078157034a2e0c0d783a3024906be874894b02020baa0d2c16302af055c08fc395001e047c0b3c7e71aa10496007853e823f05bc01f83c70b7605ac3d08dd1149e027c1cc403f801e00fc3f389ec807f00fc08f8c9d1a1e2bdc90b820918f60ecc5f6411f807e0e5409281b30412059c6418c9f19322abc0d7811f1649059e104839503660694196810902ce078c63e8cb720da252c442893117dd08261ca800f05264d8a0f1c32d02ce2c9463b83b317cd06ce00783c30a7d069604e800f06ae25e41f081b302ce0e4c1958a72824b00fc910800f007e055c092832d02c60eb45fe876e824b0cb409281630759055e04f8236807f15e40078357007e4b440ab816f013a027c558897d24622b940d983e109fe2a7c1db92591581055e90b803f834a05bc04f80a7013a003c1ab803f12c22aa40d983e109fe2a3c0c28aa2807f027c05380ab072a003c14c8327082a0f0c0ab803f14ce0994536403f8656066c145803f1ede155449d41a582de0f1c3aa8579072a003c14c81a50b761e8488e809f24a50786414820883a7109c2148029135a38420e1c28b1ce906be1d783b1189905e67b4901303a63b4a0b3c3b7075e3152092c3b707722cca08cc7550e5e481487440ef8b720afa053c5b90b6e0552007c395001e174c40286c70565025e57d8ac315f22b9c3aa87ef0aee029a007c345001e027c72a8097013a046407789b9177e26dc5db8bdd14ee06cc3d28bab02de2fbc2e4933522962f947cc8bd481df04640078e55012e0e5414c809f013a2034123832f115605e40778afb194231fc0b7891f1a1e22242e493352296209c6838c6b19e103be72a880d0eaa03bc5598c9b192a313c3d2857f0b7a0ec40928c9f0b924cd48a58c972226323a092c3551e6903be72a880d064206bc1d787a5049201c407785c9101e44140e1841b0aaa) (ReplayFast.packedGroup 6 0xbbe0aa84fd19790b3666684fd198509161018206837b1bbc2f44177998633344c98bcd048a2652085c10b01260ef41cf850f099a027c1ce8095059a05dc10785a5258e1c4c6ba93af0bb6015414781bd1cfa39dc73d8e3d1cea1a3c17741bd877e06f47bd8f7706ce3dd21dfcf431e8e0d9c7a0439d841e143c1cf810b0126172404f83bd1c024b1c0bb930724161bbc48480548557143c027410b821606ce2a8850f2141042e28784e70b36179428784e70b3644c427586d1073e424c15583bd0bb616040d9823f0216014a0d9c50f0b02139c2cd9131073e215415583bd21ae03b41d48169013605b40d9410b8666059459b810b166108fe5258a9f047e0fb2155c39f0a1e200c2f1839d0aa21b741c482aa877b143c03c8029016a00821dcc3a716490e7e28786e1073e013a1d7c0fd01f200aa1cdc785068d0d9e1cd836710350eb65e084fd17850e8628786fb27810e7e05b85c9073d008607c80fd00410e7e0c0809d04ae03e4010439d89d613a42a891dc873712bc232850286db022c031802a827f04fc1b643999356335a1cbc2cd0182129c9f0865a838b071458941cd839a39e21cacc8b0fd6321a141c1d901e5077663381dd03ae3cea081c103050509fe1ea827e8727196432f827e83bb077463343918aca418a1c7c2a104b5040e181828081d703ac01540ff81fe147c081825b00ca0bea158c2b100550e2e14d8158870319ac0fb437f845a491a1bec2d10572422a1bbc25b06df03e4150436b87a207fa00acb9b002902ae0558014822b045400a435fa4860052160c2c100290d661c5801485bf0b7c00a4355a6ae00521a2c39d00290a961528014867f41dc00a42938526005219ed1cd00290be617c801484af095c00a42138426005210dc21b0029088611080148433086400a409d813a0052105c20b0029083e107801483eb07d400a41f383e600520fdc1fb00290cee35d8014852b0a5400a43378d8600520c9c193002907c60f88014807f00fc00a4001845a0002197c3cb0b1d0cb6116814c865713d46ed854718c90c9e15382e0863b15442b285631bb1055e0a48936801f003c0ab403f801e00fa055c00f0155045600781148163003c0584317801e49d2182c00f067900ce007803285f7003c1c7425b801e096a17ac00f1dfd0b7e00782de85e3003c67142eb801e3392173c00f18750b5e00789228587003c62142bd801e465a159c00f06090aa60078986854b003c54c429f801e448a14dc00f21e10a660078f16852f003c16b4293801e300a146c00f2395099600786c084b3003c9b24103801e040a12bc00f1c110926007893e827f003c09f4247801e420a11bc00f225508ce00788b2826b003c09a4227801e4212111c00f210d07de00786188057003c015417982f207dc0ea81d71d3d07de46b8f4e836f0dd49a0418d801e07da0b3d08b054102f63638014814348dc00a40998f0e2042042c2270029015e04c8014805317240049246804f1d640b34021801e06048f3400f832a003c6b68246803304c4047400f8052021428793c1010a00a4007850f0319003e04280190052143c6a786f70dde00a4042850f1a9e1b843ef895f001e0a34301885121f2002412c82490bae10a4290860b00421724048813104460534400835306be06dc11382d114ca099c4ab8e6e8033006401380570141003e007805784660212007c00f04b2095c50c400f80ae003c1248a231429003e042800f017a08ce428813d8d92005205ec257140d003e007819504921fa450a400f810a0924014850f1a9e1b4405e800f101e28545068a0311720cdc4c2400f817a00a4042850f0956184c124860304b21d44212860f20a6415c257905b0d9e003c79f40bda296021612c8249005210a40ca8a45010a027c05e8a19142a2834503872f0c5e280c9f086d1027905461d490e8827b021442f84ff010902f60b98085810a027e04f8014810b092412c8195148a28ec51f80851422184c3018751017a28a417a895f051a054409e88110052109482984af085a415c2868a1c82a3092412c8195148a184c301875102a208dc7fa41518492204209ec24904b2065452286130c061d44408905a80af09640078019004e028401485d70a1204f42e880571a9e132c4d682330dd2054212cc029231600540078247848e27da05ec249147e02f44cd42578032009c00780a08493065412b8259049230ac0144263a6c2005212cc16f04af06544b48029185605cc4bc425388c63ad2124c16d1421091e0b988de846f1c143768d4e846700a4212842720e21bb47054195801e00520a8c1310bd620020a5c3a1002904f601485090dc2353a095c3fb000103ce0798b2907563142079c3bb07522d1a047c5cd045a373200ac08f02de023c0b58014819f15dc6b14015819e179c00a814b101a2922071c7ff07e62c9200ac0150bce033e0b9808e802b038c00a8e55019d0056047816b002a033e772808e802b033c00a80f3145a065200ac0cf027a23ac42c823306fe00547cf812b14f2264414b8151151504f6047816f002a023c68980cf027a04dc04784ff09f2256c4ac8a81150610e454240cf811e0a7c1198759011e15b42db8015075e496427c808f02de2a1404785b70ada1d6400a83af24b213fc0b7813d15062a0404785b70ada1d6400a83af24b2033c0b7911b129a))))) (q (q (q (ReplayFast.packedGroup 6 0x22f421685bd22fd02463d3829e805302443f88028819308dc3ea409182d205b404885c9214a020c096809f148e41e45298c7502363b3c37c850f1db2295c36a8295149502ce2e49095012204b402987ed0f6602442e490a5025a027c2ed80b3018604840978154816702cc3f687b301221724852812d013e176c0b68325047e29540a882391292035433f850f130a251c52c40b3812204b402981690eaa0244096809f016603240b68a4f14aa0e946e585c101fd0326048812d06e2065a059c091025a1724852809f03e205b40b2910f14b1024606580b303e205a401480c90166042c4048803004a024404f80d50bb608e40b6823e819302cc08588091006032c01280910fce027c8a581370b9200240a6804303fa05a45c28b3716f205c45b540b38bb61f9c048815b0186200c01280e1004a02cc0ad80c90122176c3f380c30272032c01283a702ea04048ed417586d22cfa064c15b019604dc2e48009213203220b2c3691e2a0ee452641398196009409c80250165056e404802500a504e61d18307164d032e01280ca81ff067410e40cb812220243f385db00a6030c05983a5032d02ce40185db0fce02444048053018603848a580b302420ccc1f987ff14b102ce048880310121f9c2ed80532296030c09080e1164a032a048c025013e02cc0aa8803101203fc5b88b7314aa0ccc59283a9074e0644048833d167903fe04f80b302aa200c40487e701fe04be1d585db025e0594102412f86622c9207fc09f101208aa059c939024102462ed823f02ca2cba014c0250b9242540294025804a172484a914b0052065412580b2805302440128019032a02cc8a5822f005203b4064d20301920f7c1bd4091804a006409688030fce065401480430b9242548a5809f19e2287c67382590eaa0e8c07c80ff05420c5c6348ddb19d500960128019025a200c0ca80b30b9242540ba802910061f9c04f809102da2bd207fc8030052010c2e4909500ae056a048c09102da25fa048c0ed04b20e8c11a85bd09fa04e42168dc4804b006409688030fce00a407685c9212a03fc2b780250e5e04a433f892f01220d5c19091bc812303b41b18258804b03fc00c812d032a02cc0148203025e0e8c04892f904b21bd43868a350049080e01480f90086172484a850f00f20c5c0b6897a825f015c01480f91006010c07685c9212a027c09780790146080a097c7e709de056c051812f19ee28ac22482a10f4243f4637415b9842096c089834706ad03fe02b815b040e00a402185c9212a027c5728af312f616040f380fb04b2096c07f87a10a1e0a841d1875315da444c54f4207832a05b4059415b825a1f9c0ca80b302da00a4098809f011e010c0aa897304b20a6c12d87550746028c873894d01f2231c1788cf315d104b60ca80b30262172404f927d220a482c2aa8c2102b6028c1d1812d040e055417e816d15d2089467988c7129a43a2112c09f02aa2bd4574838919e6089455e42fda4fa081c8a58195016608be0b68ad6840f04b40ca80b3040e04c42e491050aaa056c01480ed2296027c1b1822f02da2b4a117c1310b9244142aa815b074630842b5920b0052010c076914b0fe21d541178a1f19d6376c07c82a118d108be00480bd05f21f443cf872d1b02364a103c12d02621724882855502b60e8c01485e909de065405980ed040e04e421685bd119e235442c88bd096a164c3f88d92840f04c42e491050aaa056c1d1802901da480c3f881310b9244142aa815b0746308405185e909de482c0148043013e05b456f896d15ce112417c879f21fa0dbc54b412d813e452c2e49095032a02cc905927d0b9244142aa8c21014604b401480ed0496080e097816d15c904be09c88cf21de33cc0b68aec825b05b457940b38b9242548a580b3198204bc0968ce0825f027c6658803231649f45678cd305fa3362096c5c9212a02cc098812d011e3362096c5c9212a027c0598ccb0b82452c6608a1300a200a402180ed0a4e04e4216843f11aa22f4464805719a6096c287920b016a081c6f080731d7902ce01480ed0b92425405987b3025a149c901837b07460c841ab8258825b00a4021914b013e00640aa8a0b197a09641d190e9129a231c0968ccf0a1e01e404580b5075d04b60968cf301460432096c23900ae096c05182a119e63162059c13101661d54096808f19b504b68a58131013e200c890918b24fa15542b583bf159605546678cbd1842056c03984490942028c1d184d5017a0be446288cb118e1e7c45a882d129a11bc06d87e50cda384a059c5710a3600a4076914b0b92027c00480b31972330c50089ff0b7a200c890918b0bd2155465d84ef1842128405180bd07120be43e88ca30f3e1cb424591a9221a233c218842f21de46748d584d7025a04bc22686d3103e243c35640b38eaa02cc01480ed2296027c3f38803059a333450b85bd027210b412c83a3171502ce01480ed0b92027c90580b3198a3c6c5e240b382621724882855502b60e8c610808b0bd213bc01480ed013e080c6668a05071232941178c5b01660eba101c7550ae216f409c842d1b4622dc5c540bf817e29945d78203159d0efe6568cbc877b41f48c18a4a865f1d4417242b187964e3c19782b106c90e767c390a686d30f2c1834245975e299405f824486cf28dc1b383691db50d9e3de87c31dad) (ReplayFast.packedGroup 6 0xdb2212c1951b15108e0ca899685e706541794421832a2f2220fc195141d10760ca8966883706545ac4417832a332a20ac1951991104e0ca8cd288230654564440f832a2d6a206c19519a1102e0ca8aca880b065466b43ed832a33621ecc19519bd0f5e0ca8ce087ab065456343d3832a2b3a1d6c19515a10e860ca8acc872f06545524393832a29a21c0c19515690bd60ca8ca685d7065440842db832a0f5a168c19507a50b160ca8c62855f065462d42ad832a2e72155c19518bd0a0e0ca8a9285030654630427f832a2d82122c19516bd082e0ca8b5c83df06545a341bd832a2caa0d9c19516c505960ca8a50821f06541ea40d1832a3372059c195190d01e60ca8023009e143c03c87130dba1b6437080b302fa027c068844f0b0e454c24988e10c8607dc78982af07b20f7a068c19507d601e4011850f2262027c04180d1021e19cc98a80291995043e0ca850f013e0bc400580290759034628782f11cf238ac0688ec680f302cc2878295021e082c0ca8079026e0bca09fc8032301043e2d684e702ca47d2059c0b30a1e0aac37b85e88167008c027850f0e261b8404f8dc921a60fac2878079010602da011c50f2262372401186370d16104432e84ea8047143c0de850f0046013c04f8045258e43240458715004a0e5c9db85ad0b5e0654012817d0a1e44c46e483ed00461794196855305e60b4416283d705060bc401982451d21008e0ca863702fa143c2ea82950dc20e7c02282eb003a149401185a1051a34ac227858727c2389c17a85ad0166357413f4023873e1b8414a850f226205f401183ed0501008e0278295073e1b84287817d008a0bac38a8803226202e40f381950266008c00e863702fa1a2c6b2839b07260ebc08782db055a0f52027c3a1009d02de0ca83d70506094a027c50f009e4f02049c09309d102ce157813e809f06542028e0503de200c374870307d6143c1bc804f011602cc0d984e50b3616b42d78025065a0ebc03180b712120e0458083d704a50bd605582f50ad102ce0ca817f121226dc05989a6809f143c374804e880b143c01d84050dd2102c19b809f0a1e079c87c4405866e1012205c07d22de115c27544098eaa1cbc2df87a11af645b2202c50f128e027c87c8082863b0654014831c88071d3c69841cf832a073a1ffc07507d50bc60ca82f087fb125c1f5424b8c0a05f412543f58fce02f41ee43f3a33e0faa1f6c3fd1aca197c31b81f687d70fac01483ec822b0f4408a43eb832a0fcc1f5816f15890fce0ca802516ae058c562435f879e0f6c1e7813706be0ab404e805705310fb60b983eb832a32fc0b68ad8832302740c8412f8aae04ba1a3c195068d0e3e0ca81ad068d09a609b8dc2821b04341c741ab88b206ac33541bb837609a21f4c07506cd07060ca81c084d308646f1828081d704d40754223826e088a03fc19500fe13fc13441b78a4618240db890887c7065416680510e5e0bba116c59d0b620cb2049c093276d00c61168030810b08b40424205845a08120a6c22d02990d9e1168366827308b409c413f845a04fa048c22d0121028611680a0802b08b400a403f845a00fa1afc22d06bd03de11680f6840308b410043e1845a44a21efc22d144d0d46116835087bb08b42cf43db845a487a1e6c22d1bed0f2e11683e8824308b409043c9845a49b21e3c22d23c9088e1168222878b08b480a43c3845a3a8a1e0c22d1d410efe1168ea6877308b475243ab845a3c221b2c22d06c90ea61168e8e874b08b47f1439d91a24e6c00f825a824b08b40924247a4a205fc08d8246873311642b480670cd50e560638ef6871308dc40840c9a1a62384064891083ab15640ea43818b4a0bca1bdccdd02de2b3a18ecc630fd2318217ec22d05f9095611690ea839f097c12a8cde825708b40954199839e066479541c983920dea0eec1dd06390dee94a837b1b5238fa1bdc1d708c1054601d808b02a10dbe0ca8c4a86db35e43f687f315f10da66d383948193154c8d040098012171c06443638f5a07da1b0d1ab094216520dcc1b91ec1094e1298eb3208e119c825425384a63ac4234904884a7119412943578df62422199c8e10a22433a0dccf9b03723f92198c16f02e629a2197c0fb137507562ab8523070101fe03f8cc883934a540ea81c8864b3bb40fb431d9d2e367c71f43079bbe317c1d88ca6857b0c5c12d429985360af2086c29902190c167df8e6308ce3f02042c17d03020212058c0b10a8a00aa17ec8030fa10bc6014839c85d702c44e642e78aa6154472442bf8dc202e427542b18fee026a127c2330f290936260863c8497060c30a832e846b162c11a423f82da29ca11ac79321b208ca117c59b0d4908ae127879c844b1d542db87ef057d072e7b48f370396392a10ec36123d107260e481df1c75081e79d90b71edd0816090869f0d2a02120a6c1310ba609640a6420380ae027417341fd80ae096a0a8c0590055052e0a58150837f08b43eb419d935632441cc41978a3e027c470419180ae00aa0bac1df0fb905c6116808482cb1bdc274415b83ae35f2048c7d301221f420aac58b087505462e987fd017a1f443ea87430e721ea41758292827307c4158412f8aba0c72067c7ef019d04b63f5824c82331fa408c4121a53a021208dc17f06d903fe0c1872503ed03860bf830481ab034c0df40cb91aa)) (q (ReplayFast.packedGroup 6 0x49aa0acd05508ce413a0aac4c1115504ae0fa81cc8247058c0b6827f083606cc2078f21041502a62ed8097805202ea03ecffb1d0e119c7fe407795f20dc455f4063881605bc202403f807e034c0638ef4807f38c40668e7e802f034c1ca4001802e098c000401780021f9c00b85d306a9005e09580168067128436a93950152456a00bc1950066005a01bc295202100ce3f7841e802f00041fa85d3065a03b40ca87e7017a460404f80170f4e1ea4019828d07d6100c2128f1b033900ce3f38001017a34c41fa85d300ae46043d38063007e0a4c1b785d3065a0b240a682d10ec60cb4021829b006e0b3c019406380021f9c17f403782b20cb4031808b075d00060958423006e1a241f5827d00ea000403b83d90f7a19b43f3807d06d2063c0d09377035500de0e28097000201dc1ec87bf084601f41b4875f006e08f43f3836d02aa0fac0dd80730f2a1e6c2c281c70456048c8d28ec11d7a1c140dc8e74838f1f9c21181bb22d6025c03b82810a12128c8af92a3049d071603e836908460d04211807d06d21d7c3f3887b010506ee211807d06820da204bc07d06d2108c1a08037047a01dc206842300fa0da43af87e710f60fac10e8c6b119620b413e8037047a02a4145807501b501f613e8077006e08f4211800100fa06841b68573012e247c44183fb039e19fc04f81bb0f8214ac2158df3024506ee03b8037047a00041ec840d0f6a0ce20dcc28b04f906ae04f81c6812f01dc12f800080fb14e4211407782de0db201bc36d02de08fc3f38295006e01dc10c871080ef077401b821303ea0a0411f87e708460a54136827304e21b7c1278233068209f4703815f0ede06e40e285b2806f0a0411f87e708460a5412982a305ae0db403e823304fa1e4c2c580370dc2027c0e392f70a32025a01bc7e7047e0a0414a842304a60a8c03e827d06da0b5c11987930b160fac03b853903421c5c38882c109de071c8cd803704ca0de40dd8e7503a2390a03ec29504a61f9c11f86df0582071c14a871709de0a0430482930d4e108c15182d703560db400085390342027416c81910a4a1e140f883eb006e01f425c80730f7a39d41fc83d883e324142c5823507de4c920eec281047e1f9c211829503e20cf412081c7040e0fac2c582530546077416b86df035642e412e823511a20c3c99242a38c1a0cec149425383260cdc0b8424183e20a54160813d0db61b7c0b8819303b9081e12984230a72068412080010f7e081a140ca410fda107a120c23f0fce108c14a84ef0e321c5c19d813d066e1b7c37081dd0546071a11fc4230d120fac04f81c70cda14e40d0823f0002090427e826587d6000418f825f8f7a094e09583d8848313ec18f87bd04bd08fe211827d0d120ffa103c7bd0971077611982d706c5038604e805701c1073619d817082eb07740ba8c67039a391a0ccc199040d06c603a8054828f06c4181814683b3094c1fe40f383b203ca0f7c9b107d506267f484671fdd05de24c83ea8283144c1f5413f85a60ed209bc5890d6a02fa08cc55504924d0a085c331047e108206bc3bf018e0eaa009c01300760e74850836e80ab01540e04031892e00c41f540c983ce0cca062c16303dd02de1a382e0815b174c1ac40a5889e0faa049c58707d501e68bc83ea80c302741b540518f0a0642027c2410189008e011914b07d5008e22e80830046013c287809f0baa01e4085839f01261b6405683eb0b9230ac012806100a219cc1c983eb0cde19cc03980a509fa06d2052cb171d920ee40c4922510a61efc44a8ecf06e61bdc04ac349024101461f5805107a60a0413f8073014a0eec6948e291d6602544c4406180f230ac05683eb1e9a042c287809f00c2105c02883d307da01cc2168ec71cd63af2030c079073e009405683eb1e9a013c287809f01ae01844019089079a02da030c0d7185602b41f58f4d00f20e7c085850f013e176c0128061059a3e0c1d6406187d615ec06480731d8e0bbc27e841b00c20aba06bc0930a1e1bbc9e040c98fd202ea056cf4d0a1e027c22785872312451a049cc2b0b923d3403c839f0216013c287809f004a024c2d6813f015a142c38793af05e24f6c1b38176815b013c2e4850f00f20e7c01280930b5a04fc42a84a50b5e30ac7a6810b0046027c2ed87e70176452c2f2919b065a0fac2b580ad01da01cc389866d01920c8415d83df074605dc3d0911f02c609fa064c66d27b605dc016832701ae0bbc1f18051017e1d5489b40798a1e079c287809f00f2466c023844f07cd01e6011804f02e2050438486f7228e0fac011804f02e20a542878057004a4c1c05b85ad0b5e0bca011c5c9004501861dd8118804705f4027850f013e1754011807906f6086c38980250db202542718d111c02018470280c907d602dc09b819304c90dee14a909c80f3009403c4195832a0dea115c195045506d60ca81b4871306541c44369832a0da2183c195060d0cc60ca8330843b065410e4099832a02620cec19503390b360ca82cc817f065405f4177832a05da177c19505dd0e6e0ca839a884f06546ff41d9832a0762079c19501e5097e0ca825e80a3065402841a9832a06a20fcc19503f102ee0ca80ba806f065401b427d832a09f2037c19500dd005e0ca8016847b065411e4123832a048a0a7c195029d071e0ca81c6834306540d0436d832a) (q (ReplayFast.packedGroup 6 0x190c026836f02620404354832c806b29dc1b88392801b0b5c17540038012086c004800304423a62001c0691cbe002414a83a9001a3a7471f862d0f861a4483582cd120e242c1848003218242b40f6911706920d3474880351c9e072412186f31d3500d6170830b028e182418d400d801a01a472f400d815e3a6434880d91c7e18a401c800d10d621bc856892111e638d41ae8824801b047406c80af1d32079401a8853001a028c044804f25fe01440f68e4f1d2227cc1a4830b003a0b2418c4035815e3a6406c8e3f11e60122006c0d91c46022c39281830072011c71f83a91a463484419800d06920d341648e911c6a00d409285270a6203d406e82b5005601941864125808e18fc078c09f115500360578e9903da000c006889510660ea41b9816d01e2012208ec039015e3a6406c8e3f0c520ea4741834f03da000c8888853106622541b9816d266238d404f8824807302bc74c8e93007212bc74a8009023a1c3474f411d815e3a6406c8e3f0c520ea434881e5001200043df86ad052a1be40118907004a430406080508073036471f8e93007202bc74c86910239036610d8008815f08840044069841e0022024c2c91c6900261d48e6f009219b40578e9501b2021474c870700d23a7c00083f90f7e04e414083c700121cb43408023013e009409281278822058c2074125889204941c983d507a605948669109225d04962be816321fe09fc84d893507c903660578e950dfa0122057c0d91cdd01260248e6f01b23a52024c13506f204d40be8e971cde0ea468f8e99024a0a2c1478267009206ec04f80230ce602bc32082dd02921efc3dc87c51d3e20242f08413082e0cb422480cd024e0d820a4c1491012200c1eb41498e22199416f82c507ae0a3412740af87523a7414087c307ae20243ca40499cde0a3c74c83a900023a7c37a8e9b009235543248e990c3a0ea43d987c31d3a05243b3867511fa430405782c71d0502be1d480af0426397a0a4c00105d63a7a024ce991cde000474f86f51d361a3c324828b0c3a027c96d84cd0dae245447486ad1d320ea43e18e9d00920b1c1098e83015e397a09cc025084d049674b8135024a39bc74c861d075205f40008e9f0dea3a6c34781390426397c118809d258a14ec15682910f8621cc74e90c105ba0b1c0b38050827339bc1fb83a8826b05d40858125804a0152072c223018901a638381bb00023a7a028ce231cbe087c74d404582fe06b4028403180d215542a98551026a05fc02283790e26199413c821300ae039415c80310f9e049434d8729032607da018c3fd02921994018830b03b204941a685ad0d36031427381390dc9039609a83790e26084c02b82790cca01140bf815d04ee064c111825b05b501a60c983790e26199409a817f042601a43e7815d024a1ca434d8237044e1ec2034c713032e01a403383fd0292241404f82790cca00c40c4817f01c206842b48c0f0b4e049427380e50616350c11183f1018a0b6c1a7802506b10686189831102b9065e0bf81910f0a189209ac17f009a065c32186a9120a0de404f871311c2085433281011c1e1d040e881f704da41fc0348134824b0ff40a4803103b2049417a415d86ca0d2c062414983560682050c3c108ce0f12010c02101420a5c06280230002052405090630aca04c4080825902ba091c04287090c0a060c38686f7251248d4130424784b203f4123813102ba00040a4817d2736042c110835684c34e6c1a5414986a60962088c26106a102860509063022204c40ae829524c10286010809f20c6156c09885d904b205240be86110c2a0f6c04680a10f610086831811100424be2017c02f02ed09861aa826086970ff40ec8031069a0d2c0d58faa86b301fc6e342a3843a097c151435586aa0e0a1a9c18303020f6c062835106a60d561a6834b1f590d4e0c1818107b603141c1835082b3073411590ec805f000496d815909fa00ba17ec80905f906a605f83470352043c807433f896e1f1a048c5c7017a024417f8292867b0d4c06243398b3616b40df4333867e031217ec2950b1206ec10e87190e2e1a5436f82330f26353417e82d6866314040ac43278aaa1594132432189fa140420a42fd8c76099217ac34d01890b3631487c31a7e27ba130c365018b098417a82cd004a031203cc1bb00f10986166816f04c10bd60b682cc85e7087416042cd87020b34014838085e3119c0bb42ef813e0852166c17304c10b0612f80a504c90abe33693770439098613082f48547072c052826c853f1764015840104b500ce27a803280ef01dc1d0428d8c220a8a0aac04702a90a0605e82fc84fb11742c6427388ba10f2138c45d087d09b624d83ea84cb124c1f5425f8a1a0faa12ec48107d5090624183ea847f12141f5423d88f60faa11ac47507d508ae23983ea843b1a241f5420d8d060faa103c68707d507d624783ea83e311fc1f541dd891a0faa0e8c58307d5073e22983ea839b11441f541cb8b160faa0e3c4550dc505660ac8ece8317072c10681d7031507163f484088377145c1f541b989ea1aaa05dc237053e06fa041c16902c602ea009c0830906121c00940918c121cfc04841ab9cce118c2348e6483433f247e384651cd1062624b83eb034206ac0c48e768357118c2348e748343125c1f58fef1cf211947f5419d91c212ec49e418f897e) (ReplayFast.packedGroup 6 0x2457b8aaf0eae01bc1d08001004617342a18af08047040c006401582e60f52006c009013605cc0b581648013027c00085db004a17240069131012e027c2e4800d226200942ed8001010617240069131004a05b413f857f004600542e4800d2262009404985810011008e2e4800d0bc900560128023002a00a4207401582c6027c2e4800d2262009401185db0002295c56f80c315d90036014809f004a06d40128023024e005404f81bb001a22fc01284d9037a0a540b280730002202429c820b01aa10b47408a211fd900560dd800d117e00940b2857d001216040399121036617048be835a801b231445a81bb0892009400681650afa01cc0a2921b22fa082a006c09f004a00040b191490151002604f841b041616f421680cb0a561cb4140814e80031f9c00085c900f2009401193c124fa17b40328009001a1c2c38282950182279c01f80d7002a019c050400d8012027400085c900ae1f9c03c927d00ca4414012800d009202f417c828107ba0bfc846808505920b3c11b82dd01f20ebc0348170809300043f385ed24fa172403c8025004600fe04f89e700aa048c029807507aa102c21683c2801b002400085c90fce01e401280230182279c100400980fa1f9c00085c900f24f0401289e700121bf41bc800d02ea0152006c00d0fce00049e0800906f21bf42e4807913ce01f42f68025068e0384063400d813e00042e480570046002434b82190fce4f0437580bd00f2279c03e927d220a15342f680250baa030402487bd007e4184391815701a5002603e809d0002172402b87e7220a153403c80250046175404280090cda003417c8281078e08b411b82c9075e0b7407c82d502e2013c034c9e70aaa1544658813700d602c413783cb0381003604f87e700024f0427785ed24fa0154024812307f601d43de83d5063e102a004c07d010a1f9c00085c900f2279c88285ed004a1c4403486db0dbe02440798171001201541f480488013279c2e4825301fe039416e82d3001a095c00480bf034e04da079c9e70046084c17680c792120152048c7e7010a024400040698fce1c4400085c900f2279c0128023023a031c17c8069045a0b74079407d8fce00042e4807924fa01949e0802500461c2c382820f052a279c063811d05f2019c00a8069045a0c141a782c900f9047604f800113ce03043f385ed24fa01243df81b11c5a048c1de40c78002008c01280c10fce0a0402487bf0f7a0d9c0638f1881a71f9c00085c900f2279c0118025018217b40698089001a388418e40538562014a08dc09f131d045e122809f0002045c20a411983960bca08bc0c301a104464f3807b039e0992087c1630489040e0988021065903161a481a8815b02b40624077869201da07bc35f018903d61a4830681e70d2410240f19df60312073c3490451037e1a481f881bb0acc06240d9870e0312069d1db018903361a4889081930f2406240b7830e0312057c9450189022e15380c481130d2416d408786920b42026c3cf0189011e1a4810e80730dc41d24035817e000a006c07300ea00d2003c295008e004c0288089001a001c389808b007204ac0ba890902fe0b6410c85370cd2021c0fb81030e760cbc08d400d80a2001c389813d011222ac38b80bd03ce0baa003c08b00a2022401c812b000e0004023804d013e4a6c45582150a3e02bc006817f03ee02dc0648561060204646ad81f30df605c2064c51f120a054a05bc2a90e4e1c8405b400d846a08fc00080390256354c0cf86fb010a05c40fb838903e603242b4800d0e424a3c0df40c9849202fc1a380b18332000a057c04700a2022404f82150419013604f804700a2022410a821c800f011c028808905de001c01c8051009a0bf2003c09f000e0144044820d008e0852003c0510112001c11f8047015e1792026c181010a013437d8946815f13142e188aa8117015400c80510112011c07840898c7618d43894069a1120312033d08905b501460258051037500561d1801501e5012e025810a809b0b640b8404b8002014412e8241007202bc025803900a207c4120822b04ba000414a808a8097014412e82410072032401c805103e20904115825d04be0dd40ba80df00960d1c29c815505b209ec129404b807201440f8824104560974025837502ea037c03483470f0e1e041728569036e039c15a806706be045a025c0b100960004028825d045609040f8803902822094044829502ea03dc0268101031d013614a817f02e209ac0f4803f009a052c070834681130224386817506ea01a4064c9fd1b6e35840eb8d1a8163014412e803900020904057c18b0e1a242204dca5b02d20e82045c70d011305e410480691c2a056c69b406981be2a9a028c0650b9a373c0448051013e4b6c01c805700d217fc30283370242011c370808f0b5e04cc058408980ca02244f385cd0136031438680510002022c37c82950072011c126805700d20444300861b02020d4c0c6832d04d203cc17482891ec641347ce81a31d75026e6e8806481170144386870b052a000401c80690bfa18fc0a389e70316042a044c63f00d3011c1774065808e027c13840518982011c13882150c7e36f2027c38d07ba078200bc01708310136203804d019a034c3e18e2c809b07ac3e180498136109a01cc09f0c86013410a80390376032401cc09f11c2)))) (q (q (ReplayFast.packedGroup 6 0x8400b400b817a02141a281f70ec601140174007813e001405e82550f521e9c2d48d310ba603640048263001a01cc4f380070e1a4b6c04280950016008c001400b813e002413185d3068e04fc055819304fa0c92003c09f001a279c039800900220c840028015017a09543d48d310ba603643d98ec90772002c58b80e905c20254314808706061c240249224800b027c05e82550f4e34c42e9801100120a54042801b017600141038707064200da002c09f017a34c4008800d0012001c37086f500fe004c00e8004802702f414a808504aa1e9c2e9801b0176004c01a4037806e0032003c0bd052a021412a87a70ba6006c05d8007006b064c322401b801a002400e80bd06720a5436f8d3100721c4c0208007010a005412a85a30b52174c06c8263006a077401d801b00f60b94109854880371b7c14a93450036017402c83990a920a143b1810d008d00d60e6817705ce0d1c01a4041813e00241318011001a4b6c0e380b9002d00e604f8011001a00241068707064200de03989e7000900be04f8009020e1c4a014c2ab082a0cac206402582de003200ac01504c60034011c16f003f0044006800908420cd406840158012003400a801d80e2042a00ac0150006060c131809d00ae4e6c008800d0012096c00bc16f022d005605e83e105764232008c16d001b00440118017013e00742e980bd002a15ac0088023001a00043aa802507aa16e427f927711d621640148283030a036405b872d017e03ba00ec02300a6027c00e8755002a15ac2aa8023001a00941ea84ff228a04b200ec0110046005e0b983d2802b027c0088023001a002400b801d014e15e400a88ed0cfe007c0768021074600bc05e85d3004a0f5420583d309fe14bc067872d01b100be00a88ef11ce002400885790cda008c00081730081007e00e809d002e19b40178037000200440048579002a23bc473804104960bac4758859001a04c400f829500862bec53a828f007203da021c7550ef2365405f80f1058501061d6840b07a61cbc8e14037a12e0032014c0bd001a000414a8333004a0214014402f813a06bc006401d8032003200bc00d0262023c0068001002a23ac42c801d004a107400b8283066600a603080de802f027c011802507aa13fc00883d3081600742e9809d002a23ac87780a7002e00040c281b901b21044396874d0c5e22ac160401d80460074014806d02e6027c00a88f5105a23ac42c801100460f541d683d3050613fc45c90e904a208ec06d4029803a007e0118173013e004400482eb002a23bc47388ed088a19fc47588590af2008c053800107aa0eb41c9840b07a60a0c27f87a1195e1cbc3aa812921d202040c28397044a1dcc0bd808b03be3a3200ac09f001200442bc8023014e00042ef84ff0029007604f801100120bac2bc8023014e005c0068001052a00dc38c871100861b442ef88eb10b2007c00e804b072200ba00ec01100120bac14a87110da2021401d801c803f0e8c1e880e700990076006813100020a1c03d801b003a0a6406e82c30746039a00bc09f0046004405e8017009e000435380a7001215e427785df11da11140b983ad08160f4c3d092c0802f005c3a985630ace02f4011801f04ca14046c28028803f027c0118011001202f417580170ac6007c00681310081007e29b8050802f027404f83370676008c0088009017a0bac00f801700a2050c00681310bb249ac08d86a90d3a09b4052808d0442056406680f680a3000419883fc802f007c0088009017a0bac000804f05b2014400b80fd01f2003402b829f004a107200bc0010022002405e82eb003e013c16c801700a3155c69b8e0d05e2385200bc0bd009e00441bc82b704961c1400f800905d6000400b800d00221764200839b0321013e08080511a4d007e01d804f0dd600342ec833b066e01ec00f805480b7015c17d85250321015603d8c5d03aa016a027c09f001a04c40278041811e0102027c2210012004405e82eb0e2e1b446c280bd0d4e0044011800902e6065403181c50759004602788d1009e003400881a4809f098c012841d001a015c04e8055072e36ec141804f08221e1415e4055813e015c00681310046098c0298025083a02741c580a3031a0e8c1ea84ff00021d648c6812d129a15042ba88c7054646ac208405382e60eb2027c09f004600040b986d507aa074c1d640498002062c38681e28087027c27f84f915bd00fe10e83fc805300348a28023004a0eb4205856d025900960b98023801229cc01480010012008c1318af907420094557881712a222841d3800d042201dc07b4029813e0004004802304c62be41d08ae3004a2abc40b894b110a25dc0068a9d004e2bac53983a703360c8c49882f7020a308409d809d053a02d41d780ea804b0034098934f013e0024011826315f200343d08ae312ee00041d183d1153a0cac57581130f0a308404e83168047027c011800915ee2b8c1d08977001a04c4000935b1b760cf41d18a9d0f4a0cac5758203011e2be40718af0804700244bb800d0262008c57c85d3004a0cb402b814d00860ddc0434025813e0024557802315f22bdc3ab806f15c600340008333015a2a74396802715d6027c2e9800915c625dc006813100020cb402b80ed00860af478080fb15e1008e0048af700de0034098802307462c940478af08047) (ReplayFast.packedGroup 5 0x1e1400d8015082a1cb420282af0e7a1d2420f88ab003207bc01f81cd039e1bd438081f7005607ec117401b801a00440048131021d005604f801100121054002872d080a002c006842100e20abc3a48905083e000404e88ab002a34dc7628013085a41fc0f781cd0465005604f801100121054002872d001600342108071055e098c20f809900060ca40598785002a006604f800d00e20014396801100120c8421693771d7a076c3868e74802b07bc0e781908027027c0088009082a0014396800b001a108403882af0e7a1d2420f80011d8a3b6421682a303de10340e686d5054a0a4c155400b802200240058405001f006408b400b8022002408b80d1000a1cb400680010016003c059806f021239148fc892d066621a415589310841003e04f80110012045c068800d082a00043aa800b013a149c002874d115615fc20f872d016e018407a87a51b26005c4a4894b0cfe239c4cf877304be19b41fe400b803e0044004811707b2001c0688db91649001e004801101a200340008117000a1cb4059806f23f22c941db8012800b003c00d81130262009400880090016101400283d9002a279c00380d1003e2c941d1939b02c1005600680250022002421080710016101400283d90002005406882eb1395005604f801b001e0034012801100121084038800b080a10541a080070ebe0c842168015022a00b4155804b0e1a070a00dc00d004a0044004810e802b027c0088009004a002c2028415085a00342108071000a0f640008367066e09cc762401381ee0aaa007c02500220024006841f02c6027412281fd001a00940088009084201c40598329013a058c12281af0006003c20f800100260a54150837d03fe09d408f40138012009400880b3001a108400283d900020ecc155400f804a00440048421001a02cc1948071022e0d1c001803d035d002e08085cd0022002401289bb06fe045a003c1cb043a1e62002c00d017a174c1f080d904aa34c419c879f002a0014003800b001e1bdc00d801307460fcc0b780168027002413180110026003200dc0bd224d003e04f87a90f4e098c05e8085012a067400d801d001e021c01183fd004200ec02f807a8047081c10681f68043027c0088009064e0ff401d807b00b238440af807f0189003e097800e803b0e148e88030801f0c5435a808904ca044c103800e803702f43d480950ba60b2a00bc09f0022002400080288017001405e82550f521e9c69885d301b2098c38687070dea021404a800b068e0e6c0c9819103ee0e3c3b1802e801702f400282550f52174c06c8d310e1a1bd438380150f4e00241318011001a0b8c00580870027)) (q (ReplayFast.packedGroup 4 0x2420f829b000e0014396800d0002233c33f8859125e39140598785062e057c56a80ae800f0044004800d021e0044004840d00260f64098809d0006107c3d080070f0a0b0c0a882ab002e0ec40574007813e0024008801900061034009801d03ea077411e83d90036101404e800b0d4e107c20a8005000202cc00380270e921cf4155829505261e5c3bd809900b601742a484210426085a009c09f0022002420a8001002a03dc05b80130555007604f800500360c3c04e80190006004400483d9003a072c10e8110803b027c09880110012006c202809d081a107c20a80d1000e08e43c282c30555006e0088009000a003e3a5800e8033279c001400b80220024006810f013e00440048415081a128403f80050e5a0004005801507b217043d1833e802b027c0088009083e1054002872d001a000413180d10eaa47e401980b300c20aaa005c09f002200242068415000203dc155800b07b202dc009c0270165002e04f80110012103420a84a100fe001439680010b821e8419f4003801600143a5809f00220024202800b04c60f643d0841f082a0014396800d00021d2439e842100e20abc00d8015000602744558ec5002610b43cb82a303de005c26d83a301ea0322001c09d013e0024008800b08420034038800504c6026400183290166) (q (ReplayFast.packedGroup 2 0x400784048003004400480030002045a001c09f000a149c18780070006279c08c4001813e004400484150b7a00342b98007000a1cb400080d10016267c1a1825f014a03b415f82ab002624b442c8fa1013a015c00380110012107c07882bc8027002400880d1000a1cb4000801f2379002e04e80570022) (ReplayFast.packedGroup 0 0x1a05bc00280110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34793 : (runProg 6 (evenMask 217) (s34793,get4 s34793 0) p34793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h70 h76 h78 h84 h90 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3303,Z7733,(R u1 Z3 1)⟩,⟨Z1089,Z4555,Z1089,Z1089⟩,⟨(R u16 Z1644 16),(R Z5428 u22 22),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3572,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1197,(R (R Z4957 u22 22) u76 76),Z1197,Z1197⟩,⟨Z1875,Z5653,Z1875,Z1875⟩,⟨(R u120 Z2659 120),Z6828,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3795,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1388,(R Z5197 u84 84),Z1388,Z1388⟩,⟨(R u8 Z2067 8),Z5830,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2880 120),Z7136,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4116 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1549,Z5304,Z1549,Z1549⟩,⟨(R u107 Z2269 107),Z6352,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3085,Z7513,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,Z7775,(R u65 Z27 65)⟩,⟨(R u70 Z1137 70),Z4616,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1678,(R Z5466 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2525 49),Z6735,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3619,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1276 u26 26),(R Z4977 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 Z1892 45),Z5705,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z6848,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z579,Z3843,Z579,Z579⟩,⟨Z1413,(R Z5217 u22 22),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5990,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z7248,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z959,(R (R Z4254 u22 22) u84 84),Z959,Z959⟩,⟨(R u78 Z1565 78),(R Z5332 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7558,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,Z7793,(R u65 Z65 65)⟩,⟨Z1160,Z4702,Z1160,Z1160⟩,⟨Z1780,(R Z5500 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2557 113),Z6784,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3680,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1339 90),(R Z5009 u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u70 Z1982 70),Z5758,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2772 120),Z6865,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u109 Z664 109),Z3876,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1443 90),Z5253,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2212 43),Z6124,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),Z7427,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z994,(R Z4348 u22 22),Z994,Z994⟩,⟨Z1600,(R Z5373 u84 84),Z1600,Z1600⟩,⟨(R u45 Z2337 45),Z6492,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3174,Z7607,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R (R (R Z4937 u22 22) u76 76) u84 84),Z1181,Z1181⟩,⟨Z1843,Z5548,Z1843,Z1843⟩,⟨(R u113 Z2612 113),Z6809,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1355 90),(R Z5030 u76 76),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2038,Z5786,Z2038,Z2038⟩,⟨(R u120 Z2823 120),Z7083,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z776,(R Z4076 u76 76),Z776,Z776⟩,⟨Z1507,Z5274,Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z6302,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z7463,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1010,Z4402,Z1010,Z1010⟩,⟨Z1627,(R Z5398 u84 84),Z1627,Z1627⟩,⟨Z2475,Z6568,Z2475,Z2475⟩,⟨(R u63 (R Z3235 u47 47) 63),Z7658,(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u120 Z3307 120),Z7737,(R u1 Z8 1)⟩,⟨Z1094,Z4564,Z1094,Z1094⟩,⟨Z1653,(R Z5448 u22 22),Z1653,Z1653⟩,⟨(R u113 Z2512 113),Z6624,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,(R (R Z4961 u22 22) u76 76),Z1201,Z1201⟩,⟨Z1879,Z5669,Z1879,Z1879⟩,⟨(R u120 Z2671 120),Z6833,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3811,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,(R Z5201 u84 84),Z1395,Z1395⟩,⟨(R u120 Z2078 120),Z5854,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2884 120),Z7140,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4206,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u78 Z1553 78),(R (R Z5315 u22 22) u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2274 107),Z6368,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3092,Z7531,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7779,(R u65 Z32 65)⟩,⟨Z1148,Z4632,Z1148,Z1148⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5471 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6742,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3635,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1283 90),(R Z4994 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1939,Z5714,Z1939,Z1939⟩,⟨Z2742,Z6852,Z2742,Z2742⟩⟩,⟨⟨(R u45 Z631 45),Z3849,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1421,Z5224,Z1421,Z1421⟩,⟨Z2175,Z6006,Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7399,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z980,(R Z4276 u84 84),Z980,Z980⟩,⟨(R u63 Z1581 63),(R Z5337 u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2323 109),Z6456,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),Z7577,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z7798,(R u65 Z69 65)⟩,⟨Z1164,(R (R Z4922 u22 22) u76 76),Z1164,Z1164⟩,⟨(R u43 Z1789 43),Z5522,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z6790,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3686,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1343 90),(R Z5014 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u70 Z1989 70),Z5763,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2776 120),Z6870,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3882,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1466,Z5259,Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6136,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),Z7433,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z998,(R Z4360 u22 22),Z998,Z998⟩,⟨Z1606,(R Z5377 u84 84),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6516,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3181,Z7618,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1185,(R (R Z4942 u76 76) u84 84),Z1185,Z1185⟩,⟨Z1856,Z5557,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3756,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R Z5036 u76 76),Z1360,Z1360⟩,⟨Z2046,Z5797,Z2046,Z2046⟩,⟨(R u120 Z2868 120),Z7092,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4084 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1515,Z5282,Z1515,Z1515⟩,⟨(R u107 Z2241 107),Z6314,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3054,Z7482,Z3054,Z3054⟩⟩,⟨⟨(R Z1064 u22 22),Z4476,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u16 Z1631 16),(R Z5405 u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2485 u80 80),Z6580,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u63 Z3265 63),Z7667,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3313 u127 127),Z7747,(R u65 Z19 65)⟩,⟨Z1125,Z4572,Z1125,Z1125⟩,⟨Z1666,(R Z5454 u22 22),Z1666,Z1666⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3598,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4968 u76 76),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1883,Z5681,Z1883,Z1883⟩,⟨(R u49 Z2688 49),Z6840,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3817,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1401,(R Z5206 u84 84),Z1401,Z1401⟩,⟨Z2086,Z5898,Z2086,Z2086⟩,⟨(R u120 Z2888 120),Z7144,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u90 Z926 90),Z4220,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5321 u22 22) u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2306 45),Z6392,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3098,Z7535,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,Z7784,(R u1 Z38 1)⟩,⟨Z1152,Z4652,Z1152,Z1152⟩,⟨Z1749,(R Z5479 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6746,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z342,Z3652,Z342,Z342⟩,⟨Z1292,(R Z4999 u76 76),Z1292,Z1292⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨(R (R Z2758 u22 22) u56 56),Z6856,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3860,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1431,Z5229,Z1431,Z1431⟩,⟨Z2195,Z6016,Z2195,Z2195⟩,⟨(R Z2968 u26 26),Z7405,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4292 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u63 Z1587 63),(R Z5357 u84 84),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2327 109),Z6466,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3153 u127 127),Z7597,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7826,(R u1 Z89 1)⟩,⟨Z1168,(R Z4927 u76 76),Z1168,Z1168⟩,⟨(R u107 Z1818 107),Z5532,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2587 49),Z6797,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3708,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1347 90),(R Z5019 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2015,Z5769,Z2015,Z2015⟩,⟨Z2787,Z6875,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z729 16),Z3886,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z6160,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,Z7453,Z2993,Z2993⟩⟩,⟨⟨Z1002,Z4386,Z1002,Z1002⟩,⟨Z1615,(R Z5385 u84 84),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6536,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3206,Z7647,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3540,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1189,(R (R Z4946 u76 76) u84 84),Z1189,Z1189⟩,⟨Z1863,Z5564,Z1863,Z1863⟩,⟨Z2643,Z6820,Z2643,Z2643⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3762,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1371,(R Z5042 u76 76),Z1371,Z1371⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,⟨(R u120 Z2872 120),Z7110,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4096 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1523,Z5289,Z1523,Z1523⟩,⟨(R u43 Z2245 43),Z6328,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3070,Z7503,Z3070,Z3070⟩⟩,⟨⟨Z1070,Z4496,Z1070,Z1070⟩,⟨Z1636,(R Z5415 u84 84),Z1636,Z1636⟩,⟨(R u49 Z2492 49),Z6588,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u63 Z3271 63),Z7680,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,Z7771,(R u65 Z23 65)⟩,⟨(R u70 Z1131 70),Z4584,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1674 u80 80),(R Z5461 u22 22),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3606,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u120 Z1242 120),(R Z4972 u76 76),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1887,Z5693,Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6844,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3825,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,(R Z5213 u22 22),Z1409,Z1409⟩,⟨(R Z2097 u72 72),Z5976,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 Z2892 120),Z7168,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z936,Z4234,Z936,Z936⟩,⟨(R u78 Z1561 78),(R Z5328 u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2314 109),Z6412,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3102,Z7540,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,Z7788,(R u1 Z45 1)⟩,⟨Z1156,Z4668,Z1156,Z1156⟩,⟨Z1769,(R Z5491 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z6758,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z3671,Z346,Z346⟩,⟨(R u90 Z1335 90),(R Z5004 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z1969 u6 6),Z5753,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2763 120),Z6861,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u109 Z657 109),Z3866,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1435 u26 26),Z5247,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨Z2973,Z7414,Z2973,Z2973⟩⟩,⟨⟨Z990,(R Z4308 u84 84),Z990,Z990⟩,⟨(R u63 Z1591 63),(R Z5367 u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2331 45),Z6476,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3167,Z7601,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7845,(R u65 Z115 65)⟩,⟨Z1177,(R Z4931 u76 76),Z1177,Z1177⟩,⟨(R u107 Z1830 107),Z5542,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z6803,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3716,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1351 90),(R Z5024 u76 76),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2021 u47 47),Z5776,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u120 Z2816 120),Z6882,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4062 u22 22) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1503,Z5269,Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6188,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7457,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z1006,Z4394,Z1006,Z1006⟩,⟨(R Z1623 u127 127),(R Z5392 u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6552,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3210,Z7654,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z165,Z3553,Z165,Z165⟩,⟨Z1193,(R (R Z4952 u22 22) u76 76),Z1193,Z1193⟩,⟨Z1869,Z5574,Z1869,Z1869⟩,⟨(R Z2651 u56 56),Z6824,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3769,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1382,(R Z5049 u76 76),Z1382,Z1382⟩,⟨(R u8 Z2058 8),Z5823,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2876 120),Z7119,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4104 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5296,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2249 43),Z6340,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3077,Z7507,Z3077,Z3077⟩⟩,⟨⟨Z1077,Z4534,Z1077,Z1077⟩,⟨Z1640,(R Z5423 u22 22),Z1640,Z1640⟩,⟨(R u49 Z2500 49),Z6597,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3280,Z7704,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3304 120),Z7734,(R u1 Z4 1)⟩,⟨Z1090,Z4556,Z1090,Z1090⟩,⟨(R u16 Z1645 16),(R Z5429 u22 22),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2509 113),Z6612,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3574,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1198,(R (R Z4958 u22 22) u76 76),Z1198,Z1198⟩,⟨Z1876,Z5658,Z1876,Z1876⟩,⟨(R u120 Z2660 120),Z6829,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3799,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1391,(R Z5198 u84 84),Z1391,Z1391⟩,⟨(R Z2070 u56 56),Z5835,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 Z2881 120),Z7137,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4192 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 Z1550 90),Z5305,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2270 107),Z6356,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,Z7517,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,Z7776,(R u65 Z28 65)⟩,⟨(R u70 Z1138 70),Z4624,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5467 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z6738,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨(R Z1278 u26 26),(R Z4991 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z1918 109),Z5708,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z6849,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3845,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1418,(R Z5219 u22 22),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5992,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7256,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z960,(R Z4266 u84 84),Z960,Z960⟩,⟨Z1572,(R Z5333 u84 84),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6448,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3115 45),Z7560,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,Z7795,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨Z1781,(R Z5501 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z6786,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3682,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1340 90),(R Z5010 u76 76),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u70 Z1985 70),Z5759,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2773 120),Z6867,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3878,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,Z5255,Z1446,Z1446⟩,⟨(R u43 Z2213 43),Z6130,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,Z7428,Z2983,Z2983⟩⟩,⟨⟨Z995,(R Z4350 u22 22),Z995,Z995⟩,⟨Z1601,(R Z5374 u84 84),Z1601,Z1601⟩,⟨(R u109 Z2356 109),Z6496,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3176,Z7611,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1182,(R (R Z4938 u76 76) u84 84),Z1182,Z1182⟩,⟨Z1849,Z5549,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1356 90),(R Z5031 u76 76),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2041,Z5790,Z2041,Z2041⟩,⟨Z2832,Z7086,Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4078 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1510,Z5275,Z1510,Z1510⟩,⟨(R u107 Z2238 107),Z6304,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z7467,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1014,Z4404,Z1014,Z1014⟩,⟨(R u16 Z1628 16),(R Z5400 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,Z6572,Z2482,Z2482⟩,⟨(R u63 (R Z3236 u47 47) 63),Z7659,(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3308 120),Z7738,(R u1 Z9 1)⟩,⟨Z1122,Z4566,Z1122,Z1122⟩,⟨Z1656,(R Z5449 u22 22),Z1656,Z1656⟩,⟨(R u113 Z2513 113),Z6628,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3579,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1207 8),(R (R Z4963 u22 22) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1880,Z5670,Z1880,Z1880⟩,⟨(R Z2678 u84 84),Z6837,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u43 Z531 43),Z3813,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5202 u84 84),Z1397,Z1397⟩,⟨Z2080,Z5855,Z2080,Z2080⟩,⟨(R u120 Z2885 120),Z7141,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z906 u22 22),Z4208,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1554,(R (R Z5316 u22 22) u84 84),Z1554,Z1554⟩,⟨(R u107 Z2276 107),Z6372,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3093,Z7532,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z7781,(R u65 Z34 65)⟩,⟨Z1149,Z4638,Z1149,Z1149⟩,⟨Z1731,(R Z5475 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6743,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z3637,Z320,Z320⟩,⟨(R u90 Z1284 90),(R Z4995 u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨Z2751,Z6853,Z2751,Z2751⟩⟩,⟨⟨(R u45 Z634 45),Z3854,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,Z5225,Z1422,Z1422⟩,⟨Z2176,Z6008,Z2176,Z2176⟩,⟨Z2942,Z7401,Z2942,Z2942⟩⟩,⟨⟨Z981,(R Z4280 u84 84),Z981,Z981⟩,⟨(R u63 Z1582 63),(R Z5338 u84 84),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2324 109),Z6458,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3141 109),Z7583,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z7803,(R u65 Z70 65)⟩,⟨Z1165,(R Z4923 u76 76),Z1165,Z1165⟩,⟨(R u43 Z1801 43),Z5526,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2577 49),Z6792,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3688,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1344 90),(R Z5015 u76 76),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1990,Z5765,Z1990,Z1990⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3883,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1467,Z5260,Z1467,Z1467⟩,⟨(R (R u43 Z2225 43) u47 47),Z6140,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2988 90),Z7444,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z999,(R Z4362 u22 22),Z999,Z999⟩,⟨Z1609,(R Z5379 u84 84),Z1609,Z1609⟩,⟨(R u109 Z2361 109),Z6520,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3182,Z7634,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨Z1186,(R (R Z4943 u76 76) u84 84),Z1186,Z1186⟩,⟨Z1858,Z5560,Z1858,Z1858⟩,⟨Z2626,Z6815,Z2626,Z2626⟩⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,⟨Z1361,(R Z5037 u76 76),Z1361,Z1361⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u120 Z2869 120),Z7098,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4088 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1516,Z5283,Z1516,Z1516⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨Z3063,Z7492,Z3063,Z3063⟩⟩,⟨⟨(R Z1065 u22 22),Z4484,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1632,(R Z5406 u84 84),Z1632,Z1632⟩,⟨(R Z2486 u80 80),Z6582,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u63 Z3267 63),Z7668,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z7762,(R u65 Z20 65)⟩,⟨(R u70 Z1127 70),Z4578,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1669,(R Z5455 u22 22),Z1669,Z1669⟩,⟨(R u113 Z2518 113),Z6684,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1229,(R Z4969 u76 76),Z1229,Z1229⟩,⟨Z1884,Z5682,Z1884,Z1884⟩,⟨(R u49 Z2694 49),Z6841,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3818,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,(R Z5208 u22 22),Z1404,Z1404⟩,⟨(R u120 Z2087 120),Z5960,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2889 120),Z7147,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 Z927 90),Z4224,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u90 Z1558 90),(R (R Z5322 u22 22) u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2309 45),Z6396,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3099,Z7536,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7785,(R u1 Z39 1)⟩,⟨Z1153,Z4654,Z1153,Z1153⟩,⟨Z1754,(R Z5483 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6747,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3653,Z343,Z343⟩,⟨Z1293,(R Z5000 u76 76),Z1293,Z1293⟩,⟨Z1964,Z5741,Z1964,Z1964⟩,⟨(R Z2759 u22 22),Z6857,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3861,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1432,Z5230,Z1432,Z1432⟩,⟨Z2201,Z6024,Z2201,Z2201⟩,⟨(R Z2970 u26 26),Z7406,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4294 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u63 Z1588 63),(R Z5358 u84 84),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2328 109),Z6468,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7598,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7832,(R u1 Z91 1)⟩,⟨Z1173,(R Z4928 u76 76),Z1173,Z1173⟩,⟨(R u107 Z1819 107),Z5535,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z6798,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3710,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1348 90),(R Z5021 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2017 u47 47),Z5771,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2801 63),Z6877,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u16 Z732 16),Z3954,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1493,Z5265,Z1493,Z1493⟩,⟨(R u107 Z2229 107),Z6164,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z7454,Z2999,Z2999⟩⟩,⟨⟨Z1003,Z4388,Z1003,Z1003⟩,⟨(R Z1620 u127 127),(R Z5387 u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6540,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3207,Z7651,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3545,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1190,(R (R Z4947 u76 76) u84 84),Z1190,Z1190⟩,⟨Z1864,Z5566,Z1864,Z1864⟩,⟨Z2648,Z6821,Z2648,Z2648⟩⟩,⟨⟨(R Z483 u26 26),Z3763,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1374,(R Z5044 u76 76),Z1374,Z1374⟩,⟨Z2051,Z5817,Z2051,Z2051⟩,⟨(R u120 Z2873 120),Z7114,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4098 u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5290,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2246 43),Z6330,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3073,Z7504,Z3073,Z3073⟩⟩,⟨⟨Z1071,Z4508,Z1071,Z1071⟩,⟨(R u16 Z1637 16),(R Z5419 u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2495 49),Z6592,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 Z3274 63),Z7686,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7772,(R u65 Z24 65)⟩,⟨(R u70 Z1133 70),Z4596,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1675 u80 80),(R Z5462 u22 22),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2522,Z6700,Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3608,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4973 u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1888,Z5696,Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z6845,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z568,Z3830,Z568,Z568⟩,⟨Z1410,(R Z5214 u22 22),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5982,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,Z7172,Z2893,Z2893⟩⟩,⟨⟨Z941,Z4236,Z941,Z941⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5329 u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2315 109),Z6416,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3103,Z7541,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3433,Z7789,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1157,Z4676,Z1157,Z1157⟩,⟨Z1772,(R Z5492 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6779,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1336 90),(R Z5005 u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u70 Z1973 70),Z5754,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2764 120),Z6862,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1436 u26 26),Z5248,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2205,Z6112,Z2205,Z2205⟩,⟨Z2975,Z7424,Z2975,Z2975⟩⟩,⟨⟨Z991,(R Z4334 u22 22),Z991,Z991⟩,⟨(R u63 Z1592 63),(R Z5368 u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u45 Z2332 45),Z6480,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3169,Z7602,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7851,(R u65 Z116 65)⟩,⟨Z1178,(R Z4932 u76 76),Z1178,Z1178⟩,⟨Z1833,Z5543,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6804,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3719,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1352 90),(R Z5026 u76 76),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2022 u47 47),Z5777,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2817 120),Z6883,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4064 u22 22) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1504,Z5270,Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z6204,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7458,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1007,Z4396,Z1007,Z1007⟩,⟨(R Z1624 u127 127),(R Z5394 u84 84),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2435,Z6556,Z2435,Z2435⟩,⟨(R u63 Z3220 63),Z7655,(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3555,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1194,(R (R Z4954 u22 22) u76 76),Z1194,Z1194⟩,⟨Z1870,Z5578,Z1870,Z1870⟩,⟨Z2652,Z6825,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z492 78),Z3774,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,(R Z5054 u76 76),Z1383,Z1383⟩,⟨Z2060,Z5825,Z2060,Z2060⟩,⟨(R u120 Z2877 120),Z7125,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4110 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 Z1546 90),Z5298,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u43 Z2250 43),Z6344,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3079,Z7508,Z3079,Z3079⟩⟩,⟨⟨Z1078,Z4536,Z1078,Z1078⟩,⟨(R u16 Z1641 16),(R Z5424 u22 22),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2505 49),Z6598,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3283,Z7705,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3305 120),Z7735,(R u1 Z5 1)⟩,⟨Z1091,Z4558,Z1091,Z1091⟩,⟨Z1647,(R Z5444 u22 22),Z1647,Z1647⟩,⟨(R u113 Z2510 113),Z6616,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3575,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R (R Z4959 u22 22) u76 76),Z1199,Z1199⟩,⟨Z1877,Z5661,Z1877,Z1877⟩,⟨(R u120 Z2665 120),Z6830,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1393,(R Z5199 u84 84),Z1393,Z1393⟩,⟨Z2076,Z5844,Z2076,Z2076⟩,⟨(R u120 Z2882 120),Z7138,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z883,(R Z4196 u22 22),Z883,Z883⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5310,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2271 107),Z6364,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3089,Z7522,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,Z7777,(R u65 Z29 65)⟩,⟨(R u70 Z1140 70),Z4626,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5468 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6739,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3632,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1279 u26 26),(R Z4992 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z1930 109),Z5709,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨Z589,Z3847,Z589,Z589⟩,⟨Z1419,(R Z5220 u22 22),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5996,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z7260,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,(R Z4268 u84 84),Z962,Z962⟩,⟨(R u63 Z1576 63),(R Z5334 u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2321 109),Z6452,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7569,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3460,Z7796,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1162,Z4724,Z1162,Z1162⟩,⟨Z1782,(R Z5506 u22 22),Z1782,Z1782⟩,⟨Z2574,Z6787,Z2574,Z2574⟩⟩,⟨⟨Z352,Z3683,Z352,Z352⟩,⟨(R u90 Z1341 90),(R Z5012 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u70 Z1987 70),Z5761,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2774 120),Z6868,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3880,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u90 Z1452 90),Z5256,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2214 43),Z6132,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,Z7429,Z2984,Z2984⟩⟩,⟨⟨Z996,(R Z4352 u22 22),Z996,Z996⟩,⟨Z1603,(R Z5375 u84 84),Z1603,Z1603⟩,⟨(R u109 Z2357 109),Z6504,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3178,Z7612,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1183,(R (R Z4940 u76 76) u84 84),Z1183,Z1183⟩,⟨Z1850,Z5553,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6811,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1358 90),(R Z5033 u76 76),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2043,Z5791,Z2043,Z2043⟩,⟨(R Z2839 u127 127),Z7087,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4080 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1513,Z5279,Z1513,Z1513⟩,⟨(R u107 Z2239 107),Z6308,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3047 u127 127),Z7474,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1042,Z4412,Z1042,Z1042⟩,⟨Z1629,(R Z5401 u84 84),Z1629,Z1629⟩,⟨(R Z2483 u80 80),Z6574,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7662,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3309,Z7740,(R u1 Z12 1)⟩,⟨Z1123,Z4568,Z1123,Z1123⟩,⟨Z1658,(R Z5451 u22 22),Z1658,Z1658⟩,⟨(R u113 Z2515 113),Z6650,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3582,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1209 8),(R (R Z4964 u22 22) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1881,Z5674,Z1881,Z1881⟩,⟨Z2681,Z6838,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z551 107),Z3814,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,(R Z5203 u84 84),Z1398,Z1398⟩,⟨(R u120 Z2081 120),Z5860,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2886 120),Z7142,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z907 u26 26),Z4212,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u78 Z1555 78),(R (R Z5317 u22 22) u84 84),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R Z2294 u76 76),Z6384,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3094,Z7533,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z7782,Z35⟩,⟨Z1150,Z4640,Z1150,Z1150⟩,⟨Z1742,(R Z5476 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6744,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3639,Z340,Z340⟩,⟨(R u90 Z1286 90),(R Z4996 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1949,Z5726,Z1949,Z1949⟩,⟨(R (R Z2756 u22 22) u56 56),Z6854,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u45 Z637 45),Z3858,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1423,Z5226,Z1423,Z1423⟩,⟨Z2177,Z6010,Z2177,Z2177⟩,⟨Z2946,Z7402,Z2946,Z2946⟩⟩,⟨⟨Z982,(R Z4284 u84 84),Z982,Z982⟩,⟨Z1584,(R Z5352 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6460,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),Z7587,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7816,(R u65 Z71 65)⟩,⟨Z1166,(R Z4925 u76 76),Z1166,Z1166⟩,⟨(R u43 Z1802 43),Z5527,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),Z6794,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3690,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1345 90),(R Z5016 u76 76),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1996,Z5766,Z1996,Z1996⟩,⟨Z2780,Z6872,Z2780,Z2780⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3884,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1468,Z5261,Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z6152,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2990 90),Z7448,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1000,(R Z4364 u22 22),Z1000,Z1000⟩,⟨Z1610,(R Z5380 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6524,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3189,Z7643,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨Z1187,(R (R Z4944 u76 76) u84 84),Z1187,Z1187⟩,⟨Z1859,Z5561,Z1859,Z1859⟩,⟨Z2628,Z6817,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,⟨Z1362,(R Z5039 u76 76),Z1362,Z1362⟩,⟨Z2048,Z5808,Z2048,Z2048⟩,⟨(R u120 Z2870 120),Z7105,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4090 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1517,Z5286,Z1517,Z1517⟩,⟨(R u43 Z2243 43),Z6320,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3065,Z7496,Z3065,Z3065⟩⟩,⟨⟨(R Z1067 u22 22),Z4488,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1633 16),(R Z5409 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u63 Z3268 63),Z7672,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,Z7769,(R u65 Z21 65)⟩,⟨Z1128,Z4580,Z1128,Z1128⟩,⟨(R Z1672 u80 80),(R Z5458 u22 22),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2519 113),Z6686,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u120 Z1231 120),(R Z4970 u76 76),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1885,Z5685,Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z6842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3820,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,(R Z5210 u22 22),Z1407,Z1407⟩,⟨(R u120 Z2089 120),Z5970,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2890 120),Z7161,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u90 Z929 90),Z4228,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u78 Z1559 78),(R (R Z5324 u22 22) u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6400,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3100,Z7537,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,Z7786,(R u1 Z43 1)⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨Z1755,(R Z5485 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6754,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3654,Z344,Z344⟩,⟨Z1306,(R Z5002 u76 76),Z1306,Z1306⟩,⟨(R Z1965 u6 6),Z5744,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2760 u22 22) u56 56),Z6858,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3862,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1433,Z5232,Z1433,Z1433⟩,⟨Z2202,Z6025,Z2202,Z2202⟩,⟨(R Z2971 u26 26),Z7408,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4296 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1589,(R Z5360 u84 84),Z1589,Z1589⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3162,Z7599,Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z7836,(R u1 Z100 1)⟩,⟨Z1175,(R Z4929 u76 76),Z1175,Z1175⟩,⟨(R u107 Z1827 107),Z5537,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2590 49),Z6800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3712,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1349 90),(R Z5022 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2018 u47 47),Z5772,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2807 63),Z6879,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4056 u76 76),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1497,Z5266,Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z6168,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7455,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z1004,Z4390,Z1004,Z1004⟩,⟨(R Z1621 u127 127),(R Z5388 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6544,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3208,Z7652,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3546,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1191,(R (R Z4949 u76 76) u84 84),Z1191,Z1191⟩,⟨Z1866,Z5569,Z1866,Z1866⟩,⟨(R Z2649 u56 56),Z6822,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3764,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1377,(R Z5045 u76 76),Z1377,Z1377⟩,⟨(R u8 Z2053 8),Z5818,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2874 120),Z7116,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4100 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5293,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2247 43),Z6332,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3075,Z7505,Z3075,Z3075⟩⟩,⟨⟨Z1072,Z4516,Z1072,Z1072⟩,⟨Z1638,(R Z5420 u22 22),Z1638,Z1638⟩,⟨(R u49 Z2496 49),Z6594,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3276,Z7687,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,Z7773,(R u65 Z25 65)⟩,⟨(R u70 Z1135 70),Z4604,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z1676 u80 80),(R Z5464 u22 22),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2523 49),Z6708,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3613,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1254,(R Z4974 u76 76),Z1254,Z1254⟩,⟨Z1889,Z5699,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z6846,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3833,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(R Z5215 u22 22),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5984,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),Z7206,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z957,Z4244,Z957,Z957⟩,⟨(R u90 Z1563 90),(R Z5330 u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3104,Z7545,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7790,(R u65 Z63 65)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨Z1778,(R Z5494 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2555 113),Z6781,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3675,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1337 90),(R Z5006 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u70 Z1979 70),Z5755,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2769,Z6863,Z2769,Z2769⟩⟩,⟨⟨(R u109 Z660 109),Z3874,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1439 u26 26),Z5250,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2206,Z6116,Z2206,Z2206⟩,⟨(R u90 Z2976 90),Z7425,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z992,(R Z4336 u22 22),Z992,Z992⟩,⟨Z1593,(R Z5370 u84 84),Z1593,Z1593⟩,⟨(R u45 Z2334 45),Z6484,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3171,Z7604,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1179,(R Z4934 u76 76),Z1179,Z1179⟩,⟨Z1837,Z5544,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6805,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3721,Z406,Z406⟩,⟨(R u90 Z1353 90),(R Z5027 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2025,Z5780,Z2025,Z2025⟩,⟨(R u120 Z2819 120),Z7044,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4066 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1505,Z5271,Z1505,Z1505⟩,⟨(R u107 Z2235 107),Z6296,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3033 107),Z7459,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1008,Z4398,Z1008,Z1008⟩,⟨Z1625,(R Z5395 u84 84),Z1625,Z1625⟩,⟨(R u16 Z2455 16),Z6560,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u63 (R Z3232 u47 47) 63),Z7656,(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3557,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1195,(R (R Z4955 u22 22) u76 76),Z1195,Z1195⟩,⟨Z1873,Z5579,Z1873,Z1873⟩,⟨(R Z2653 u56 56),Z6826,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3793,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1385,(R (R Z5193 u22 22) u84 84),Z1385,Z1385⟩,⟨(R u8 Z2062 8),Z5826,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2878 120),Z7128,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4112 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1547,Z5300,Z1547,Z1547⟩,⟨(R u43 Z2251 43),Z6346,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3080,Z7510,Z3080,Z3080⟩⟩,⟨⟨Z1082,Z4544,Z1082,Z1082⟩,⟨(R u16 Z1642 16),(R Z5425 u22 22),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u120 Z3301 120),Z7707,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3306,Z7736,(R u1 Z7 1)⟩,⟨Z1093,Z4560,Z1093,Z1093⟩,⟨Z1652,(R Z5445 u22 22),Z1652,Z1652⟩,⟨(R u113 Z2511 113),Z6620,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3577,Z194,Z194⟩,⟨Z1200,(R (R Z4960 u22 22) u76 76),Z1200,Z1200⟩,⟨Z1878,Z5667,Z1878,Z1878⟩,⟨(R u120 Z2666 120),Z6831,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3810,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1394,(R Z5200 u84 84),Z1394,Z1394⟩,⟨Z2077,Z5850,Z2077,Z2077⟩,⟨(R u120 Z2883 120),Z7139,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4200,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u90 Z1552 90),(R (R Z5313 u22 22) u84 84),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u107 Z2273 107),Z6366,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3091,Z7526,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7778,(R u65 Z30 65)⟩,⟨Z1143,Z4628,Z1143,Z1143⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5470 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6740,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3633,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1281 90),(R Z4993 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 Z1931 109),Z5712,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z6851,Z2734,Z2734⟩⟩,⟨⟨Z618,Z3848,Z618,Z618⟩,⟨Z1420,Z5223,Z1420,Z1420⟩,⟨Z2155,Z6000,Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z7264,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,(R Z4274 u84 84),Z979,Z979⟩,⟨(R u63 Z1579 63),(R Z5335 u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),Z7570,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3463,Z7797,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,(R (R Z4921 u76 76) u84 84),Z1163,Z1163⟩,⟨Z1784,Z5521,Z1784,Z1784⟩,⟨Z2575,Z6788,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3684,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1342 90),(R Z5013 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u70 Z1988 70),Z5762,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2775 120),Z6869,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3881,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5258,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2222 43),Z6134,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2985 90),Z7430,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z997,(R Z4358 u22 22),Z997,Z997⟩,⟨Z1604,(R Z5376 u84 84),Z1604,Z1604⟩,⟨(R u109 Z2358 109),Z6510,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3179,Z7613,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,(R (R Z4941 u76 76) u84 84),Z1184,Z1184⟩,⟨Z1853,Z5556,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1359 90),(R Z5034 u76 76),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R u120 Z2867 120),Z7090,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4082 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1514,Z5280,Z1514,Z1514⟩,⟨(R u107 Z2240 107),Z6312,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7480,Z3052,Z3052⟩⟩,⟨⟨(R Z1063 u22 22),Z4416,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1630,(R Z5403 u84 84),Z1630,Z1630⟩,⟨(R Z2484 u80 80),Z6578,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3264,Z7664,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3310 120),Z7742,(R u1 Z18 1)⟩,⟨(R u70 Z1124 70),Z4570,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1660,(R Z5452 u22 22),Z1660,Z1660⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3583,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1218 8),(R Z4967 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1882,Z5678,Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z6839,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3816,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,(R Z5205 u84 84),Z1399,Z1399⟩,⟨(R u120 Z2083 120),Z5866,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2887 120),Z7143,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4216,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u90 Z1556 90),(R (R Z5318 u22 22) u84 84),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2300 45),Z6388,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3096,Z7534,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7783,(R u1 Z37 1)⟩,⟨Z1151,Z4644,Z1151,Z1151⟩,⟨Z1748,(R Z5478 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3641,Z341,Z341⟩,⟨(R u90 Z1287 90),(R Z4997 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1955,Z5730,Z1955,Z1955⟩,⟨(R (R Z2757 u22 22) u56 56),Z6855,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u45 Z638 45),Z3859,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1430,Z5227,Z1430,Z1430⟩,⟨Z2178,Z6012,Z2178,Z2178⟩,⟨Z2958,Z7403,Z2958,Z2958⟩⟩,⟨⟨(R Z983 u84 84),(R Z4288 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u63 Z1585 63),(R Z5353 u84 84),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2326 109),Z6464,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),Z7588,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7822,Z88⟩,⟨Z1167,(R Z4926 u76 76),Z1167,Z1167⟩,⟨(R u107 Z1815 107),Z5530,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6796,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3707,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1346 90),(R Z5018 u76 76),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2006,Z5768,Z2006,Z2006⟩,⟨Z2785,Z6873,Z2785,Z2785⟩⟩,⟨⟨Z724,Z3885,Z724,Z724⟩,⟨Z1471,Z5262,Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z6156,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2991 90),Z7452,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1001,Z4382,Z1001,Z1001⟩,⟨Z1612,(R Z5384 u84 84),Z1612,Z1612⟩,⟨(R u109 Z2363 109),Z6532,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,Z7644,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3525,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1188,(R (R Z4945 u76 76) u84 84),Z1188,Z1188⟩,⟨Z1862,Z5563,Z1862,Z1862⟩,⟨Z2642,Z6819,Z2642,Z2642⟩⟩,⟨⟨Z474,Z3760,Z474,Z474⟩,⟨Z1365,(R Z5040 u76 76),Z1365,Z1365⟩,⟨Z2049,Z5809,Z2049,Z2049⟩,⟨(R u120 Z2871 120),Z7109,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4092 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1519,Z5287,Z1519,Z1519⟩,⟨(R u43 Z2244 43),Z6324,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,Z7502,Z3067,Z3067⟩⟩,⟨⟨Z1068,Z4492,Z1068,Z1068⟩,⟨Z1634,(R Z5410 u84 84),Z1634,Z1634⟩,⟨(R u49 Z2491 49),Z6586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 Z3270 63),Z7673,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z7770,(R u65 Z22 65)⟩,⟨(R u70 Z1129 70),Z4582,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1673,(R Z5459 u22 22),Z1673,Z1673⟩,⟨(R u113 Z2520 113),Z6688,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u120 Z1236 120),(R Z4971 u76 76),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1886,Z5691,Z1886,Z1886⟩,⟨(R u113 Z2713 113),Z6843,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3823,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,(R Z5212 u22 22),Z1408,Z1408⟩,⟨(R u120 Z2092 120),Z5972,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2891 120),Z7165,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z932 u84 84),Z4232,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1560,(R (R Z5325 u22 22) u84 84),Z1560,Z1560⟩,⟨(R u109 Z2313 109),Z6404,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3101,Z7538,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,Z7787,(R u1 Z44 1)⟩,⟨Z1155,Z4664,Z1155,Z1155⟩,⟨Z1756,(R Z5489 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6755,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z3656,Z345,Z345⟩,⟨(R u90 Z1334 90),(R Z5003 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z1967 u6 6),Z5745,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2762 120),Z6860,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3863,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1434 u26 26),Z5233,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨(R Z2972 u26 26),Z7410,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z988,(R Z4306 u84 84),Z988,Z988⟩,⟨(R u63 Z1590 63),(R Z5361 u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u45 Z2330 45),Z6474,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3163,Z7600,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z7842,(R u1 Z104 1)⟩,⟨Z1176,(R Z4930 u76 76),Z1176,Z1176⟩,⟨(R u107 Z1828 107),Z5540,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),Z6801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3713,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1350 90),(R Z5023 u76 76),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2020 u47 47),Z5774,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2810 u56 56),Z6880,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z767,(R (R Z4060 u76 76) u84 84),Z767,Z767⟩,⟨Z1499,Z5268,Z1499,Z1499⟩,⟨(R u107 Z2232 107),Z6180,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z7456,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1005,Z4392,Z1005,Z1005⟩,⟨(R Z1622 u127 127),(R Z5390 u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6546,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3209,Z7653,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,Z3547,Z161,Z161⟩,⟨Z1192,(R (R Z4950 u76 76) u84 84),Z1192,Z1192⟩,⟨Z1867,Z5572,Z1867,Z1867⟩,⟨(R Z2650 u56 56),Z6823,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3765,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1381,(R Z5048 u76 76),Z1381,Z1381⟩,⟨(R u8 Z2056 8),Z5820,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2875 120),Z7117,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4102 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5295,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2248 43),Z6336,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3076,Z7506,Z3076,Z3076⟩⟩,⟨⟨Z1076,Z4528,Z1076,Z1076⟩,⟨(R u16 Z1639 16),(R Z5422 u22 22),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2499 49),Z6596,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3277,Z7700,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z7774,(R u65 Z26 65)⟩,⟨Z1136,Z4614,Z1136,Z1136⟩,⟨(R Z1677 u80 80),(R Z5465 u22 22),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2524 49),Z6712,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3614,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1275 u26 26),(R Z4976 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1890,Z5700,Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z6847,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3842,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,(R Z5216 u22 22),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5989,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,Z7229,Z2916,Z2916⟩⟩,⟨⟨Z958,Z4248,Z958,Z958⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5331 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,Z7552,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,Z7791,(R u65 Z64 65)⟩,⟨Z1159,Z4700,Z1159,Z1159⟩,⟨Z1779,(R Z5496 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2556 113),Z6783,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3677,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1338 90),(R Z5007 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1981,Z5756,Z1981,Z1981⟩,⟨(R u120 Z2771 120),Z6864,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3875,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1440 90),Z5252,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2210 43),Z6120,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u90 Z2979 90),Z7426,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z993,(R Z4346 u22 22),Z993,Z993⟩,⟨Z1599,(R Z5371 u84 84),Z1599,Z1599⟩,⟨(R u45 Z2335 45),Z6488,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3173,Z7605,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1180,(R Z4935 u76 76),Z1180,Z1180⟩,⟨Z1841,Z5546,Z1841,Z1841⟩,⟨(R u113 Z2605 113),Z6808,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1354 90),(R Z5029 u76 76),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨(R u120 Z2820 120),Z7073,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4068 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,Z5272,Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6300,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3035 107),Z7460,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1009,Z4400,Z1009,Z1009⟩,⟨Z1626,(R Z5397 u84 84),Z1626,Z1626⟩,⟨(R Z2456 u47 47),Z6564,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨(R u63 (R Z3234 u47 47) 63),Z7657,(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3559,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1196,(R (R Z4956 u22 22) u76 76),Z1196,Z1196⟩,⟨Z1874,Z5584,Z1874,Z1874⟩,⟨(R Z2654 u56 56),Z6827,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),Z3794,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1387,(R Z5194 u84 84),Z1387,Z1387⟩,⟨(R u8 Z2064 8),Z5829,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2879 120),Z7134,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4114 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1548 78),Z5301,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2252 43),Z6348,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3082,Z7511,Z3082,Z3082⟩⟩,⟨⟨Z1083,Z4553,Z1083,Z1083⟩,⟨Z1643,(R Z5426 u22 22),Z1643,Z1643⟩,⟨(R u113 Z2507 113),Z6604,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,Z7711,Z3302,Z3302⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34793 ok34793)
