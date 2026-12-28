import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33692 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206083) (lf 9023164218658852) (lf 3589)) (node (lf 14645746213) (lf 17074693664880) (lf 14645746213) (lf 14645746213)) (node (lf 28104298181) (lf 8738943413551162) (lf 28104298181) (lf 28104298181)) (node (lf 62770855) (lf 8597237140579336) (lf 62770855) (lf 62770855))) (node (node (lf 7048438653193348) (lf 209221) (lf 9023165023965226) (lf 7048438653193348)) (node (lf 16020019) (lf 8459661820870672) (lf 16020019) (lf 16020019)) (node (lf 7825252091006094) (lf 28355598344) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122479) (lf 16789862894604) (lf 122479) (lf 122479))) (node (node (lf 13380115) (lf 214393) (lf 8317830725410876) (lf 13380115)) (node (lf 33334586536) (lf 32262643776) (lf 33334586536) (lf 33334586536)) (node (lf 32939281045) (lf 14527769911332) (lf 32939281045) (lf 32939281045)) (node (lf 64349909) (lf 6486175604827150) (lf 64349909) (lf 64349909))) (node (node (lf 15691170269858) (lf 15419376713758) (lf 15691170269858) (lf 15691170269858)) (node (lf 34275683999) (lf 7895064474849310) (lf 34275683999) (lf 34275683999)) (node (lf 115423) (lf 16246167885892) (lf 115423) (lf 115423)) (node (lf 67499765) (lf 6485353923890212) (lf 67499765) (lf 67499765)))) (node (node (node (lf 83603) (lf 206095) (lf 9019453635322918) (lf 83603)) (node (lf 87719) (lf 32250060816) (lf 87719) (lf 87719)) (node (lf 7614145052117128) (lf 8458293873776704) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510503) (lf 8597924335351816) (lf 33483510503) (lf 33483510503))) (node (node (lf 10346570253) (lf 211285) (lf 8316454993688626) (lf 10346570253)) (node (lf 16009749) (lf 32253730846) (lf 16009749) (lf 16009749)) (node (lf 15187876425) (lf 28362950668) (lf 15187876425) (lf 15187876425)) (node (lf 34288291535) (lf 17616110380044) (lf 34288291535) (lf 34288291535))) (node (node (lf 48053911) (lf 99875) (lf 8319480261300286) (lf 48053911)) (node (lf 25684698795) (lf 30118821966) (lf 25684698795) (lf 25684698795)) (node (lf 126681) (lf 14523744937002) (lf 126681) (lf 126681)) (node (lf 65400503) (lf 6274108103346196) (lf 65400503) (lf 65400503))) (node (node (lf 7661178405) (lf 17068647837740) (lf 7661178405) (lf 7661178405)) (node (lf 67470015) (lf 8949634914874408) (lf 67470015) (lf 67470015)) (node (lf 54887) (lf 13074970449928) (lf 54887) (lf 54887)) (node (lf 17347436095) (lf 8385584908751908) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 43330181) (lf 208167) (lf 8319477040074790) (lf 43330181)) (node (lf 98989) (lf 8455813530144784) (lf 98989) (lf 98989)) (node (lf 10891856397) (lf 7895344989902920) (lf 10891856397) (lf 10891856397)) (node (lf 8742248285049000) (lf 9023985094289416) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 38084235) (lf 218465) (lf 9023990731434034) (lf 38084235)) (node (lf 24878343831) (lf 25009615916) (lf 24878343831) (lf 24878343831)) (node (lf 28105872017) (lf 32804497420) (lf 28105872017) (lf 28105872017)) (node (lf 12956660217206864) (lf 16792815695884) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 49362068) (lf 51199006) (lf 9023994757965904) (lf 49362068)) (node (lf 50690747) (lf 7048440515153950) (lf 50690747) (lf 50690747)) (node (lf 25473609) (lf 14525089216562) (lf 25473609) (lf 25473609)) (node (lf 6777925769845846072) (lf 6697282644239380) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 61166247) (lf 17068651507770) (lf 61166247) (lf 61166247)) (node (lf 5840189336398889988) (lf 8459665042096168) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 100003) (lf 5851894024521736) (lf 100003) (lf 100003)) (node (lf 17347437153) (lf 8175440747327524) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 6977933276680327) (lf 220471) (lf 8597654020845610) (lf 6977933276680327)) (node (lf 63275689) (lf 7261194137665552) (lf 63275689) (lf 63275689)) (node (lf 106063) (lf 8953350598484044) (lf 106063) (lf 106063)) (node (lf 15195216429) (lf 11429454825484) (lf 15195216429) (lf 15195216429))) (node (node (lf 2285640201) (lf 209261) (lf 8319479455993912) (lf 2285640201)) (node (lf 17068599) (lf 33333768246) (lf 17068599) (lf 17068599)) (node (lf 8459670569719952) (lf 15971277393940) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 63298257) (lf 17624968783884) (lf 63298257) (lf 63298257))) (node (node (lf 25461279) (lf 55674452) (lf 25461279) (lf 25461279)) (node (lf 17062194719) (lf 6768202486936606) (lf 17062194719) (lf 17062194719)) (node (lf 128735) (lf 14527775154232) (lf 128735) (lf 128735)) (node (lf 9024343486083256) (lf 8597925945964564) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 10492234943190562) (lf 16519569137736) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 27041351) (lf 8742240069410860) (lf 27041351) (lf 27041351)) (node (lf 61196965) (lf 8174200038640648) (lf 61196965) (lf 61196965)) (node (lf 67498737) (lf 8386959298296868) (lf 67498737) (lf 67498737))))) (node (node (node (node (lf 4650039322884967428) (lf 200969) (lf 8601364067310628) (lf 4650039322884967428)) (node (lf 10562741395015692) (lf 17488084270200) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 28104298121) (lf 8741142436823098) (lf 28104298121) (lf 28104298121)) (node (lf 119401) (lf 6908799584595976) (lf 119401) (lf 119401))) (node (node (lf 71179) (lf 216393) (lf 9023577340828714) (lf 71179)) (node (lf 16016933) (lf 8953342545420304) (lf 16016933) (lf 16016933)) (node (lf 107089) (lf 15346759126024) (lf 107089) (lf 107089)) (node (lf 12886153900119142) (lf 13079533868044) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 47001235) (lf 199555) (lf 8319479992864828) (lf 47001235)) (node (lf 8471737907) (lf 27701320776) (lf 8471737907) (lf 8471737907)) (node (lf 16796195850388) (lf 16247770109988) (lf 16796195850388) (lf 16796195850388)) (node (lf 64342741) (lf 9019862730960910) (lf 64342741) (lf 64342741))) (node (node (lf 10347921624810502) (lf 17480961031198) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17071677) (lf 7895339352758302) (lf 17071677) (lf 17071677)) (node (lf 115297) (lf 16383609986128) (lf 115297) (lf 115297)) (node (lf 65923773) (lf 8314941286140964) (lf 65923773) (lf 65923773)))) (node (node (node (lf 3412485) (lf 217375) (lf 9019865952186406) (lf 3412485)) (node (lf 97959) (lf 6062589015505936) (lf 97959) (lf 97959)) (node (lf 8177645701662856) (lf 8458431312731200) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411273) (lf 7331836686534664) (lf 33481411273) (lf 33481411273))) (node (node (lf 9434640309819914) (lf 210263) (lf 8175854943239218) (lf 9434640309819914)) (node (lf 10840917301282836) (lf 24471694376) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 15187876369) (lf 28366627852) (lf 15187876369) (lf 15187876369)) (node (lf 8953355324476622) (lf 14318368223244) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 81563) (lf 11566787350544) (lf 8177094309748804) (lf 81563)) (node (lf 8809175004832938) (lf 30120394836) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 108183) (lf 14525355555882) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 7329639273875476) (lf 66973367) (lf 66973367))) (node (node (lf 14107824679) (lf 13218609922102) (lf 14107824679) (lf 14107824679)) (node (lf 67470009) (lf 7894516061208616) (lf 67470009) (lf 67470009)) (node (lf 124645) (lf 16785836349448) (lf 124645) (lf 124645)) (node (lf 6886012573489609790) (lf 6626916047021092) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 69127) (lf 203051) (lf 8601226896791590) (lf 69127)) (node (lf 86673) (lf 6556132301101072) (lf 86673) (lf 86673)) (node (lf 5984022775292528652) (lf 8951013599386696) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62773995) (lf 12938336279564) (lf 62773995) (lf 62773995))) (node (node (lf 27821153927) (lf 200035) (lf 8316455798995000) (lf 27821153927)) (node (lf 33201943223) (lf 27693980716) (lf 33201943223) (lf 33201943223)) (node (lf 30253882057) (lf 14521858541582) (lf 30253882057) (lf 30253882057)) (node (lf 32409246417) (lf 17618526308364) (lf 32409246417) (lf 32409246417))) (node (node (lf 81439) (lf 45123116) (lf 9023998516062316) (lf 81439)) (node (lf 99005) (lf 8948396622106654) (lf 99005) (lf 99005)) (node (lf 56994505) (lf 15971285258290) (lf 56994505) (lf 56994505)) (node (lf 33485083321) (lf 9019451219403796) (lf 33485083321) (lf 33485083321))) (node (node (lf 44386953) (lf 15419385626688) (lf 44386953) (lf 44386953)) (node (lf 27567426181) (lf 8953345766645800) (lf 27567426181) (lf 27567426181)) (node (lf 30724709) (lf 6625950216243208) (lf 30724709) (lf 30724709)) (node (lf 17345864257) (lf 9019865683750948) (lf 17345864257) (lf 17345864257)))) (node (node (node (lf 9293624183622660) (lf 203069) (lf 7331291494119466) (lf 9293624183622660)) (node (lf 91699) (lf 8950044010512400) (lf 91699) (lf 91699)) (node (lf 14918913551) (lf 8952251355283534) (lf 14918913551) (lf 14918913551)) (node (lf 12814616116631596) (lf 12941289080844) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 10876100105) (lf 205711) (lf 9023441780922424) (lf 10876100105)) (node (lf 16257413687) (lf 27429214266) (lf 16257413687) (lf 16257413687)) (node (lf 109267) (lf 14522669618212) (lf 109267) (lf 109267)) (node (lf 67494609) (lf 6274107298039822) (lf 67494609) (lf 67494609))) (node (node (lf 20003) (lf 63014512) (lf 20003) (lf 20003)) (node (lf 34276212411) (lf 7894102402167838) (lf 34276212411) (lf 34276212411)) (node (lf 108187) (lf 16795920558136) (lf 108187) (lf 108187)) (node (lf 128635) (lf 9020275853130772) (lf 128635) (lf 128635))) (node (node (lf 49109675) (lf 15420585984076) (lf 49109675) (lf 49109675)) (node (lf 60661447) (lf 8949636793922614) (lf 60661447) (lf 60661447)) (node (lf 64342725) (lf 6485625043702792) (lf 64342725) (lf 64342725)) (node (lf 67494593) (lf 8176265381054500) (lf 67494593) (lf 67494593))))) (node (node (node (node (lf 83589) (lf 198925) (lf 6626366559638566) (lf 83589)) (node (lf 25412589221) (lf 24465402896) (lf 25412589221) (lf 25412589221)) (node (lf 28104297097) (lf 8953897938382906) (lf 28104297097) (lf 28104297097)) (node (lf 16270021161) (lf 8386543223336968) (lf 16270021161) (lf 16270021161))) (node (node (lf 40705675) (lf 218445) (lf 7331017689952306) (lf 40705675)) (node (lf 30696997) (lf 24469072926) (lf 30696997) (lf 30696997)) (node (lf 10892384785) (lf 14525078206472) (lf 10892384785) (lf 10892384785)) (node (lf 12886153764588622) (lf 16378081334284) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 55913107) (lf 211867) (lf 8601229849581628) (lf 55913107)) (node (lf 16524801587) (lf 33338486856) (lf 16524801587) (lf 16524801587)) (node (lf 61011) (lf 16797525927972) (lf 61011) (lf 61011)) (node (lf 31780407) (lf 8316450161850382) (lf 31780407) (lf 31780407))) (node (node (lf 10351222038742022) (lf 12530072972332) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 33849919) (lf 8951420279105566) (lf 33849919) (lf 33849919)) (node (lf 6345578553394901072) (lf 17623916806252) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 67492541) (lf 6274522567693348) (lf 67492541) (lf 67492541)))) (node (node (node (lf 5511685) (lf 199973) (lf 8175715893671974) (lf 5511685)) (node (lf 122559) (lf 7892176377756688) (lf 122559) (lf 122559)) (node (lf 61709003) (lf 8951424842508352) (lf 61709003) (lf 61709003)) (node (lf 33483510441) (lf 8388192490790920) (lf 33483510441) (lf 33483510441))) (node (node (lf 10607664647) (lf 212315) (lf 8599304362041394) (lf 10607664647)) (node (lf 7664854567) (lf 27424495656) (lf 7664854567) (lf 7664854567)) (node (lf 15192072721) (lf 29979867148) (lf 15192072721) (lf 15192072721)) (node (lf 15195757137) (lf 16792278822924) (lf 15195757137) (lf 15195757137))) (node (node (lf 41760403) (lf 13770105589776) (lf 9023168513626180) (lf 41760403)) (node (lf 96829) (lf 32271032416) (lf 96829) (lf 96829)) (node (lf 126663) (lf 16246161070122) (lf 126663) (lf 126663)) (node (lf 17345866345) (lf 8596276678510612) (lf 17345866345) (lf 17345866345))) (node (node (lf 14103628297) (lf 16518894641206) (lf 14103628297) (lf 14103628297)) (node (lf 101059) (lf 7191378370007080) (lf 101059) (lf 101059)) (node (lf 124647) (lf 7328125834763272) (lf 124647) (lf 124647)) (node (lf 9024756340341950) (lf 8175028430464036) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 37556871) (lf 216365) (lf 8175029235770410) (lf 37556871)) (node (lf 123537) (lf 8456088408053776) (lf 123537) (lf 123537)) (node (lf 31864494795) (lf 8952250549977160) (lf 31864494795) (lf 31864494795)) (node (lf 65920747) (lf 11427307333644) (lf 65920747) (lf 65920747))) (node (node (lf 41754251) (lf 199017) (lf 7331430812122168) (lf 41754251)) (node (lf 25683650199) (lf 33331146796) (lf 25683650199) (lf 25683650199)) (node (lf 32401365649) (lf 15349713500174) (lf 32401365649) (lf 32401365649)) (node (lf 63299305) (lf 17620136927244) (lf 63299305) (lf 63299305))) (node (node (lf 5155429569463331854) (lf 48842298) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697631) (lf 7189452882466846) (lf 8740697631) (lf 8740697631)) (node (lf 65385161) (lf 16797529598002) (lf 65385161) (lf 65385161)) (node (lf 33484559033) (lf 8316176089247764) (lf 33484559033) (lf 33484559033))) (node (node (lf 31317117577) (lf 17068653080640) (lf 31317117577) (lf 31317117577)) (node (lf 28642216581) (lf 7260785578898476) (lf 28642216581) (lf 28642216581)) (node (lf 28625477) (lf 8314800089090056) (lf 28625477) (lf 28625477)) (node (lf 13519680637550656) (lf 8175715625236516) (lf 13519680637550656) (lf 13519680637550656)))) (node (node (node (lf 27015844487) (lf 215361) (lf 8597928898754602) (lf 27015844487)) (node (lf 25146779283) (lf 8458012553416720) (lf 25146779283) (lf 25146779283)) (node (lf 6020685853485730830) (lf 8952252160589908) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63298277) (lf 15964957591564) (lf 63298277) (lf 63298277))) (node (node (lf 21242381) (lf 213361) (lf 8316593774820412) (lf 21242381)) (node (lf 31748649) (lf 32261070906) (lf 31748649) (lf 31748649)) (node (lf 109141) (lf 14524548673572) (lf 109141) (lf 109141)) (node (lf 64875251) (lf 8314800894396430) (lf 64875251) (lf 64875251))) (node (node (lf 85667) (lf 66684542) (lf 85667) (lf 85667)) (node (lf 50691743) (lf 7190827272011806) (lf 50691743) (lf 50691743)) (node (lf 17209720673434) (lf 16246165788732) (lf 17209720673434) (lf 17209720673434)) (node (lf 128755) (lf 8599300335509524) (lf 128755) (lf 128755))) (node (node (lf 88621) (lf 15421659725908) (lf 88621) (lf 88621)) (node (lf 14114132549) (lf 7191380249055286) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 8174474916549640) (lf 29151847) (lf 29151847)) (node (lf 34557248193) (lf 8177090014781476) (lf 34557248193) (lf 34557248193))))) (node (node (node (node (lf 83591) (lf 208141) (lf 6626916315456550) (lf 83591)) (node (lf 62216869) (lf 27418204176) (lf 62216869) (lf 62216869)) (node (lf 31329723081) (lf 8458018995867712) (lf 31329723081) (lf 31329723081)) (node (lf 6489131342348980264) (lf 7331286930716680) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 53302923) (lf 216399) (lf 8597655094587442) (lf 53302923)) (node (lf 30702137) (lf 27421874206) (lf 30702137) (lf 30702137)) (node (lf 15192072783) (lf 15352396292104) (lf 15192072783) (lf 15192072783)) (node (lf 66970351) (lf 12943168136204) (lf 66970351) (lf 66970351))) (node (node (lf 14433815) (lf 219519) (lf 9023992073611324) (lf 14433815)) (node (lf 25416263339) (lf 32265789516) (lf 25416263339) (lf 25416263339)) (node (lf 6165082517612825622) (lf 14525086070822) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 9023161265868814) (lf 33353271) (lf 33353271))) (node (node (lf 60649127) (lf 15419380383788) (lf 60649127) (lf 60649127)) (node (lf 11267803901884472) (lf 8742238190362654) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 34418834648) (lf 11700575672328) (lf 34418834648) (lf 34418834648)) (node (lf 34425395388) (lf 6907841270010916) (lf 34425395388) (lf 34425395388)))) (node (node (node (lf 18106885) (lf 197927) (lf 9020140830095398) (lf 18106885)) (node (lf 62740111) (lf 6766963657297936) (lf 62740111) (lf 62740111)) (node (lf 61707915) (lf 8742242753765440) (lf 61707915) (lf 61707915)) (node (lf 8742248285587624) (lf 8600947992350728) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 9505144613903882) (lf 211297) (lf 9023166097707058) (lf 9505144613903882)) (node (lf 5588619561984085014) (lf 32256352296) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32401366733) (lf 28374507532) (lf 32401366733) (lf 32401366733)) (node (lf 17343765097) (lf 14318905096204) (lf 17343765097) (lf 17343765097))) (node (node (lf 49100427) (lf 16514589712400) (lf 8389851421921360) (lf 49100427)) (node (lf 17070637) (lf 34154282096) (lf 17070637) (lf 17070637)) (node (lf 111193) (lf 17620550615082) (lf 111193) (lf 111193)) (node (lf 6777925770117435480) (lf 6626364143719444) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 44388005) (lf 13219146793018) (lf 44388005) (lf 44388005)) (node (lf 11428729413) (lf 7895340694935592) (lf 11428729413) (lf 11428729413)) (node (lf 120515) (lf 7328538151626760) (lf 120515) (lf 120515)) (node (lf 131713) (lf 9019453366887460) (lf 131713) (lf 131713)))) (node (node (node (lf 39657095) (lf 210231) (lf 6627329169190954) (lf 39657095)) (node (lf 50682513) (lf 7894100523119632) (lf 50682513) (lf 50682513)) (node (lf 27971130564) (lf 8459669873934412) (lf 27971130564) (lf 27971130564)) (node (lf 61707947) (lf 13076581066764) (lf 61707947) (lf 61707947))) (node (node (lf 54337159) (lf 209257) (lf 8317005554812984) (lf 54337159)) (node (lf 8668024526163094) (lf 27428165686) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32405562001) (lf 14523739169812) (lf 32405562001) (lf 32405562001)) (node (lf 32408720081) (lf 16386939738124) (lf 32408720081) (lf 32408720081))) (node (node (lf 15281266961550) (lf 52528712) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062723103) (lf 6556821374921758) (lf 17062723103) (lf 17062723103)) (node (lf 63051) (lf 14525359225912) (lf 63051) (lf 63051)) (node (lf 34559341241) (lf 6909076073117716) (lf 34559341241) (lf 34559341241))) (node (node (lf 31321313929) (lf 14045667956808) (lf 31321313929) (lf 31321313929)) (node (lf 8036632260609156) (lf 8458291189422124) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 26511909) (lf 6274243931687944) (lf 26511909) (lf 26511909)) (node (lf 67501761) (lf 9020140561659940) (lf 67501761) (lf 67501761)))) (node (node (node (lf 27022135941) (lf 198981) (lf 8317003675764778) (lf 27022135941)) (node (lf 16655125669538) (lf 8458287431325712) (lf 16655125669538) (lf 16655125669538)) (node (lf 32132931215) (lf 8742247048732768) (lf 32132931215) (lf 32132931215)) (node (lf 62245581) (lf 17614231324684) (lf 62245581) (lf 62245581))) (node (node (lf 54862479) (lf 219505) (lf 8176268602279996) (lf 54862479)) (node (lf 33468804777) (lf 27430787136) (lf 33468804777) (lf 33468804777)) (node (lf 6128138514200037396) (lf 15349719267364) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8813030826419378) (lf 8314938333350926) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11817509) (lf 13426109218846) (lf 11817509) (lf 11817509)) (node (lf 50165407) (lf 8457464676646942) (lf 50165407) (lf 50165407)) (node (lf 49759) (lf 16247776925758) (lf 49759) (lf 49759)) (node (lf 66975467) (lf 9023436949084180) (lf 66975467) (lf 66975467))) (node (node (lf 8199099917) (lf 16522790363232) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877872708) (lf 7261199774810170) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64869095) (lf 6626912288924680) (lf 64869095) (lf 64869095)) (node (lf 199939) (lf 9021514951204900) (lf 199939) (lf 199939)))))) (node (node (node (node (node (lf 5637) (lf 209815) (lf 8390120394250276) (lf 5637)) (node (lf 14641547789) (lf 17487002139760) (lf 14641547789) (lf 14641547789)) (node (lf 31325523653) (lf 8950049647657018) (lf 31325523653) (lf 31325523653)) (node (lf 64868007) (lf 9019449608791048) (lf 64868007) (lf 64868007))) (node (node (lf 13766479907972) (lf 211273) (lf 8390121199556650) (lf 13766479907972)) (node (lf 14968357) (lf 8741136799678480) (lf 14968357) (lf 14968357)) (node (lf 8389164252632206) (lf 14519709476872) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17075330663) (lf 12254897001484) (lf 17075330663) (lf 17075330663))) (node (node (lf 39660179) (lf 215971) (lf 8388199470112828) (lf 39660179)) (node (lf 17068248624296) (lf 33336389696) (lf 17068248624296) (lf 17068248624296)) (node (lf 16796599297220) (lf 15352403632164) (lf 16796599297220) (lf 16796599297220)) (node (lf 65399525) (lf 8315762967077902) (lf 65399525) (lf 65399525))) (node (node (lf 8033879178167428) (lf 17064349200414) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66944671) (lf 8458014432464926) (lf 66944671) (lf 66944671)) (node (lf 114383) (lf 17620557430852) (lf 114383) (lf 114383)) (node (lf 67499757) (lf 6626091413294116) (lf 67499757) (lf 67499757)))) (node (node (node (lf 99987) (lf 208143) (lf 6627328632320038) (lf 99987)) (node (lf 97963) (lf 33323806736) (lf 97963) (lf 97963)) (node (lf 8177095005538440) (lf 8739768852584512) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481412297) (lf 9020136803563528) (lf 33481412297) (lf 33481412297))) (node (node (lf 9432437527680004) (lf 212309) (lf 8597929972496434) (lf 9432437527680004)) (node (lf 30702117) (lf 33327476766) (lf 30702117) (lf 30702117)) (node (lf 10891858449) (lf 29973563404) (lf 10891858449) (lf 10891858449)) (node (lf 66969319) (lf 12943973445644) (lf 66969319) (lf 66969319))) (node (node (lf 48049799) (lf 42803216) (lf 9023167708319806) (lf 48049799)) (node (lf 25145726619) (lf 32266313806) (lf 25145726619) (lf 25145726619)) (node (lf 111255) (lf 14524550246442) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 6485214337452052) (lf 66973427) (lf 66973427))) (node (node (lf 5513169417) (lf 17477875334188) (lf 5513169417) (lf 5513169417)) (node (lf 50690745) (lf 7050091124785192) (lf 50690745) (lf 50690745)) (node (lf 6381115388755739682) (lf 13487288883208) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 6886012574028586078) (lf 8596691142857764) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 51718789) (lf 216361) (lf 8389845784776742) (lf 51718789)) (node (lf 88721) (lf 8737288508952592) (lf 88721) (lf 88721)) (node (lf 14651005453) (lf 8458294947518536) (lf 14651005453) (lf 14651005453)) (node (lf 29153899) (lf 11289062546444) (lf 29153899) (lf 29153899))) (node (node (lf 27821153931) (lf 220075) (lf 6697974670850104) (lf 27821153931)) (node (lf 33200369331) (lf 25814925356) (lf 33200369331) (lf 33200369331)) (node (lf 32405562063) (lf 32807643148) (lf 32405562063) (lf 32405562063)) (node (lf 12956660217204816) (lf 17617452562444) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 96410) (lf 44074536) (lf 8601235755161704) (lf 96410)) (node (lf 49641133) (lf 7892865451577374) (lf 49641133) (lf 49641133)) (node (lf 31769177) (lf 14525357653042) (lf 31769177) (lf 31769177)) (node (lf 33485089465) (lf 7330601346556948) (lf 33485089465) (lf 33485089465))) (node (node (lf 31321313959) (lf 17479754382394) (lf 31321313959) (lf 31321313959)) (node (lf 5840189336935760900) (lf 8741140020903976) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8530729332999330) (lf 5992631513925640) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17347437121) (lf 8316178236731428) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 70153) (lf 212283) (lf 9019866489057322) (lf 70153)) (node (lf 63263377) (lf 7894512839983120) (lf 63263377) (lf 63263377)) (node (lf 10892381711) (lf 7895895551027278) (lf 10892381711) (lf 10892381711)) (node (lf 12814822679300172) (lf 11704333781004) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 4464141) (lf 201071) (lf 9023166903013432) (lf 4464141)) (node (lf 14970409) (lf 34139077686) (lf 14970409) (lf 14970409)) (node (lf 8459670569717904) (lf 16246155302932) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 34557252305) (lf 7328538956933134) (lf 34557252305) (lf 34557252305))) (node (node (lf 25461265) (lf 58803808) (lf 25461265) (lf 25461265)) (node (lf 11193036841708574) (lf 7049677465744414) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 114331) (lf 15971286831160) (lf 114331) (lf 114331)) (node (lf 8777846451450040) (lf 9020138414176276) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 10492233063875594) (lf 17069324955720) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 54366919) (lf 8953346303516716) (lf 54366919) (lf 54366919)) (node (lf 64346853) (lf 8314937528044552) (lf 64346853) (lf 64346853)) (node (lf 67498721) (lf 8598065532402724) (lf 67498721) (lf 67498721))))) (node (node (node (node (lf 69253) (lf 201993) (lf 9023576535522340) (lf 69253)) (node (lf 45438629) (lf 21244165136) (lf 45438629) (lf 45438629)) (node (lf 31325523593) (lf 8952248670928954) (lf 31325523593) (lf 31325523593)) (node (lf 15194181161) (lf 7331012052807688) (lf 15194181161) (lf 15194181161))) (node (node (lf 3938827) (lf 211277) (lf 9023989657692202) (lf 3938827)) (node (lf 16016917) (lf 8953892301238288) (lf 16016917) (lf 16016917)) (node (lf 10892384841) (lf 14522662278152) (lf 10892384841) (lf 10892384841)) (node (lf 12885191691914318) (lf 14316489167884) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 47003283) (lf 201607) (lf 8389848737566780) (lf 47003283)) (node (lf 8471737899) (lf 28506630216) (lf 8471737899) (lf 8471737899)) (node (lf 45639) (lf 16383598451748) (lf 45639) (lf 45639)) (node (lf 17075377129684) (lf 6909075267811342) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 10351222039006754) (lf 14044989790248) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17331158589) (lf 8458289310373918) (lf 17331158589) (lf 17331158589)) (node (lf 33866333) (lf 17620560576592) (lf 33866333) (lf 33866333)) (node (lf 65919677) (lf 8385310030842916) (lf 65919677) (lf 65919677)))) (node (node (node (lf 5509637) (lf 218399) (lf 6697972254930982) (lf 5509637)) (node (lf 85647) (lf 6766276462525456) (lf 85647) (lf 85647)) (node (lf 104011) (lf 7895893671979072) (lf 104011) (lf 104011)) (node (lf 33481411241) (lf 8316999112361992) (lf 33481411241) (lf 33481411241))) (node (node (lf 9434640309031940) (lf 214359) (lf 8598067411450930) (lf 9434640309031940)) (node (lf 10844766130423828) (lf 25008567336) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 15192072777) (lf 29977240588) (lf 15192072777) (lf 15192072777)) (node (lf 123505) (lf 15967641956364) (lf 123505) (lf 123505))) (node (node (lf 79507) (lf 12803737941008) (lf 8317831799152708) (lf 79507)) (node (lf 8809175004832922) (lf 32267886676) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114375) (lf 14526160865322) (lf 114375) (lf 114375)) (node (lf 64868023) (lf 8174064210298900) (lf 64868023) (lf 64868023))) (node (node (lf 14103629321) (lf 15417633194038) (lf 14103629321) (lf 14103629321)) (node (lf 17618139969720) (lf 8457466018824232) (lf 17618139969720) (lf 17618139969720)) (node (lf 117443) (lf 17610473216008) (lf 117443) (lf 117443)) (node (lf 6885977045520137278) (lf 6697284791723044) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 3936775) (lf 207147) (lf 9023989120821286) (lf 3936775)) (node (lf 123561) (lf 7048713514014736) (lf 123561) (lf 123561)) (node (lf 5984586550283113484) (lf 8740319682144328) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65919723) (lf 14312731057164) (lf 65919723) (lf 65919723))) (node (node (lf 41755279) (lf 202083) (lf 8386824543696952) (lf 41755279)) (node (lf 24878337687) (lf 28499290156) (lf 24878337687) (lf 24878337687)) (node (lf 28105347729) (lf 15346492262414) (lf 28105347729) (lf 28105347729)) (node (lf 63299309) (lf 15970863194124) (lf 63299309) (lf 63299309))) (node (node (lf 8140303) (lf 51206188) (lf 8140303) (lf 8140303)) (node (lf 96941) (lf 6415396690745374) (lf 96941) (lf 96941)) (node (lf 65385173) (lf 16246163167282) (lf 65385173) (lf 65385173)) (node (lf 34559355625) (lf 6627326216400916) (lf 34559355625) (lf 34559355625))) (node (node (lf 61166245) (lf 16518487007296) (lf 61166245) (lf 61166245)) (node (lf 30791799493) (lf 6556823253969964) (lf 30791799493) (lf 30791799493)) (node (lf 27576901) (lf 6907425195051016) (lf 27576901) (lf 27576901)) (node (lf 17345856065) (lf 6697971986495524) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 4758337232222555140) (lf 201023) (lf 8175716430542890) (lf 4758337232222555140)) (node (lf 15494707) (lf 7191375148781584) (lf 15494707) (lf 15494707)) (node (lf 6020685853485732934) (lf 8742244632813646) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63298283) (lf 13078728558604) (lf 63298283) (lf 63298283))) (node (node (lf 21242383) (lf 207215) (lf 9023991536740408) (lf 21242383)) (node (lf 16255315497) (lf 27697650746) (lf 16255315497) (lf 16255315497)) (node (lf 108227) (lf 15347303339044) (lf 108227) (lf 108227)) (node (lf 9023792654438608) (lf 6625951021549582) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 22051) (lf 65095288) (lf 22051) (lf 22051)) (node (lf 50691767) (lf 8457052359783454) (lf 50691767) (lf 50691767)) (node (lf 128715) (lf 16797531170872) (lf 128715) (lf 128715)) (node (lf 33355323) (lf 8317000722974740) (lf 33355323) (lf 33355323))) (node (node (lf 49108619) (lf 15420594372684) (lf 49108619) (lf 49108619)) (node (lf 54365831) (lf 7894517940256822) (lf 54365831) (lf 54365831)) (node (lf 64342693) (lf 6626362533106696) (lf 64342693) (lf 64342693)) (node (lf 67486401) (lf 8317002870458404) (lf 67486401) (lf 67486401))))) (node (node (node (node (lf 99973) (lf 199949) (lf 8315216432485414) (lf 99973)) (node (lf 31855040165) (lf 25002275856) (lf 31855040165) (lf 31855040165)) (node (lf 31329718981) (lf 7191381591232576) (lf 31329718981) (lf 31329718981)) (node (lf 15194165801) (lf 8597649457442824) (lf 15194165801) (lf 15194165801))) (node (node (lf 44899979) (lf 210255) (lf 8175442626375730) (lf 44899979)) (node (lf 30696981) (lf 25005945886) (lf 30696981) (lf 30696981)) (node (lf 13040393801) (lf 15349711927304) (lf 13040393801) (lf 13040393801)) (node (lf 34288819947) (lf 16790399767564) (lf 34288819947) (lf 34288819947))) (node (node (lf 55913093) (lf 213375) (lf 9023442317793340) (lf 55913093)) (node (lf 8471209515) (lf 34143796296) (lf 8471209515) (lf 8471209515)) (node (lf 60999) (lf 17620549042212) (lf 60999) (lf 60999)) (node (lf 33353331) (lf 9020137608869902) (lf 33353331) (lf 33353331))) (node (node (lf 48059047) (lf 13424770706476) (lf 48059047) (lf 48059047)) (node (lf 17070649) (lf 8459663699918878) (lf 17070649) (lf 17070649)) (node (lf 34553049809) (lf 17624990548084) (lf 34553049809) (lf 34553049809)) (node (lf 64346813) (lf 6485628801799204) (lf 64346813) (lf 64346813)))) (node (node (node (lf 9705989) (lf 202021) (lf 8316453383075878) (lf 9705989)) (node (lf 122511) (lf 8455126335372304) (lf 122511) (lf 122511)) (node (lf 53843595) (lf 8459668263321664) (lf 53843595) (lf 53843595)) (node (lf 32407655081) (lf 8599298724896776) (lf 32407655081) (lf 32407655081))) (node (node (lf 10611335695) (lf 215387) (lf 9021516830253106) (lf 10611335695)) (node (lf 8470687271) (lf 27692932136) (lf 8470687271) (lf 8470687271)) (node (lf 6056784125626454032) (lf 28369779724) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 17343766121) (lf 17616915689484) (lf 17343766121) (lf 17343766121))) (node (node (lf 41760395) (lf 14044983498768) (lf 8601230923323460) (lf 41760395)) (node (lf 17070651) (lf 33344778336) (lf 17070651) (lf 17070651)) (node (lf 102039) (lf 16247771682858) (lf 102039) (lf 102039)) (node (lf 17345866297) (lf 9018489146722324) (lf 17345866297) (lf 17345866297))) (node (node (lf 14107824649) (lf 17066900647990) (lf 14107824649) (lf 14107824649)) (node (lf 102083) (lf 7895065817026600) (lf 102083) (lf 102083)) (node (lf 118467) (lf 5780425768183816) (lf 118467) (lf 118467)) (node (lf 9024756338244798) (lf 8315765919867940) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 39654023) (lf 202035) (lf 8315766725174314) (lf 39654023)) (node (lf 50682537) (lf 6767925729979408) (lf 50682537) (lf 50682537)) (node (lf 31863445189) (lf 8742243827507272) (lf 31863445189) (lf 31863445189)) (node (lf 62772939) (lf 11702186289164) (lf 62772939) (lf 62772939))) (node (node (lf 27824823947) (lf 201065) (lf 8175855748545592) (lf 27824823947)) (node (lf 33201942195) (lf 34136456236) (lf 33201942195) (lf 33201942195)) (node (lf 32405562057) (lf 14521860114452) (lf 32405562057) (lf 32405562057)) (node (lf 67494639) (lf 16248963387404) (lf 67494639) (lf 67494639))) (node (node (lf 15277104901262) (lf 51213370) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062723131) (lf 7893140329486366) (lf 17062723131) (lf 17062723131)) (node (lf 47691) (lf 17620552712242) (lf 47691) (lf 47691)) (node (lf 33484550841) (lf 8597651068055572) (lf 33484550841) (lf 33484550841))) (node (node (lf 48583305) (lf 17480559688768) (lf 48583305) (lf 48583305)) (node (lf 8036632798268098) (lf 8457054238831660) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625445) (lf 8385168833792008) (lf 28625445) (lf 28625445)) (node (lf 67501817) (lf 8316453114640420) (lf 67501817) (lf 67501817)))) (node (node (node (lf 27022135943) (lf 217409) (lf 9020141366966314) (lf 27022135943)) (node (lf 32664022707) (lf 8950593766330384) (lf 32664022707) (lf 32664022707)) (node (lf 28105873095) (lf 8742245438120020) (lf 28105873095) (lf 28105873095)) (node (lf 63298253) (lf 16239836547084) (lf 63298253) (lf 63298253))) (node (node (lf 21242377) (lf 215409) (lf 8598068753628220) (lf 21242377)) (node (lf 16257413673) (lf 33334816826) (lf 16257413673) (lf 16257413673)) (node (lf 15726848581) (lf 15349182394404) (lf 15726848581) (lf 15726848581)) (node (lf 64349875) (lf 8596275873204238) (lf 64349875) (lf 64349875))) (node (node (lf 87715) (lf 12803741611038) (lf 87715) (lf 87715)) (node (lf 66945727) (lf 7261196016713758) (lf 66945727) (lf 66945727)) (node (lf 25475669) (lf 16247776401468) (lf 25475669) (lf 25475669)) (node (lf 128747) (lf 8319474624155668) (lf 128747) (lf 128747))) (node (node (lf 8199099941) (lf 15421668114516) (lf 8199099941) (lf 8199099941)) (node (lf 10890807817) (lf 8458429970553910) (lf 10890807817) (lf 10890807817)) (node (lf 27577895) (lf 8315212405953544) (lf 27577895) (lf 27577895)) (node (lf 9059871722946752) (lf 8317827504185380) (lf 9059871722946752) (lf 9059871722946752))))) (node (node (node (node (lf 99975) (lf 197903) (lf 8175028698899494) (lf 99975)) (node (lf 62225069) (lf 27686640656) (lf 62225069) (lf 62225069)) (node (lf 31327621769) (lf 8739493974675520) (lf 31327621769) (lf 31327621769)) (node (lf 6489412817325690920) (lf 8175711867140104) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 13904191757451) (lf 218447) (lf 9019867562799154) (lf 13904191757451)) (node (lf 14961173) (lf 27690310686) (lf 14961173) (lf 14961173)) (node (lf 13040393745) (lf 15972884860936) (lf 13040393745) (lf 13040393745)) (node (lf 63299279) (lf 14317562913804) (lf 63299279) (lf 63299279))) (node (node (lf 41758355) (lf 221567) (lf 8317006360119358) (lf 41758355)) (node (lf 25416263323) (lf 33339535436) (lf 25416263323) (lf 25416263323)) (node (lf 111315) (lf 15349719791654) (lf 111315) (lf 111315)) (node (lf 65400563) (lf 8601223675566094) (lf 65400563) (lf 65400563))) (node (node (lf 31052353159) (lf 16515802652716) (lf 31052353159) (lf 31052353159)) (node (lf 25954187961) (lf 8953344424468510) (lf 25954187961) (lf 25954187961)) (node (lf 34418834640) (lf 12250333583368) (lf 34418834640) (lf 34418834640)) (node (lf 33618516156) (lf 7330053738222628) (lf 33618516156) (lf 33618516156)))) (node (node (node (lf 39129733) (lf 200999) (lf 8316590822030374) (lf 39129733)) (node (lf 62738063) (lf 7048438636105744) (lf 62738063) (lf 62738063)) (node (lf 8247326714725514) (lf 8953348987871296) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8460291869348008) (lf 9023160460562440) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 9505144613903878) (lf 213345) (lf 8601228507404338) (lf 9505144613903878)) (node (lf 5588619561848556566) (lf 33330098216) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 28105874065) (lf 31193878540) (lf 28105874065) (lf 28105874065)) (node (lf 15195230801) (lf 15968178829324) (lf 15195230801) (lf 15195230801))) (node (node (lf 49624725) (lf 16518884679696) (lf 9023170124238928) (lf 49624725)) (node (lf 21723960603692) (lf 34156379256) (lf 21723960603692) (lf 21723960603692)) (node (lf 25473621) (lf 17622161227818) (lf 25473621) (lf 25473621)) (node (lf 6777925770117435448) (lf 8315214016566292) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 22726658697) (lf 15419384053818) (lf 22726658697) (lf 22726658697)) (node (lf 13576213061) (lf 8458290652551208) (lf 13576213061) (lf 13576213061)) (node (lf 120483) (lf 8313700577454088) (lf 120483) (lf 120483)) (node (lf 17347441265) (lf 6627328363884580) (lf 17347441265) (lf 17347441265)))) (node (node (node (lf 52240007) (lf 213303) (lf 6908804147998762) (lf 52240007)) (node (lf 63275693) (lf 8457050480735248) (lf 63275693) (lf 63275693)) (node (lf 31730014922) (lf 8741144852742220) (lf 31730014922) (lf 31730014922)) (node (lf 8812479994762410) (lf 14313536366604) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 54345359) (lf 199021) (lf 9020693001832504) (lf 54345359)) (node (lf 8668436978551958) (lf 28501911606) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8459670569720008) (lf 14525081352212) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 63298281) (lf 16799258171404) (lf 63298281) (lf 63298281))) (node (node (lf 7824008685366414) (lf 53560908) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471211551) (lf 6767927609027614) (lf 8471211551) (lf 8471211551)) (node (lf 6237280849675981850) (lf 15349992946744) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33481405113) (lf 7331288541329428) (lf 33481405113) (lf 33481405113))) (node (node (lf 8175441434724488) (lf 14183106911304) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8036632797480068) (lf 8739766168229932) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62247653) (lf 6485350165793800) (lf 62247653) (lf 62247653)) (node (lf 34560930545) (lf 7331428127767588) (lf 34560930545) (lf 34560930545)))) (node (node (node (lf 27022140041) (lf 200005) (lf 9020691122784298) (lf 27022140041)) (node (lf 16654588003474) (lf 7895474912664592) (lf 16654588003474) (lf 16654588003474)) (node (lf 32132404879) (lf 8953353282838624) (lf 32132404879) (lf 32132404879)) (node (lf 62245549) (lf 12666678561804) (lf 62245549) (lf 62245549))) (node (node (lf 54862473) (lf 203659) (lf 8317006091683900) (lf 54862473)) (node (lf 25818393768) (lf 27699223616) (lf 25818393768) (lf 25818393768)) (node (lf 6128983214411523092) (lf 14525353983012) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125557) (lf 6485625849009166) (lf 125557) (lf 125557))) (node (node (lf 11815429) (lf 13770109259806) (lf 11815429) (lf 11815429)) (node (lf 66944699) (lf 8738939655454750) (lf 66944699) (lf 66944699)) (node (lf 48719) (lf 17622166470718) (lf 48719) (lf 48719)) (node (lf 66975419) (lf 9023986704902164) (lf 66975419) (lf 66975419))) (node (node (lf 14645746219) (lf 17072546181216) (lf 14645746219) (lf 14645746219)) (node (lf 5911824443228325896) (lf 7472306008916026) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61198023) (lf 7330599735944200) (lf 61198023) (lf 61198023)) (node (lf 201607) (lf 8319476771639332) (lf 201607) (lf 201607)))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 8601226628356132) (lf 5639)) (node (lf 14645746189) (lf 17487010528368) (lf 14645746189) (lf 14645746189)) (node (lf 27030030985) (lf 8740317803096122) (lf 27030030985) (lf 27030030985)) (node (lf 60657319) (lf 6627324605788168) (lf 60657319) (lf 60657319))) (node (node (lf 13766481744518) (lf 213321) (lf 8601227433662506) (lf 13766481744518)) (node (lf 14968341) (lf 8952243033784336) (lf 14968341) (lf 14968341)) (node (lf 8389164252630158) (lf 14521856968712) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330639) (lf 12667215434764) (lf 17075330639) (lf 17075330639))) (node (node (lf 40708755) (lf 217465) (lf 8599305704218684) (lf 40708755)) (node (lf 33336423080) (lf 34141699136) (lf 33336423080) (lf 33336423080)) (node (lf 14872050501780) (lf 15972892200996) (lf 14872050501780) (lf 14872050501780)) (node (lf 65399509) (lf 6627325411094542) (lf 65399509) (lf 65399509))) (node (node (lf 15690632610948) (lf 17068644167710) (lf 15690632610948) (lf 15690632610948)) (node (lf 8950050334534814) (lf 8739489411272734) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 130783) (lf 15971293122640) (lf 130783) (lf 130783)) (node (lf 67499709) (lf 7329778860313636) (lf 67499709) (lf 67499709)))) (node (node (node (lf 6836920372497540) (lf 210207) (lf 8175441015762982) (lf 6836920372497540)) (node (lf 87695) (lf 34129116176) (lf 87695) (lf 87695)) (node (lf 8177644761352328) (lf 8950875086690368) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481412265) (lf 7331424369671176) (lf 33481412265) (lf 33481412265))) (node (node (lf 9434636550935556) (lf 217429) (lf 9020142440708146) (lf 9434636550935556)) (node (lf 30702101) (lf 34132786206) (lf 30702101) (lf 30702101)) (node (lf 15192072781) (lf 28364526604) (lf 15192072781) (lf 15192072781)) (node (lf 62770895) (lf 13081412923404) (lf 62770895) (lf 62770895))) (node (node (lf 79387) (lf 51191824) (lf 9023442586228798) (lf 79387)) (node (lf 33737762475) (lf 33340059726) (lf 33737762475) (lf 33737762475)) (node (lf 108231) (lf 14525087119402) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 6625951826855956) (lf 64874167) (lf 64874167))) (node (node (lf 14103629349) (lf 17480964701228) (lf 14103629349) (lf 14103629349)) (node (lf 34544646841) (lf 7190828614189096) (lf 34544646841) (lf 34544646841)) (node (lf 118501) (lf 14311925749768) (lf 118501) (lf 118501)) (node (lf 6886012574028577854) (lf 9018903611069476) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 51726981) (lf 197931) (lf 8600952018882598) (lf 51726981)) (node (lf 123565) (lf 8948394743058448) (lf 123565) (lf 123565)) (node (lf 14649952781) (lf 7895482428857416) (lf 14649952781) (lf 14649952781)) (node (lf 28628523) (lf 11701380979724) (lf 28628523) (lf 28628523))) (node (node (lf 21378702983) (lf 221537) (lf 7331293373167672) (lf 21378702983)) (node (lf 25684176551) (lf 26888671276) (lf 25684176551) (lf 25684176551)) (node (lf 30253883025) (lf 34415116300) (lf 30253883025) (lf 30253883025)) (node (lf 12956660216680528) (lf 16243326221324) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 49362068) (lf 45111331) (lf 9023448223373416) (lf 49362068)) (node (lf 49641133) (lf 8455815409192990) (lf 49641133) (lf 49641133)) (node (lf 31765065) (lf 15349991373874) (lf 31765065) (lf 31765065)) (node (lf 34559356649) (lf 8315763772384276) (lf 34559356649) (lf 34559356649))) (node (node (lf 31317118601) (lf 14044996081728) (lf 31317118601) (lf 31317118601)) (node (lf 28642218693) (lf 8952246255009832) (lf 28642218693) (lf 28642218693)) (node (lf 117349) (lf 6274106492733448) (lf 117349) (lf 117349)) (node (lf 17347428929) (lf 8386546981433380) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 9808650761) (lf 198973) (lf 6697972791801898) (lf 9808650761)) (node (lf 63275665) (lf 8457462797598736) (lf 63275665) (lf 63275665)) (node (lf 14919441935) (lf 8740320487450702) (lf 14919441935) (lf 14919441935)) (node (lf 12814822679300140) (lf 12254091692044) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 10876100109) (lf 203119) (lf 8390123078604856) (lf 10876100109)) (node (lf 31748663) (lf 25818595386) (lf 31748663) (lf 31748663)) (node (lf 8459670569193616) (lf 14522132745252) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 67494633) (lf 8313701382760462) (lf 67494633) (lf 67494633))) (node (node (lf 38671498256) (lf 58820192) (lf 38671498256) (lf 38671498256)) (node (lf 25954186935) (lf 7190414955148318) (lf 25954186935) (lf 25954186935)) (node (lf 108235) (lf 16246164740152) (lf 108235) (lf 108235)) (node (lf 9024343482937528) (lf 8316588406111252) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 5372024290913567754) (lf 17481641819208) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60658375) (lf 8953896059334700) (lf 60658375) (lf 60658375)) (node (lf 62245573) (lf 8385306272746504) (lf 62245573) (lf 62245573)) (node (lf 67498689) (lf 9020278000614436) (lf 67498689) (lf 67498689))))) (node (node (node (node (lf 71301) (lf 206089) (lf 9023988852385828) (lf 71301)) (node (lf 49633963) (lf 22586347536) (lf 49633963) (lf 49633963)) (node (lf 29180138181) (lf 8742241948459066) (lf 29180138181) (lf 29180138181)) (node (lf 16270021221) (lf 8175436989231112) (lf 16270021221) (lf 16270021221))) (node (node (lf 11278859) (lf 212301) (lf 6627330242932786) (lf 11278859)) (node (lf 30702131) (lf 22590017566) (lf 30702131) (lf 30702131)) (node (lf 13040393805) (lf 14523736024072) (lf 13040393805) (lf 13040393805)) (node (lf 12886153900119118) (lf 15965762901004) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 76309) (lf 213919) (lf 9023167439884348) (lf 76309)) (node (lf 8202774059) (lf 30117249096) (lf 8202774059) (lf 8202774059)) (node (lf 61017) (lf 16385209064484) (lf 61017) (lf 61017)) (node (lf 126583) (lf 7331287736023054) (lf 126583) (lf 126583))) (node (node (lf 10351220159693830) (lf 15415754145832) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17071673) (lf 7895476791712798) (lf 17071673) (lf 17071673)) (node (lf 33866329) (lf 16799283079276) (lf 33866329) (lf 33866329)) (node (lf 67496685) (lf 8596416264948772) (lf 67496685) (lf 67496685)))) (node (node (node (lf 9703941) (lf 203041) (lf 6909078489036838) (lf 9703941)) (node (lf 122535) (lf 7188488930737168) (lf 122535) (lf 122535)) (node (lf 20748875) (lf 8458843629594688) (lf 20748875) (lf 20748875)) (node (lf 31332864681) (lf 8177086256685064) (lf 31332864681) (lf 31332864681))) (node (node (lf 9434640309819908) (lf 218455) (lf 9020279879662642) (lf 9434640309819908)) (node (lf 93751) (lf 25813876776) (lf 93751) (lf 93751)) (node (lf 13040390673) (lf 28368203788) (lf 13040390673) (lf 13040390673)) (node (lf 15195757161) (lf 16242520911884) (lf 15195757161) (lf 15195757161))) (node (node (lf 79499) (lf 13216054804496) (lf 9021519246172228) (lf 79499)) (node (lf 8809175004828826) (lf 33341632596) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 126687) (lf 14527771484202) (lf 126687) (lf 126687)) (node (lf 8953906156129462) (lf 8314801699702804) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7661177353) (lf 15419383005238) (lf 7661177353) (lf 7661177353)) (node (lf 99907) (lf 8738940997632040) (lf 99907) (lf 99907)) (node (lf 117411) (lf 6483700898339848) (lf 117411) (lf 117411)) (node (lf 34560925375) (lf 6908391025828900) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 10228231) (lf 208171) (lf 6486179362923562) (lf 10228231)) (node (lf 98961) (lf 7189451003418640) (lf 98961) (lf 98961)) (node (lf 5984586550283110412) (lf 8459669337063496) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62248651) (lf 16236883745804) (lf 62248651) (lf 62248651))) (node (node (lf 27824824975) (lf 207203) (lf 8597930777802808) (lf 27824824975)) (node (lf 33200369319) (lf 30109909036) (lf 33200369319) (lf 33200369319)) (node (lf 32405562061) (lf 14522663851022) (lf 32405562061) (lf 32405562061)) (node (lf 34557255401) (lf 16245742149644) (lf 34557255401) (lf 34557255401))) (node (node (lf 8138255) (lf 47793718) (lf 8138255) (lf 8138255)) (node (lf 97855) (lf 6556134180149278) (lf 97855) (lf 97855)) (node (lf 59093705) (lf 16247773780018) (lf 59093705) (lf 59093705)) (node (lf 34559355577) (lf 6697694961102868) (lf 34559355577) (lf 34559355577))) (node (node (lf 24874666633) (lf 16518473614912) (lf 24874666633) (lf 24874666633)) (node (lf 28641168005) (lf 7190141956287532) (lf 28641168005) (lf 28641168005)) (node (lf 27576869) (lf 7329637663262728) (lf 27576869) (lf 27576869)) (node (lf 17343758913) (lf 6909078220601380) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 9293627404848132) (lf 209815) (lf 8316453919946794) (lf 9293627404848132)) (node (lf 15492627) (lf 7261743893483536) (lf 15492627) (lf 15492627)) (node (lf 6020121941324106766) (lf 8953350866919502) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248653) (lf 13491046991884) (lf 62248653) (lf 62248653))) (node (node (lf 4463113) (lf 209263) (lf 7331431348993084) (lf 4463113)) (node (lf 17068585) (lf 28502960186) (lf 17068585) (lf 17068585)) (node (lf 124627) (lf 14523743364132) (lf 124627) (lf 124627)) (node (lf 124531) (lf 6696319766251534) (lf 124531) (lf 124531))) (node (node (lf 26147) (lf 65111672) (lf 26147) (lf 26147)) (node (lf 25954184863) (lf 8949633572697118) (lf 25954184863) (lf 25954184863)) (node (lf 104091) (lf 17620554285112) (lf 104091) (lf 104091)) (node (lf 32302651) (lf 9020688169994260) (lf 32302651) (lf 32302651))) (node (node (lf 61699755) (lf 16520106008652) (lf 61699755) (lf 61699755)) (node (lf 8106588688450694) (lf 8738942876680246) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60132005) (lf 6907837511914504) (lf 60132005) (lf 60132005)) (node (lf 34559353569) (lf 8387371615160356) (lf 34559353569) (lf 34559353569))))) (node (node (node (node (lf 71303) (lf 203021) (lf 9018903879504934) (lf 71303)) (node (lf 31859235499) (lf 25807585296) (lf 31859235499) (lf 31859235499)) (node (lf 29178038921) (lf 7261750335934528) (lf 29178038921) (lf 29178038921)) (node (lf 16267907625) (lf 9019861925654536) (lf 16267907625) (lf 16267907625))) (node (node (lf 53288587) (lf 213327) (lf 8316180115779634) (lf 53288587)) (node (lf 16020005) (lf 25811255326) (lf 16020005) (lf 16020005)) (node (lf 15187877449) (lf 14526151952392) (lf 15187877449) (lf 15187877449)) (node (lf 34288819943) (lf 17615036634124) (lf 34288819943) (lf 34288819943))) (node (node (lf 28493292676) (lf 215423) (lf 8601367288536124) (lf 28493292676)) (node (lf 5660817894048293914) (lf 28507678796) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 36375) (lf 17622159654948) (lf 36375) (lf 36375)) (node (lf 31254071) (lf 8319473818849294) (lf 31254071) (lf 31254071))) (node (node (lf 24606232199) (lf 12804950881324) (lf 24606232199) (lf 24606232199)) (node (lf 33849917) (lf 8741138678726686) (lf 33849917) (lf 33849917)) (node (lf 17622443339984) (lf 17624993693812) (lf 17622443339984) (lf 17622443339984)) (node (lf 34425399532) (lf 6626366291203108) (lf 34425399532) (lf 34425399532)))) (node (node (node (lf 18094597) (lf 207141) (lf 8386822127777830) (lf 18094597)) (node (lf 50157199) (lf 8736601314180112) (lf 50157199) (lf 50157199)) (node (lf 61710027) (lf 8741143242129472) (lf 61710027) (lf 61710027)) (node (lf 33481396905) (lf 9021511193108488) (lf 33481396905) (lf 33481396905))) (node (node (lf 9501844199707654) (lf 218459) (lf 8319478650687538) (lf 9501844199707654)) (node (lf 8470160935) (lf 28498241576) (lf 8470160935) (lf 8470160935)) (node (lf 28105874121) (lf 29980392460) (lf 28105874121) (lf 28105874121)) (node (lf 15195755089) (lf 13081949796364) (lf 15195755089) (lf 15195755089))) (node (node (lf 49102491) (lf 15415078076432) (lf 9023993147353156) (lf 49102491)) (node (lf 8740173357) (lf 34150087776) (lf 8740173357) (lf 8740173357)) (node (lf 126615) (lf 16383600024618) (lf 126615) (lf 126615)) (node (lf 16271069753) (lf 8314939138657300) (lf 16271069753) (lf 16271069753))) (node (node (lf 10421728490834980) (lf 17068650459190) (lf 10421728490834980) (lf 10421728490834980)) (node (lf 104131) (lf 8458015774642216) (lf 104131) (lf 104131)) (node (lf 118435) (lf 6273006981097480) (lf 118435) (lf 118435)) (node (lf 9024755801373886) (lf 8386134664569892) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 43848327) (lf 217397) (lf 8597241703982122) (lf 43848327)) (node (lf 45437585) (lf 6768200607888400) (lf 45437585) (lf 45437585)) (node (lf 31864494789) (lf 7895482965728332) (lf 31864494789) (lf 31864494789)) (node (lf 62772907) (lf 12664262633484) (lf 62772907) (lf 62772907))) (node (node (lf 54337163) (lf 202089) (lf 8316593237949496) (lf 54337163)) (node (lf 6697699689188502) (lf 25817546806) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 30253879953) (lf 14522128550932) (lf 30253879953) (lf 30253879953)) (node (lf 63299281) (lf 16798721298444) (lf 63299281) (lf 63299281))) (node (node (lf 15281266963606) (lf 50415168) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740695583) (lf 8456090287101982) (lf 8740695583) (lf 8740695583)) (node (lf 42571) (lf 17622163324978) (lf 42571) (lf 42571)) (node (lf 34559349465) (lf 9019863536267284) (lf 34559349465) (lf 34559349465))) (node (node (lf 61174441) (lf 17480549959232) (lf 61174441) (lf 61174441)) (node (lf 7473132551373956) (lf 7191378906877996) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722629) (lf 8596275067897864) (lf 30722629) (lf 30722629)) (node (lf 67501809) (lf 8386821859342372) (lf 67501809) (lf 67501809)))) (node (node (node (lf 22720877189) (lf 220481) (lf 8316591358901290) (lf 22720877189)) (node (lf 32662972051) (lf 7262018771392528) (lf 32662972051) (lf 32662972051)) (node (lf 32132931275) (lf 8953351672225876) (lf 32132931275) (lf 32132931275)) (node (lf 63298221) (lf 16377276024844) (lf 63298221) (lf 63298221))) (node (node (lf 38084233) (lf 216433) (lf 9020281221839932) (lf 38084233)) (node (lf 25952612009) (lf 34140126266) (lf 25952612009) (lf 25952612009)) (node (lf 15725791765) (lf 12941295122468) (lf 15725791765) (lf 15725791765)) (node (lf 64874163) (lf 9018488341415950) (lf 64874163) (lf 64874163))) (node (node (lf 91811) (lf 13425303909406) (lf 91811) (lf 91811)) (node (lf 34276212383) (lf 7472302250819614) (lf 34276212383) (lf 34276212383)) (node (lf 25475661) (lf 17620555333692) (lf 25475661) (lf 25475661)) (node (lf 128699) (lf 9023162071175188) (lf 128699) (lf 128699))) (node (node (lf 6051088909) (lf 16521179750484) (lf 6051088909) (lf 6051088909)) (node (lf 14112033289) (lf 7050093540704314) (lf 14112033289) (lf 14112033289)) (node (lf 29150759) (lf 9018899852973064) (lf 29150759) (lf 29150759)) (node (lf 197891) (lf 8388196248887332) (lf 197891) (lf 197891))))) (node (node (node (node (lf 75403) (lf 200975) (lf 8315766188303398) (lf 75403)) (node (lf 31859235493) (lf 28491950096) (lf 31859235493) (lf 31859235493)) (node (lf 31329718921) (lf 7262025213843520) (lf 31329718921) (lf 31329718921)) (node (lf 6489413298765205544) (lf 8316449356544008) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 6044260875) (lf 201041) (lf 6697973865543730) (lf 6044260875)) (node (lf 30700069) (lf 28495620126) (lf 30700069) (lf 30700069)) (node (lf 15187877393) (lf 17620541702152) (lf 15187877393) (lf 15187877393)) (node (lf 34288293583) (lf 16241715602444) (lf 34288293583) (lf 34288293583))) (node (node (lf 48049811) (lf 201089) (lf 9020693807138878) (lf 48049811)) (node (lf 33738290867) (lf 34144844876) (lf 33738290867) (lf 33738290867)) (node (lf 114393) (lf 14527770435622) (lf 114393) (lf 114393)) (node (lf 66974455) (lf 5851895635134484) (lf 66974455) (lf 66974455))) (node (node (lf 8104935117636742) (lf 16518892019756) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50691773) (lf 8953894180286494) (lf 50691773) (lf 50691773)) (node (lf 17622443339984) (lf 12662652016648) (lf 17622443339984) (lf 17622443339984)) (node (lf 34423822524) (lf 8174478674646052) (lf 34423822524) (lf 34423822524)))) (node (node (node (lf 43324037) (lf 202023) (lf 8177090283216934) (lf 43324037)) (node (lf 16380781481102) (lf 7259544870211600) (lf 16380781481102) (lf 16380781481102)) (node (lf 105037) (lf 8953898743689280) (lf 105037) (lf 105037)) (node (lf 8741766846058664) (lf 8601222870259720) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 9505144613639174) (lf 215393) (lf 9023440975616050) (lf 9505144613639174)) (node (lf 25684176563) (lf 34135407656) (lf 25684176563) (lf 25684176563)) (node (lf 30253883081) (lf 31730751500) (lf 30253883081) (lf 30253883081)) (node (lf 17343763025) (lf 16243057784844) (lf 17343763025) (lf 17343763025))) (node (node (lf 49362068) (lf 17064345530384) (lf 8601232533936208) (lf 49362068)) (node (lf 25953662637) (lf 6555859302240286) (lf 25953662637) (lf 25953662637)) (node (lf 23374409) (lf 14524552343602) (lf 23374409) (lf 23374409)) (node (lf 6777925770117427256) (lf 9018901463585812) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 48583335) (lf 16518895689786) (lf 48583335) (lf 48583335)) (node (lf 13578310213) (lf 8950871865464872) (lf 13578310213) (lf 13578310213)) (node (lf 124611) (lf 8595175556261896) (lf 124611) (lf 124611)) (node (lf 17347441249) (lf 6697697108586532) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 43855495) (lf 214327) (lf 8175441552633898) (lf 43855495)) (node (lf 63265425) (lf 7050087903559696) (lf 63265425) (lf 63265425)) (node (lf 31729226948) (lf 8952251086848076) (lf 31729226948) (lf 31729226948)) (node (lf 121453) (lf 16237689055244) (lf 121453) (lf 121453))) (node (node (lf 7258857692533894) (lf 203117) (lf 8317830188539960) (lf 7258857692533894)) (node (lf 8668436843023510) (lf 30112530486) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 7895689420968080) (lf 14525349788692) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 34557254353) (lf 17623895037964) (lf 34557254353) (lf 34557254353))) (node (node (lf 17055249) (lf 53577292) (lf 17055249) (lf 17055249)) (node (lf 17062196791) (lf 8738252460682270) (lf 17062196791) (lf 17062196791)) (node (lf 114387) (lf 14526164535352) (lf 114387) (lf 114387)) (node (lf 9024343486091480) (lf 8175713477752852) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 87595) (lf 14595423774792) (lf 87595) (lf 87595)) (node (lf 101959) (lf 8458428628376620) (lf 101959) (lf 101959)) (node (lf 64344805) (lf 6626087655197704) (lf 64344805) (lf 64344805)) (node (lf 34560930529) (lf 8175853064191012) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 11564235426948) (lf 202053) (lf 8317828309491754) (lf 11564235426948)) (node (lf 16655124874386) (lf 8458424870280208) (lf 16655124874386) (lf 16655124874386)) (node (lf 32132402831) (lf 8953903038656608) (lf 32132402831) (lf 32132402831)) (node (lf 62233261) (lf 12941557517324) (lf 62233261) (lf 62233261))) (node (node (lf 27955371144) (lf 211321) (lf 9020693538703420) (lf 27955371144)) (node (lf 17068248624296) (lf 28504533056) (lf 17068248624296) (lf 17068248624296)) (node (lf 29181184661) (lf 15349987703844) (lf 29181184661) (lf 29181184661)) (node (lf 31779413) (lf 6626363338413070) (lf 31779413) (lf 31779413))) (node (node (lf 5263725831013024772) (lf 14044987168798) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50163359) (lf 8950045889560606) (lf 50163359) (lf 50163359)) (node (lf 65119) (lf 14527778299972) (lf 65119) (lf 65119)) (node (lf 65922747) (lf 5992772710976548) (lf 65922747) (lf 65922747))) (node (node (lf 14641550861) (lf 17484863044704) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877872648) (lf 7894518477127738) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197991) (lf 8175024672367624) (lf 61197991) (lf 61197991)) (node (lf 201987) (lf 8389845516341284) (lf 201987) (lf 201987)))))) (node (node (node (node (node (lf 34323) (lf 198921) (lf 9023439096567844) (lf 34323)) (node (lf 10562741395018788) (lf 17488075881592) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 31327621831) (lf 8459667458015290) (lf 31327621831) (lf 31327621831)) (node (lf 8671741968485542) (lf 6697693350490120) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13766481744516) (lf 214345) (lf 9023439901874218) (lf 13766481744516)) (node (lf 30700083) (lf 8742236311314448) (lf 30700083) (lf 30700083)) (node (lf 8389164117101710) (lf 15346490689544) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17074804303) (lf 12942094390284) (lf 17074804303) (lf 17074804303))) (node (node (lf 47000211) (lf 219513) (lf 9021518172430396) (lf 47000211)) (node (lf 95803) (lf 27432884296) (lf 95803) (lf 95803)) (node (lf 16796599297172) (lf 16246159497252) (lf 16796599297172) (lf 16796599297172)) (node (lf 33484557013) (lf 8316175283941390) (lf 33484557013) (lf 33484557013))) (node (node (lf 15691169481860) (lf 17476666063902) (lf 15691169481860) (lf 15691169481860)) (node (lf 98881) (lf 8950595645378590) (lf 98881) (lf 98881)) (node (lf 114335) (lf 16246171031632) (lf 114335) (lf 114335)) (node (lf 65923821) (lf 8174203796737060) (lf 65923821) (lf 65923821)))) (node (node (node (lf 68101) (lf 215327) (lf 8316178505166886) (lf 68101)) (node (lf 122539) (lf 5921851526102032) (lf 122539) (lf 122539)) (node (lf 8177645701663880) (lf 7895481355115584) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31333388969) (lf 8316586795498504) (lf 31333388969) (lf 31333388969))) (node (node (lf 4830535838627795972) (lf 218453) (lf 7331430006815794) (lf 4830535838627795972)) (node (lf 30689813) (lf 23129511976) (lf 30689813) (lf 30689813)) (node (lf 13040392721) (lf 29975139340) (lf 13040392721) (lf 13040392721)) (node (lf 66969295) (lf 13493731356684) (lf 66969295) (lf 66969295))) (node (node (lf 15482395) (lf 13421542128656) (lf 9023992342046782) (lf 15482395)) (node (lf 6697975103968410) (lf 34145369166) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 126675) (lf 15349720840234) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 6696320571557908) (lf 66973415) (lf 66973415))) (node (node (lf 7661178377) (lf 12806293058614) (lf 7661178377) (lf 7661178377)) (node (lf 67470013) (lf 7261197358891048) (lf 67470013) (lf 67470013)) (node (lf 120549) (lf 16236078438408) (lf 120549) (lf 120549)) (node (lf 6886012574026480702) (lf 6486178557617188) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 13491068014725) (lf 199979) (lf 9023164487094310) (lf 13491068014725)) (node (lf 98985) (lf 6415394811697168) (lf 98985) (lf 98985)) (node (lf 5984586550283113540) (lf 8458432386473032) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29152811) (lf 12663457324044) (lf 29152811) (lf 29152811))) (node (node (lf 38084231) (lf 197987) (lf 8175718309591096) (lf 38084231)) (node (lf 25684176535) (lf 27425544236) (lf 25684176535) (lf 25684176535)) (node (lf 32401366673) (lf 34418262028) (lf 32401366673) (lf 32401366673)) (node (lf 32409246441) (lf 15969252575244) (lf 32409246441) (lf 32409246441))) (node (node (lf 96404) (lf 45172268) (lf 9023997979191400) (lf 96404)) (node (lf 96955) (lf 8737290388000798) (lf 96955) (lf 96955)) (node (lf 59093717) (lf 14526162962482) (lf 59093717) (lf 59093717)) (node (lf 34559356601) (lf 8597238751192084) (lf 34559356601) (lf 34559356601))) (node (node (lf 48583333) (lf 15418975371328) (lf 48583333) (lf 48583333)) (node (lf 30789702341) (lf 8742239532539944) (lf 30789702341) (lf 30789702341)) (node (lf 28627557) (lf 6485212726839304) (lf 28627557) (lf 28627557)) (node (lf 17345864289) (lf 8597653215539236) (lf 17345864289) (lf 17345864289)))) (node (node (node (lf 9291425160367108) (lf 199997) (lf 6909079025907754) (lf 9291425160367108)) (node (lf 16518489395344) (lf 8738937776406544) (lf 16518489395344) (lf 16518489395344)) (node (lf 14918915599) (lf 8459670142369870) (lf 14918915599) (lf 14918915599)) (node (lf 6561189211801688108) (lf 12666410125324) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 4464137) (lf 204143) (lf 8601229312710712) (lf 4464137)) (node (lf 8739122729) (lf 26892341306) (lf 8739122729) (lf 8739122729)) (node (lf 43603) (lf 15346766466084) (lf 43603) (lf 43603)) (node (lf 63296209) (lf 5992632319232014) (lf 63296209) (lf 63296209))) (node (node (lf 18979) (lf 62998128) (lf 18979) (lf 18979)) (node (lf 50691771) (lf 7471889933956126) (lf 50691771) (lf 50691771)) (node (lf 128723) (lf 16247775352888) (lf 128723) (lf 128723)) (node (lf 9024343214502072) (lf 8598063384919060) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 10492234942923786) (lf 14183643782220) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 52792967) (lf 6768205708162102) (lf 52792967) (lf 52792967)) (node (lf 62245541) (lf 9018624975064072) (lf 62245541) (lf 62245541)) (node (lf 67494625) (lf 7331840444631076) (lf 67494625) (lf 67494625))))) (node (node (node (node (lf 75397) (lf 208137) (lf 6485629070234662) (lf 75397)) (node (lf 62216875) (lf 23123220496) (lf 62216875) (lf 62216875)) (node (lf 31327621829) (lf 8953348182564922) (lf 31327621829) (lf 31327621829)) (node (lf 16270021193) (lf 8316174478635016) (lf 16270021193) (lf 16270021193))) (node (node (lf 11279883) (lf 216397) (lf 6697698987634738) (lf 11279883)) (node (lf 13388309) (lf 23126890526) (lf 13388309) (lf 13388309)) (node (lf 15187877453) (lf 14524541333512) (lf 15187877453) (lf 15187877453)) (node (lf 12886153900117070) (lf 16240641856524) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 22293011) (lf 210303) (lf 8390123615475772) (lf 22293011)) (node (lf 8202774043) (lf 32264740936) (lf 8202774043) (lf 8202774043)) (node (lf 45591) (lf 16795915315236) (lf 45591) (lf 45591)) (node (lf 33354359) (lf 8175712672446478) (lf 33354359) (lf 33354359))) (node (node (lf 5299825683971458054) (lf 15419379335208) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331158585) (lf 8458426749328414) (lf 17331158585) (lf 17331158585)) (node (lf 33866321) (lf 16799286225004) (lf 33866321) (lf 33866321)) (node (lf 67496637) (lf 9018628733160484) (lf 67496637) (lf 67496637)))) (node (node (node (lf 18092549) (lf 198949) (lf 7331290957248550) (lf 18092549)) (node (lf 97935) (lf 7258857675439120) (lf 97935) (lf 97935)) (node (lf 54368971) (lf 8740318608402496) (lf 54368971) (lf 54368971)) (node (lf 33483510473) (lf 8317823746088968) (lf 33483510473) (lf 33483510473))) (node (node (lf 73231) (lf 210267) (lf 8317004749506610) (lf 73231)) (node (lf 8470687283) (lf 26887622696) (lf 8470687283) (lf 8470687283)) (node (lf 15187874321) (lf 28369254412) (lf 15187874321) (lf 15187874321)) (node (lf 17343766125) (lf 16379960389644) (lf 17343766125) (lf 17343766125))) (node (node (lf 95899) (lf 13426105548816) (lf 8319481066606660) (lf 95899)) (node (lf 8809037429298330) (lf 34146942036) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114327) (lf 15971283161130) (lf 114327) (lf 114327)) (node (lf 127609) (lf 8385170444404756) (lf 127609) (lf 127609))) (node (node (lf 14107824677) (lf 16517144830006) (lf 14107824677) (lf 14107824677)) (node (lf 35395) (lf 8950047231737896) (lf 35395) (lf 35395)) (node (lf 120551) (lf 6624438387743752) (lf 120551) (lf 120551)) (node (lf 9024756340350174) (lf 7330603494040612) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 10231303) (lf 212269) (lf 6626916852327466) (lf 10231303)) (node (lf 123585) (lf 7259819748120592) (lf 123585) (lf 123585)) (node (lf 28105348805) (lf 8741144315871304) (lf 28105348805) (lf 28105348805)) (node (lf 62248619) (lf 11289867855884) (lf 62248619) (lf 62248619))) (node (node (lf 54338191) (lf 209251) (lf 9020143246014520) (lf 54338191)) (node (lf 25683650215) (lf 32257400876) (lf 25683650215) (lf 25683650215)) (node (lf 30253882001) (lf 14525079779342) (lf 30253882001) (lf 30253882001)) (node (lf 32409244369) (lf 16795500060684) (lf 32409244369) (lf 32409244369))) (node (node (lf 16530959) (lf 51211318) (lf 16530959) (lf 16530959)) (node (lf 8740697655) (lf 6767240414255134) (lf 8740697655) (lf 8740697655)) (node (lf 65389273) (lf 16795918985266) (lf 65389273) (lf 65389273)) (node (lf 33484559065) (lf 7331013663420436) (lf 33484559065) (lf 33484559065))) (node (node (lf 31321313957) (lf 16518897262656) (lf 31321313957) (lf 31321313957)) (node (lf 30791801541) (lf 8738254339730476) (lf 30791801541) (lf 30791801541)) (node (lf 30726757) (lf 8174062599686152) (lf 30726757) (lf 30726757)) (node (lf 13519680637558848) (lf 7331290688813092) (lf 13519680637558848) (lf 13519680637558848)))) (node (node (node (lf 22720877191) (lf 211265) (lf 8386822664648746) (lf 22720877191)) (node (lf 5516420955310408722) (lf 7895062595801104) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 6020685853485732878) (lf 8741145926484052) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62248621) (lf 14315683858444) (lf 62248621) (lf 62248621))) (node (node (lf 10876099081) (lf 211313) (lf 8175856285416508) (lf 10876099081)) (node (lf 31752761) (lf 30113579066) (lf 31752761) (lf 31752761)) (node (lf 108179) (lf 15348377084964) (lf 108179) (lf 108179)) (node (lf 30729779) (lf 8174063404992526) (lf 30729779) (lf 30729779))) (node (node (lf 84643) (lf 66668158) (lf 84643) (lf 84643)) (node (lf 34276212407) (lf 7050089782607902) (lf 34276212407) (lf 34276212407)) (node (lf 128667) (lf 17622164897848) (lf 128667) (lf 128667)) (node (lf 130811) (lf 8317825356701716) (lf 130811) (lf 130811))) (node (node (lf 8245948021818506) (lf 17069861826636) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 102985) (lf 8950049110786102) (lf 102985) (lf 102985)) (node (lf 118375) (lf 7330049980126216) (lf 118375) (lf 118375)) (node (lf 34559345345) (lf 9020690317477924) (lf 34559345345) (lf 34559345345))))) (node (node (node (node (lf 75399) (lf 206093) (lf 6486178826052646) (lf 75399)) (node (lf 49633957) (lf 26881331216) (lf 49633957) (lf 49633957)) (node (lf 31325522569) (lf 7895069038252096) (lf 31325522569) (lf 31325522569)) (node (lf 6489413298765219880) (lf 6909074462504968) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 44906123) (lf 215375) (lf 8386548860481586) (lf 44906123)) (node (lf 16019989) (lf 26885001246) (lf 16019989) (lf 16019989)) (node (lf 10892382737) (lf 14527762571272) (lf 10892382737) (lf 10892382737)) (node (lf 34288819919) (lf 12668289180684) (lf 34288819919) (lf 34288819919))) (node (node (lf 77335) (lf 217471) (lf 9023579756747836) (lf 77335)) (node (lf 25685227187) (lf 30118297676) (lf 25685227187) (lf 25685227187)) (node (lf 60951) (lf 14522670142502) (lf 60951) (lf 60951)) (node (lf 33353319) (lf 8389842563551246) (lf 33353319) (lf 33353319))) (node (node (lf 48057991) (lf 13425307579436) (lf 48057991) (lf 48057991)) (node (lf 33849913) (lf 8952244912832542) (lf 33849913) (lf 33849913)) (node (lf 30257295568) (lf 11288257239048) (lf 30257295568) (lf 30257295568)) (node (lf 34425399484) (lf 6696735035905060) (lf 34425399484) (lf 34425399484)))) (node (node (node (lf 18098693) (lf 208165) (lf 8597928361883686) (lf 18098693)) (node (lf 62750379) (lf 8947707548285968) (lf 62750379) (lf 62750379)) (node (lf 54367883) (lf 8952249476235328) (lf 54367883) (lf 54367883)) (node (lf 8742248285587656) (lf 8389841758244872) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 9505142734590982) (lf 207763) (lf 8600953629495346) (lf 9505142734590982)) (node (lf 5588619561984091158) (lf 30108860456) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 30253883085) (lf 28371355660) (lf 30253883085) (lf 30253883085)) (node (lf 17343766097) (lf 13494268229644) (lf 17343766097) (lf 17343766097))) (node (node (lf 49100435) (lf 15419373043728) (lf 8319482677219408) (lf 49100435)) (node (lf 16021037) (lf 33348972656) (lf 16021037) (lf 16021037)) (node (lf 8670640303869078) (lf 16795916888106) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17345860153) (lf 9018626585676820) (lf 17345860153) (lf 17345860153))) (node (node (lf 10421728490833928) (lf 17479217511478) (lf 10421728490833928) (lf 10421728490833928)) (node (lf 100933) (lf 7262021992618024) (lf 100933) (lf 100933)) (node (lf 124651) (lf 6484113215203336) (lf 124651) (lf 124651)) (node (lf 8989227831901374) (lf 8597240898675748) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 52236935) (lf 219445) (lf 9019454172193834) (lf 52236935)) (node (lf 63265449) (lf 7190413076100112) (lf 63265449) (lf 63265449)) (node (lf 16245767640260) (lf 8458432923343948) (lf 16245767640260) (lf 16245767640260)) (node (lf 65918635) (lf 12939141589004) (lf 65918635) (lf 65918635))) (node (node (lf 41754247) (lf 207209) (lf 8598068216757304) (lf 41754247)) (node (lf 8668436978558118) (lf 26891292726) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 32401363601) (lf 14522665423892) (lf 32401363601) (lf 32401363601)) (node (lf 34557254377) (lf 17623358165004) (lf 34557254377) (lf 34557254377))) (node (node (lf 15281266963598) (lf 51216448) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062723127) (lf 8737565265909790) (lf 17062723127) (lf 17062723127)) (node (lf 63059) (lf 15349724510264) (lf 63059) (lf 63059)) (node (lf 34559349433) (lf 6697969839011860) (lf 34559349433) (lf 34559349433))) (node (node (lf 61166217) (lf 17480969944128) (lf 61166217) (lf 61166217)) (node (lf 8036082504795268) (lf 8458016311513132) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722597) (lf 9018487536109576) (lf 30722597) (lf 30722597)) (node (lf 67501793) (lf 8597928093448228) (lf 67501793) (lf 67501793)))) (node (node (node (lf 27015844485) (lf 222127) (lf 8176266186360874) (lf 27015844485)) (node (lf 12806297306258) (lf 7895337473710096) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105873039) (lf 8953901428043860) (lf 28105873039) (lf 28105873039)) (node (lf 32408705709) (lf 16789594458124) (lf 32408705709) (lf 32408705709))) (node (node (lf 28089589385) (lf 218023) (lf 7331843665856572) (lf 28089589385)) (node (lf 33470902967) (lf 26893914176) (lf 33470902967) (lf 33470902967)) (node (lf 6128983214411523140) (lf 14525085546532) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922739) (lf 6626088460504078) (lf 65922739) (lf 65922739))) (node (node (lf 84517) (lf 13216058474526) (lf 84517) (lf 84517)) (node (lf 50165431) (lf 7894514719031326) (lf 50165431) (lf 50165431)) (node (lf 24422989) (lf 17622165946428) (lf 24422989) (lf 24422989)) (node (lf 66975475) (lf 8601224480872468) (lf 66975475) (lf 66975475))) (node (node (lf 14641550885) (lf 16522781974624) (lf 14641550885) (lf 14641550885)) (node (lf 14114132489) (lf 7190831030108218) (lf 14114132489) (lf 14114132489)) (node (lf 62771943) (lf 6486174799520776) (lf 62771943) (lf 62771943)) (node (lf 199555) (lf 8599302482993188) (lf 199555) (lf 199555))))) (node (node (node (node (lf 99979) (lf 203023) (lf 8597241167111206) (lf 99979)) (node (lf 16243074880676) (lf 30102568976) (lf 16243074880676) (lf 16243074880676)) (node (lf 8177645701663940) (lf 7895343916161088) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298764681256) (lf 8386818101245960) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 10339228171) (lf 203089) (lf 8175717504284722) (lf 10339228171)) (node (lf 30700053) (lf 30106239006) (lf 30700053) (lf 30700053)) (node (lf 13040392777) (lf 28358748172) (lf 13040392777) (lf 13040392777)) (node (lf 66969323) (lf 16791473513484) (lf 66969323) (lf 66969323))) (node (node (lf 41758343) (lf 205185) (lf 8317830993846334) (lf 41758343)) (node (lf 25416259227) (lf 28508203086) (lf 25416259227) (lf 25416259227)) (node (lf 111303) (lf 15972892725286) (lf 111303) (lf 111303)) (node (lf 65400551) (lf 5992633124538388) (lf 65400551) (lf 65400551))) (node (node (lf 86569) (lf 17065558470700) (lf 86569) (lf 86569)) (node (lf 50691769) (lf 6768203829113896) (lf 50691769) (lf 50691769)) (node (lf 52837) (lf 12937530972168) (lf 52837) (lf 52837)) (node (lf 130687) (lf 8315216164049956) (lf 130687) (lf 130687)))) (node (node (node (lf 51712645) (lf 207143) (lf 8317827772620838) (lf 51712645)) (node (lf 88745) (lf 7892863572529168) (lf 88745) (lf 88745)) (node (lf 14651005509) (lf 7262026287585352) (lf 14651005509) (lf 14651005509)) (node (lf 8742248285573288) (lf 9023435338471432) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 21378702987) (lf 217441) (lf 8601365946358834) (lf 21378702987)) (node (lf 24878343847) (lf 24472742956) (lf 24878343847) (lf 24878343847)) (node (lf 32401366729) (lf 31733897228) (lf 32401366729) (lf 32401366729)) (node (lf 6633810031209926736) (lf 16380497262604) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 78996) (lf 42810398) (lf 9023445002147920) (lf 78996)) (node (lf 50690747) (lf 6766965536346142) (lf 50690747) (lf 50690747)) (node (lf 31765077) (lf 15349186064434) (lf 31765077) (lf 31765077)) (node (lf 6777925770114281528) (lf 6486176410133524) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 44387977) (lf 17067437518906) (lf 44387977) (lf 44387977)) (node (lf 5840188786643076100) (lf 7895478133890088) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124579) (lf 9017388024473608) (lf 124579) (lf 124579)) (node (lf 17347441217) (lf 7331015810904100) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 52252295) (lf 219447) (lf 8316179042037802) (lf 52252295)) (node (lf 50680465) (lf 7190825392963600) (lf 50680465) (lf 50680465)) (node (lf 31730014916) (lf 8742244364378188) (lf 31730014916) (lf 31730014916)) (node (lf 15195231821) (lf 17612083832844) (lf 15195231821) (lf 15195231821))) (node (node (lf 74257) (lf 207213) (lf 8599305167347768) (lf 74257)) (node (lf 94777) (lf 32260022326) (lf 94777) (lf 94777)) (node (lf 8458639374389392) (lf 14526155098132) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 67494637) (lf 17624163474444) (lf 67494637) (lf 67494637))) (node (node (lf 25443857) (lf 54101582) (lf 25443857) (lf 25443857)) (node (lf 17062196767) (lf 8949358694788126) (lf 17062196767) (lf 17062196767)) (node (lf 114379) (lf 14318369022008) (lf 114379) (lf 114379)) (node (lf 9024343486091448) (lf 8316450967156756) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 10488934528992266) (lf 15420057501768) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 20746823) (lf 8739903607184428) (lf 20746823) (lf 20746823)) (node (lf 61196997) (lf 7329775102217224) (lf 61196997) (lf 61196997)) (node (lf 34560926433) (lf 8316590553594916) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 13763258682500) (lf 206149) (lf 8319477576945706) (lf 13763258682500)) (node (lf 8527424342803602) (lf 8951006083193872) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8389164252632262) (lf 8953905186140272) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8460567284127916) (lf 14315952294924) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 75283) (lf 213369) (lf 8177093236006972) (lf 75283)) (node (lf 33336423094) (lf 30115151936) (lf 33336423094) (lf 33336423094)) (node (lf 32940337813) (lf 14526159292452) (lf 32940337813) (lf 32940337813)) (node (lf 65399539) (lf 8315213211259918) (lf 65399539) (lf 65399539))) (node (node (lf 11842341913732) (lf 14594742986782) (lf 11842341913732) (lf 11842341913732)) (node (lf 66944695) (lf 7261745772531742) (lf 66944695) (lf 66944695)) (node (lf 48671) (lf 15971289976900) (lf 48671) (lf 48671)) (node (lf 65918651) (lf 6274247689784356) (lf 65918651) (lf 65918651))) (node (node (lf 8199096845) (lf 17074685276272) (lf 8199096845) (lf 8199096845)) (node (lf 5912387943877871624) (lf 8457468434743354) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770887) (lf 8315762161771528) (lf 62770887) (lf 62770887)) (node (lf 203659) (lf 8600951750447140) (lf 203659) (lf 203659)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe18bba31c8d568ed9c529038cee7178c8a2e98cc98edc2fe6e68bb28f3a3b58b5d1b641782fe6e680662e6a29a0d79c163b38436717a2d6356845a718641302f8339903c2fe6e6851e1489b7271991ab021a3053b3c2e20bf9b9a70ca32214485466fd9c6615f8de68a74ebf3af8a423b3427347d91a909bc27209b8049409d216409640b48891f9901d0923ffa335900ceea19763ff3239c613facfea0044ff33fc80118fecde671950d347d90d18fdd1f646e63f31d78baa27a87858a9c2de8a963ef2298ae10c2c2de2f083098facbce8f9c2de0c263e31d887b58f7c0be29b63db2fb8c758f5cbee31c63cf322a3cd8f4cbd60c0c2de0c063cf01a811a222a38a333634f0b7a34d8f2cb4641d9216464633f0b7a33d470c20e8db500740191c18f1d21241c63c30b7808a2f683092e7cb9e2228cd18eecbee3a58c713ffcffe41e519f2d190064674bff3c99c6523ec76602d88fa2ff87d98d5e3566f7637332283c1325cc968d8cc9a2b8634b37b8f358d0c76a2b843372e1804a0cd8b860128e5609185b50c3c2de2f58de60c3801e13d42ff0b7a3428d89c168dc9b72142a34a14b853e0bf9bf66f79c32719833e0dc839637982d62f59bbe716830e2f9801e8db84f66d2860e15683168eea3bf41da367485908d0bfe3428d69c520b783028d982fd8eec11a0f38c8a8edcf2671763b30b7830d8ebcf2670c63ab8e490218e9c7620228bda1eb4f5b3d68fe58e8c7620228bda1ec4fef3fb90720c5639f0b78bc20c0639348490898dce3420b780828dc9c5e2f3830d8dcdb4a8d082de8dca34a6f763730fe8cba020a3428d89c160b7830e0bf8b522f08bda2f583727169c52719888a39a853270c88be5ed850e6fd820e8a784fa390862e3b18a4616d63430b7843210b84167179c326d29bde8dca3427148bda0c2838e0e59c168e49b728e8a3a68e5a39d8e9ca0214c9c658e7c7628e787b58e8c20e1409bf58e7c04a8e6c86622d639700b82298e4dc5a2e387626d283e208680628e4887a1eb87b62a4884e1f3a2fa0a263930468c8a8e3ccd28e2c1568e1d1be8e0d16e40b637f2a48a0d8ded02a8d1d1f643e63436d2806a10c9c5e2228ba21d7842e70c84166f7a3720468c8a0b583e20b7a3420c28b522f59c6633491b646e8fee3ff908a43e83ca1e1860e18689ea6fda3466dc63436d2806a10c9c5e222842e1059bde04683e20b783720e59bbe7168be68de8fee8d0637b7179b4a2e8875e0468c8a0b59c32422918e0f28b46183861a3769bf613ea377083821609e63730468c8a0b583e20b7801e013808a0209c526dc875e2e8888a055902240a8fee3ff908a43e83ca1e1860e18689ea6fd9c668dbcde613e63630e382de8d69c528d883028d9c0826dc9b4a013801e1d782de2d48b8a2f08bce2f59c5a7179c6622289ea1e190f243e8fee3ff9072463902a8d99bde8dac11a0fe81558d9c44e11284427189b626ef8c862f8809e0b48b460c88dde15684f66fd63630e3a35f0b782fd8d6c2de0228bda0c1635346e8cb347d906504cccb204c83dd8d2e34a6dca352705838e0c082fe2d38bd60069c660f785261529bf68d5c63270c635314b850a14f9c326fd9c6618ca34f2f58de613e801e0c3634b02082fe0c3838e2d48bd67059c6614c850e70c9bf618ca34708384f98d0d02205551973ff91962d1633f13b84f20078b520c3633b2a38b2d8cdc2d60278319412d22241263332ef8c6d8cacbca3ca63236e69c321509b71536d4da8caa322250891653e54db8cca322538891e53663338cc9886248988d8ccc95224e987d8cbc2ea095825e13e632b257894624b98ad8c9c942307a26d8c8d4ea53c892a535631f0268be60c6631b511a31737e94395c2ca3a28d825a04c8ae15a0d20248190e1371cdc65a0970a3089705444d1ee4445b7b2c08a9a26a8b2d5a3d52e5508c1e551568b062a311371cdc65a38c1e5a24dc73098c2a5cc4c833718c7f3208b4a31f4fdb2c08a9e3f68b316d9db666de851e6ea5b6714985226d9631309482a58c3cb068ba596b0b482ce0b59ef9209c8262018a6d659d96665a8a6d3becefe3be8b858c2c26601248532f9831d211c85228f88458c1c7622808bd21ed63030b78bda0c362ff3298ca22b862fb095825a0124c3f486914530ecc3e2cf8c398bdc26604d4893216889144dc86e243500b40291358bccb061f1885e25a89018bbceea0f4c3d21a286598bac7c624262e73bd8f658b8cb022648b298b7ceea3cd62db1a5828d44ed056461923118fc63e04b83dd194d0f64859139193c6522b7864d8b5cc8a33262d32f88c8e34562cf2ee8c6d8b2ccda33c8b858b1ccde33d8b858b0c26a0aa62bf170869e8aec4d615b62b735a8d6288456f75bda2b65ca82ba54162b70b082c651a56f75bd986a0af94cd8aad6068aa96658acc2520aa62af58185c257062ab0b095458a9c0820c362a30b586160f0629f08384f58a6c2ce0be62978a580660169b458a5dcda0149b95) (ReplayFast.packedGroup 6 0x1eda43270c827a0bf9b9a64b99323fd9c5240b9bde0f9993264b827a90c87b63fd9c5240b9bde0f0857e6ef857a7129c3215682fe6e682ce42292124178e9e1b18ece2eb9c5a71983aa1a2502f0218bca191864a327a3ee8c18cfe36f8f2d1b1e43270c82fe1b19b993fdc7b690c9c320f0857e6ef857a712827a139855a0bf9b9a0b3876e2ec807240b9bde0f98ff64179212422d072422a40d3fddc320bf9b9a0b382fa3b385460cf9c5a7198ea236d8bb68d543bf0bf9b9a0f982ce8a88ff60ef502f0f0857e6ef857a1eda43209e855a40ba3fb90d9b4940bc2fe6e680722ec9c320b3844e1129c629069b622fa809e0c89072484905e0be833e07e84cd1ede43270c83c215f9bbe15e9c4a09e84e2161858215682ea0bf9b9a0b39c5e2e9840240b905e419921247d907242291ba40aa40e6d29bde19287b6714888a1139c623218cd11edc2fe6e69b4a0199c32717840215687628fe83d60bf9b9a0b3808601280921ed83222ef8be671663fb2808f351b1c2ce1b163573858c7231f89fe2fd884140be43270c82fe6e684022e982ce6d280661b1c2fa3b385460cfa42a71643cb0a786c50f0c27a0bf9b9a0f09c5e0f284020fba3550f2c3c271782fe6e6a42e8d89c662eb827a18382ce6d2806640b9c3218c87466f78c8a04683ca42491f641982fa0cf85f540be42e8fe43c309e902e09783c18d8c2ea37984f540be42e0ba8dee13d43c390b827a0bf9b9a64b99320f0887a8fb9c526d2807240ba4368d850ff45b90fd90dc2fe6e683ea0ffa3558d8c60e0bf9b9a0b381564089212422a3fa70c86320ef9bdd40bc11a0459bde1129b610f0c27a183a3620f88436107865a6f79b4a046902e0f063fb0ba82fe6e685468fe84f540bc2fe6e68066425916e40b814611781c66d863638d8827a18c9c32327864290b82ea110844e6efa41a90d8cfd90fe3c6417641b7189c4a0bf9b9a64c8db636f849e1259c5a71aa2e60d287163d0975d0f0c2fe6e682ce118a3fe0f04ecf0bf9b9a2e682ce3b363636f79b4a90c827a183992e64ca41a90fa36233f643f90ba43b0baa4372d484f5906c11a0bf9b9a0199c320f982ce36d8d963388cd67169c629068c8e0f2909247d90663b3c2fa3b3a37590cc68e09e642f09e8216083a42e1a39c3190bc6620a0641b0bf9b9a64b99322ec8b9a7149c5a8fb8db633f63770d29bbd3fdc11e71884666d84c7b322811a02fa3920f1427b0bf9b9a31e874670c827a1519c6509ec2ea379a36e8cb82793fbc2ea8dd84ed09ec20e09e4c7b90682fe6e682ce3fd855a15f9bbe3a78c7a7168b9a2f9834a0be8fee4174c7b0ea8c7a90ac68a7194c7b0ea8e9e3fd8586160a41a0ba82fe6e6992e64c8bae151854e70c9b7209d820e6d284fa2d48b622db8b7a37b8ae290a9c521d78c7a1f7a42e21e88be219877e10d8db644083de13390da6f781be40c811a051642f37d83aa64b993290b8c7236d8dca3ca642f2a88a6e28187c608a801a21d4c7b37d83aa31e8c763ab8db63ca642b37d83aa64b9932209808618287ae3ab88538fb8f291edc2fe6e682ce64b99321ed87b221e8826716834a214800a0559b49906c2ea0bf9b9a9069bde907c3ea6d2641b0f882fe6e6992e64c81329069c326d284067178c9e3c5863e2b8641b0bf9b9a0ff9b49903c6160f083be2d0800a0c84b6b3568b698f3c7ce01263b704681558b5c75e27a87818a8cc8e8a84ff70ba82fe6e684f213b8de60839c661539b712e7cb9e0be4e9f0bf9b9a2e7c0666d24b6b3218cc919ed08a41c83c20ef8b42002831902fc11a0bf9b9a71282ce02f83c60ef8c8a185a41a71740bf02f9bbe4238ff641d91b641783ba0bf9b9a0199c4a64b993219e9c5e10f8c8a2e9a29a0cf83420d29c1671687462da9c66148854e2e79bf66dc9c521d88bbe021860a3a48cd221e87ae209858217d4b6b6ef82fe6e6905e0198ba68a6834a7168342705833e1a2cea2182467b0bf9b9a0b3867a7198b6a8a68b3e0c5855a15a9bf60ba8de68a784f21a2a3212dacbc60bf9b9a64b99320cf83420d29c167168db610d8ea270ca32231c8c7e1448b622da8bf62fc9bf68a78e161608cef2a48a6d19ec2fe9079b9902fd05e0ee82fe6e6806664b99320b8a2d67168bfa33b9bf6903a29a0cfa3b6714a3ce7178e9e719853a151854e7059c326dc857e083833a8a784ee02e80be37a867a29b8eb617e4e9f0cf8de633a8e9d909cea27054e9f2ed8c7231d8e9e21087668b163cf1d782fe6e6905e019a29a0cf91b643c8c8a8f3888a2e78d561df9c661f78bba31d63b70b882fe6e6a3b610fa426719a42a70585366dc820e1a1a36d90acea215f874617e64272ef8bfa0b882fe6e6992e64c853a1539c166dc857e0cea29e12280ba37aa4232098c758edcbfa0b882fe6e6a3b6719a41f151a41b10d9c31905cd8e31d640f0bf9b9a2e98bae2ec9c5e7199c528edcde61d8a2c533be2d67168bfa46d82fe6e6850614485227059c327198ea2)) (q (ReplayFast.packedGroup 6 0x3388cd62e14a0734d8a0593acede1c1a4b5939cb023f38b31938ce7e47e921f4888afa4878f49429d1f642964df3b58afa1ae8e323d264632c0a461936cb0a34b8f5e298819e90d64d71758e2239f4c7b2c3870231e64d34499105281cb0e28162eb21788b5281c1b68ba49f327389f11e5ca068dc879633f64cf2c08b31932cc9290364c71dca261930cd8a92cd20248191e5283ca962835003004916e4005bcb37d8e81482ce7e342a4b2482514f461914d6e9dc6e6e9834a6f25127488912592fcfce2ca64bb6f791dd92dcb0a92d4a0f2748a0d8dcc9d28dc506727490651fecc2a2a280ca1ef892e1fe64b73ea8d323d964b336191eb47b91e992bca4629a8ec190bcae23caa42e3398875310ce3e3108eb992ac79628164a72c28fa638e8f61283ce0a28362c32c3a2c1928d0b245c649f25fa30d88fcd5a35aa23d926e48a39e45af2178ae116ac5aa29a85ad925ce52719cb0a3ec9c65924cc1e3614fe32c08fe2918648f021828d922cc3e47f648709082521be82a9920cdfa39e50b709390b58dfc9d28df50b715b862a42d90c748690c591fc9ce1dc89ed42cd22242c647b34fa40d91dce7a902e40a42c64736f791f9454d2224548a31903ce463938b8543bcb0a90386ea29a8f612cacb022698a9a2ca50eb43b90e991bd22e44cd1ee44c646b1988285919cce626888b58aece22172a2b9918c9b22cd645f3f58b31916cfae2cc64572a28c1e39f5b733be9b71712c25271264532a089562c85b731bb865619684e66dc644f2fe8c75912e2fa0a164473b88f2d910cb022a78b3190dc98e24264333908ec190bccd63b98f2990ac99e2cb64272b78f2d907c2521a48285906c5467dc50bb48190b9905ce3e38d8b85904ceea1a38f2d423d08e487640f2c286ea8ac63ff3bc8eee2e163fb2768eee37c63af2748a0d8dcc78a281635725d885e22c633b2748a05460d18646063233248d8e09e50d72c290d58c1cb0a1c18d323da410f1f38a6d042c10a005810d8a8cbee2eda41571acd3e3518b8534acfb638e8b0a37f8e063b78d29719cede3d85c63135a13934acf5e349cd2634a8b85717c21a0a35c530948285712cb0e1b682420aa568b08f9689099c26605f82a5430d0ee4305bf709782853f7cb022a78fdd6f7d2224875bbf3398f316dcc3da2e15b632c090d56d2c7c62134fdf3f78b31451d146442d21a44250d72a790d564ccbee3d7569f37f8e062e150574619055435cfc62cc508f48890dd41ecb028ce42fb01c82f941cca9228250671e28a093fdc0d641c92124034c073028c0629b4c7b3948f612e7e36237980462e1467b0b88c0a90443cb2db8b7608584f90efcbb631c427b2ed8cfd02fc0be6fd82fe6e6867a0f2827a71280be6fd82fe6e682ce2d08b9e6ef856a31e9c6211384664199bde6d89c5e189809e0c89076485908e0efa3ad31ec2fe6e680be6fd8c8671785128eb4bff07181492e7c442116a3fe6f743cb09e9c4a02f9bf62ff8bde0f2855a15a855e6ef9c16116837a7188be27168bba3a88c721278b9d0f2cbde09e9c4a02f9bf60bf9b9a0b383ca718844e11684666f79bbe6d886262f9809e0479c5a0f38bba368909247d907a0c4833e0d0a42631c43cb2f7827a71280be6fd82fe6e682ce64c8bea2f89bbe716844211583822ee9bde6d8862604783ce423921643583ca144850670c9c1631e8ea217e908a31c85967178dca0fb9c6a0ac829e1c8969d2ffcff671790662ff9c61419c27a71280be6fd82fe6e682ce113845a1199bde6ef9b626d2856a02790923ff83212ffcff6717827a71280be6fd82fe6e682ce41992164239b4a6f7844a1109b626ef809e15a832241e91f64728bfd6d2c2ce18983ee8dc50673fd9c5e09e9c4a4718bff2ff9c6a3d08d5e3444bff3c78bfd40bcf423598d113fdcf262ffcbfe70c427b0bf9b9a1119bde907827a47d909240b427b09e833e02f9bf60bf9b9a0b3907a114845e1189bbe6d89c620d0834a0278bea7059c5a0c8873e15685227198b9f3a885f919ec522719427b09e84526ef427b02f9bf60bf9b9a0b384466f7827a7178ba632283ee19e84d62e791f642483c6001800a0bea43e0c44b9f0b3906641e82fa000831119ec2fe6e683ee2e982ce19e92124178b9d09ecbfe09e9c312ffc0be6fd82fe1449b9909ec0be6fd82fe6e685222ff40bf3fd868e02f9c160bf827a6e651c304b8ae140bc4628ff82fe6e682ce117902d0f2c70e0f250d34349065422cdb62ed8bfa0e08c7140bc3c26d84ff702f9c160bf9b9a14d853a6dc9c663b3c2ea4704e9f32383c131ec3e20bf9b9a0b384367178c7a6d247b702c8a6d1b1c20e13bc2ea13b43c304783c509ec52a70c40bf02f86c60f0857a09e870e90c9c3215f9bbe156860e1ed9bde19182851eddc4a0bf9b9a0b3908a48490ca19d46c78fe82791a2cbc63cb40bf90c80be0bfa32102fe43270c83c215f9bbe15e9c4a15682fe6e682ce1ed868a0f8841e6f79b4a422921202f468b) (ReplayFast.packedGroup 6 0x3cc8bc62c2825e1b49b9a1969c6632482e6293a34290366b734c9b9934bcd2e23f66b329a82b5316e3fe3d74c4f3138c5a2e164cb9ab86923b78fb23cc8bc6719a4ca3d966af3ec8ede1a48f2d9aacbc638566a73248b850f6c3da19666a35658a76566669f440906d318cc623af4d3b3508d3a2e1669b2f287ad9a5c7da29b65cb059a5c996ec9ee96e88999a4caee224a5ba27b648b27ba48a39c668f754853a737668b3bd8f6d9a1ca6221366831f188fd99fe2ca93e8f2999ecc221788e81945cce2945667738d8df199cc25609f666f2b688b599acf2a2b7827d999c7be95851772b98a7624f877245d66630648049997c0861ec665b1ec8bca22d66570ad81af06881ae01266533e98ede993ce3a3d74c573158b85992c77289566472f6a3e1990d13245f663f1f189c198ec6b68ae4d3f3518d3e5a766373248cfd98cc7020aa662f44c922e3d4654f95380fd98acfae979e45a3b7a5e5989e49a27d662337d89f5987c8d691b8f45986ca9a2cb6617021827d984cdf627b660f01f80fd982ce521c08f6d981cc6a31587ad97fc25e1a38eea97f660302880fd97dce1e97d410f44c905102cc0b204365ff3cc8f2e2b88bc63268cfd97ee5f221265f73428f4597cca623b265ef2188b8595dc6fa95d65eb2ac8f45979ca42978c7063d865df0f58659976ca8e2ce62ff01d80fd451d14627b48f78bf88f621d65d71f18901310cc42974e4fa3cb65cf21988b1972c7be23665c701f87a946cc24646c652b8dc878a94a65c33c58ae196fc77227c888e96ed11e452517727c8c3e45d8b21062caee1dc818a27c515f457923196dca8e916500b2358d7e40291f1442c7f2442888d96cc23601265af291a311943e50e21265ab2f487ad969c15e07e65a392289ed967c85e23f659b2a78b2d965cb9a8a66593097868e0a0658f094827d188c622456658b3b78f65961d00245965833b58f4995fcfae95c657b2ef87ad95dc32616d656b95a8e718c0c08a8c06573394a56f3b78f6195aca261fc65673b78f5d958c85a235650f2988ec590dc7ea895631f02187ad48fc32616a52232288ae1486cd0a23552172ef87a5484d06a8e08159481ce423b152031f1883d47dc07601f8a0947bc246476c0ae29b479f1e7a339474ce8e29b51b308e8049466ca963a5882e8ce511722388d644991151e5c9d21e54b9f0ba8b9d40bcbe240b454b152a50d464cb0690d42fb2ec82f92dacb8e2da43c30b483c1461c3568c743130b48311137c2da137431b0b483190c8c2d20c843170b483150f1c2d60f143cf0b583cd1dfc75e1df47831d787811e1c75e1e148db2bd88d927dc9ce27d49ef27389ed2c8caf22c84f4b2be8f490a8cafe0a84f4f2be8f4d3d1cafa3d14f572be8f55238caf623848d72bd88d5237caf6237515f461915d3fed1863fe401347d8011405d1f6405516348591613fcd2163fc50f748590f5433d21643350634859061447d1ee44750a347b90a1421d1ee4214a334818a31463d20648051574869155446d21a446509f486909d456d22245650db43691d945bd0da46c51034369101410d16e410501b45b901945ad1d248f4b474848b453fad2123fa503748490352d1d18e2d151674668b45458d1922d14ab74598ab5457d16a2ad515b4578ab5455d1622ad4a334558a313fed15a28c40133fe801192dcbe60c7c2d20c764532bca451929c03a13e63732a4a3713d4cafa3d459332c2993190acb0290a4a0725f8a05917cede92d50732749071916cb0a91663f32c0a45d8dbc06e8fc4e9f0b58e9d5a2cb0e5a263132c3a3118b9c2ea8db5b9b2c2a2e544dcb0644d47a71d887a51ecc7621ec4df32768df118fc2e618f43070b783050cec2e20ce4b372c08b352cbcb022cb4a132748a11282c9d228248771da88751eac7621ea47af1d887ad240cb062404b3b2c08b391f6c7661f643df0b983dd241cb0624148ff2c188fd242cb06242490f2c1890d3dbcb0a3db4f5f2c28f5d3d9cb0a3d942ff0bf9b9913ec2ea13e44ff0ba84fd13dc2ea13d44f30ba84f18a7c2ea8a742b32c382b10a9cb0e0a942ab2c382a93d8cb0a3d84f6b2c28f698fdca9a8fd64973b7a4a51b7c6de92563fb391a3f904cc2e604c62e32a6a2e1957c79222c4b332c08a9a2cc655b3dca441955cb0226c8fce2cd65533b78706929654f01d827d921cb0e921654b094a54709086fa0adcb0e0ad62b32c3a2b1950c7ca29b653f2c3825209081960a9653b2a88fc23178eb994dc19694cc26a1bc82af2c382ad94be47239e651f2c2a51d94acf1a22f65272658841948cb6231c651f09087028ac64ab2748e1292a59333939931946cede31e6517335a40d944cb061f18a6d943c53e1539f75941c3567c142672c382658fdcb0294150fb8fd90f9448d186448510b4429119942cbc231d418b45187f105fc17e0628049941c9922cb650325b88ad5a0d6821cc64ff43a873193ecee63b88b8593dcade3cd510f481910d93ccb865a78e363ae64ef))) (q (q (ReplayFast.packedGroup 6 0x99088d54d6d22e48c913246088d62858b214d0cd0a4868e3298b533b2a08956487533701f8bbe20b87ad378c5ca56e46133ec8ede1a48f324cda4ca2dc8b563ec8ede3d986123658cfe12986923ec86de1d5a4961804b9f2e79f827c3834e6e74b9f2e783420d69bc12e7dc1a0d1a049184cede3ec8b0a4cda4ca1da9c662938ae22d58f6633e861237886468ca461333e933693280262d5a3b233e8ede3ec86926ef93369329c663cb8b722d5861239386de4ce8b9e741533f47a917d4ced3369329c663b786923ec8f2e2dc8b5639386de4ce8b9e4cda4ca925934218486927198a423ec864e4cba3f24cc8f8e82ba14a185a1594cdc6121a48fb23b78f660ba82de0b9933e7418d3212393354cfc4b20f886927198e4e3eca49612984b69fa93594cdd336925933e18486927198e4e3eca7ea5538c22828613f1f78c6d6ecdf560a79dd14d6c69218482e60ba864e0b7a13e6ec9f524d6a7fd84fc4825535bb300882e20ba803203e9bb1828c2e60ba864e0b79f6284fa15282883e6185a7ff12093299fecbca2f48f3980dc7e26215bfb33c8f316ecdbfa0d8834a6ec5bfb80d83466fe67ef01d8105741e7ee9fea09e0ff9d059fec3e60fa9d319fbdf227d483f273267df9f79f9e0fa9d719f7c3f20f99cdd4e0e0d274583fe7cd537f08384fd4dac29e37153634d8936a74383ee734536b0fe937d4d8dd7a7e983ea836535f4d783f20ff9f3d4d7dd1e0f99ce54d6df561859f214c9cd8e0ef4de30b98caa37883dd4c8cede3cc50ef2f3a7de0c14de300fa40d184cfb23b78f661138fb21a486de18484d2193a49643ba4ca1208de143bc75618084a64cb84d64c94de34c884d64ca46131269c663ec8ede3d9869243b83e2134a32a3cc8a429258de24d793629fb86124e0a7fa839a0ca6ef936a1b7935a93282e2808856a8fc93554d6dc663ec8ede3d9869243b83e2134a32a3cc8a429258de24d793629fb86124e0a7fa8399bbe4da86de9ffa3f24d667ff832856a116a0219fecfb23b78f661a48f3232482e60f7803e9324613184861a9fe83fe1139d119fec44e7cb67f725b8b399fcdd860faa0e543bcede3ec9c66134a32a29090ee8fca78f9e395dd9fbcc920f88d3233f67eb9b08c714e0c3e21899d6a0fe83ea87893627e5537f1019f294dae4961b7937e4d9936a932537f134a32a92584d64df938293267e712386018cac6923ec8ede3d9844e19353633248bce9f7a3b14d7ce128caa3394d6d35a3e393614d5d35e3e3935585cc5227bd616f04c8caa18f8ae17a3c3928d75e7f79f9e8e0fb83ea74e5e8f7d983fa7325e7f8299f221019d05790de7e7a39f6e14f9e417a3c53a14d9e8d79fe13279f854e7d36127849a1368608e6a85c61279f9a16e399a1259f9ce6e398a1319f8cbce0c067df008802690367db2a3a4cd960ce1e96067d72ba8b219f4caea2528b2141cc0820228a09414cb6231b504f2a490712aad05244c904e2bf81661ef8a322aa88d99f3ca8e8fc4ab32ac88d59f2c2b22b68a6624367c748b913248667c306da7399efe2c63cc67bb13c8dee37a8f619edca6608f89029ecc86e01250672a490659ebcc9a21d67ab089828d9e9d18e39f417f9e1817e8c2e7860ac82ae08fa309060e40e3da40eb060818e01240df096825603a80de01267a38ffa47b3d8a47a3d9679f30ca79b45b906d9e5ced648766d39b48f2d09ac26a0ab67932918a6621241931f58192240678f54982be509678b2db8e159c6c0f69c662bb08c90c393790c28ae678709882360aa669f9a7877d42fc6b608ca63a09390be41582a19e0c69209482819dfccfa3cc677b30c80d69ddd01a46b677323c89c19dbc85a237676b5408f76542676733a8f3196cc23e96c521b250885a1ef92199d8c1960ab675f2628b359d6ca7e2a296159d5cd023d767532a689aa2ce674f2678b359d2c1b60ab663b08ca6399d1cf323cb8bc6385a7432db8cfd9cfc2569cec8762b8673709584ed9cccfd62cd410f04382a19cbc25e19f82819cac6920a365bb2bb877296e67270f784723bc8f6d9c8e28285985227fc671f32c90299c6cc6626b88458e5c0168e56717020a7132f5a3b19aac01a00e8229378e6ae3b79c663cc8de29aa670f3b88f319c2e6fa3cc6707021a3e1603cf76603480f20c880e29b67032fd8bf229b66ff3cba6fb2b7828527dcae627d6327330a3259b0cbba9b066db08a82560a1641b9b6a6fa906a1499bec51a1489fb19b6e01a9b6a231487d21e2c866e79b994459bdc20e08a662729f8dfa2bba6259bcc77227c66ef19f9bf59bace1e38895c59b9d5460af96659b8cdea8a766df2618b359b6c51286050c343092359b5c99a2cd62bb1aea2b99b4cade0a050731f1897e213479b1e6822641c66cf34c8f69487d21e45c66cb33988ad9b1caa2317883d03fc01a03f643317ba43196fca7a96f40e703980499b0cbb63ce66bf23c89c59aecdc22ce410f04388e16e6cd3625cc97224146d39ab86923ec8ede) (ReplayFast.packedGroup 6 0x9688e81a5bce2291de47698e513706a9135926ca8a2bb877237ea4998b0c6f28b065e33b7a5e19e2cb4e9e2696b215885a590a967067a5d7260a5d5987ce1e3b58d0a98751532bf885a1ef87f24419126454829b0a688d9a58e91a1a5a425a57c66a1cc695b2a6897a2cb69572918b2da54ca3e2cb694f0678d4e242694b342891e360694750782ba54763cb377a3ca0c64aaf2be9bde4548aaea4969432628b2e28f8a462408ada0a9693f3088c1e55756bf1a786a65af693ba4e82ba0b0943da4ed53e0b19415a03ca8a463910e39f8e822898df637e87f2597876ea436727101a80d6f0cf826f04127049a725062ca7a06268e3327a8e1a24c1f6a2468631aba861623e50e62365bb24ca5b98eecbba8ee693708d82a514bc53e14b692f3dfa92da33cae6a3368cb2f4a8c94c9cbee4c941a721b81a57a3c07a7a36633090a6310bec2ce0be69332a38a0992aca9292a692f3b586a6a49692b3428ab23d369273878f499ecc90a24187d69ec4cef2748ced926e49a27b69232b888f704a88f5445c85a445691f3b59bc1a46c6960a16763094a761a45e916a4685321519f85a46e192888853a7e96917873a00a14aa2216a6da9a68485226c769132a5a339940c7621daa501a43ca8e8ce66d31da87662629c6f06789016e9c7621d98b662d58a9a26a883e21080f631c4fd371b9ba60d583627c544b71d8876a9b284b63dc8fd63ec8fd2a3da90e32ea8024b692e24b492a69b48e1e1af8ed68d588b23d292be244899648b8d0a82191ea35f690fa0084b63f5a90a3f48fb29b2a6d34b892a63b5a6d1a42c7621da88b99b1cb069b16907387a795a40c99622c68ff7909ea61419e619bec3920c144b71a4a6fa12d68fb9f68e159b4d2da4b292d24a992ba4b88f8e2a18aea2528e1e1af921d12de8fa9b487621da84b61a48f3222c8996a008cfa9d3a6ca2d580268ec8b6631b8036011803ea2c92da4b292d24a992968218f8e19ba7f280068fb1a484b69b48f322dc8b5612c8cfd9b4c6929b280262de80462d5a8f69f68e1608aa6d1a3de8f64b25e2f342816678b44b71a484caa3d828e0098b7a0118b5608aa7da12d68f70af92499f7cade3cc60874b68c1e4ac5c6f71ba0860d19ff94e0e7de4e066cb00986921d8a2f6011822a0a35377268a6c94c7c2ee4d884024d744b71308046009a3e66fd84fa1d8a2f612d93764fd931e1788026011803e00d9332a2c866e0bc9f2a7dd9f5218986021b59f959b1c76a27593cf0978eea2b853b7244a6c69b293ce246893e4ed53cf4f389264ec66cb1d8876a9b268f33b78b0aa3bc76a275a8eb0948ae14ebd3ae3e58f8a50453af4e88f7a4eb68df1d8876a33988b934bc76a1d98d2d9b1c7621d9a6c5a34e8de3e68b86a3492ae9ca8b863e0876200980461b994128bd8229a39c2be49768e31078cfda37d2ca2e168db18b84f9a35e3b2129a3e5a34cf923e38f764fe93921b9c6e6184640b902a6393edcfb699368cf29d8b21480c97e48068cb28087b1315cc4a31568c70af941da30d4c660fa8bf251982da2ec2be50a68b70c985b16b9c29e5be597f6b99962651840265f5a3f0ba82e61974cb732d8b85461c2d24615a3764999f20d19a3564dceae3f9591364499ce6828356643591368f99120d2993568fc3460d89a3da2cc2e60f78b7201268af1ac86a257a5af33df9669699d9fa659ca562968a5e28e9af2659594f699994e0fb997d699c3ea1019a65a2ad94667583fa68468a769d83ea66368970b09599a21cbc20e8807a0c1438b0e2a8856b9e89610183fe6b968a34069069a27cc76a26cb5e33f689767c840a6845af31019af1a24c3ae37384cda23cdb61334daf2fe8dae0ef688b8ea8e9d5b7d6ea1dc96dda1bcb0a2c3a86ea22a862a15e8565be688ba1b8b0a2c396b65f797cf1af97cda21cbfa02a8339a20cc8a0f1687f3de98d5a1ecc8633362d3232a2d1a1dc0760406873070809603346231878621a1bcb0ea1b96b31ac86ae1a996b1a1bcb0a2c3a86e5f486a25af686f2c28b0e1a786aa5b668678e08145a0fcb0a2c3a83e2c28b0ea19967ea1ac6be5d768672c28b0e1a896931a99691a18c6c21ae96c1a17c29e05a685b026a839a15c6b66016853026831da13c7ee30c684b8f18315a11cc8e0f16843027a839a0fd73e59e97431ac9741363cbee2c18b0a3248d8e354683b2fa8319a0dc09e2f98319a0cc31aa0bcc32a0ad16e420682702881b9a08d51aa07d56e0af941914bc52e14d9fada06caa2041681701a877e8de8149a04c05a8a6680f2e9a80a8d48ccd9e7cbe22e6a79ea02c0668a66807208a3a5a00c68e6fd67ff0b095f9990ce1e3dd8f45623d88e621892662b650f252a50d96ec91e24a9881943c932255987d623c91a24f988d932dede7f9853686e632b029a7ed8bdca96382a339069c1a68bd615320b8bbe01f87b1828caa2943604b29ea5b9719cbb62f18eb9082c20a04880491b6c2421b682b16f0c932342935a3d18a1a2898b22)) (q (ReplayFast.packedGroup 6 0x40680d5a5fcede3eaa97ea6267a73848cf63cd4de3a0095de9e98de20cb95fea8f95ba199a63a42c90de1cc67a79e995dda5ac9828c367673b78faa9d967a70a4aa52a4eaa52199832ea83824e9e98afe39784a2598aa5659489ce2bb8dfa5af961aa5a915e59a8ede39486fe1248f62182a1863c7a1ad457ced6457a92da95c32ea83aa521289662199a7a621e8e5ea95966a3b78e521bf8f623db8d4e590891e124860a55ba1a28618c2226d8f1e8698a92207a339a86ea1a4036a57199a92e93f9235a94c32e57f6a4f3cc8f2e380a2c59e9c32ea8f4d7f35f900a4798a269e96a4b1219585a91d13245264b3286a4b235f6a43a9097fa1ac9815a90c6a21af986da8fd5fe1a895dda8cd1b21f36a0f17795fd891e19a1509f8d820dff687083428204ab72d98b7a396a9bd175cb562d98c6d12fc19e26d44a716d85aa39284f90cbc87a397832e12f8ab635586928fc8fd62908a722a68b36a84891289186de9ab8ede37d8f323d78cba2f18c923408cfe129a93e31f8d7e479918e2868e721758e2293195ad891c87a1a48fd68fc8a9aa848a363558b02397849a123a93e31f810aa839c76a8c942e0739e321178482891a5fe1af95cda8ce4c655a80ca50e6647022a6459d1cfd69d164c7307a4c5923e48e1ea4ab721e8e5e1a4a3f23f58a9aa84aa32595961e1238ab5a8cc6923f58b36370a7099d1c2862b7a745a8acd923d762631dc95d92add57231fa26128cca322ad6a139fe87a5a80ce1e3b586be93867eb64ca7e9a7ccb4e2d78c71a71c0828f944bf12fa80257744bf1b9966a1c384be3b586bea49922e47a848e126848255b943e5668c22254a72b3308d898aec83631f49ff020a6610cbe7ce0cb45eb08384f90cbe80227f8df61a4a72a27f8df69ab86920a38226088849a8ae832e1d485ea3cba3eaa7c432f12086920a3aa02089959a998832e1d084467e4a0c60f9a19d0cbc70e12f8d561a4887a0a3822208984b69d084fa4b185aa0cba449a35ce56392a2c59caea323ce4b772d68b7633f64733b983dd27fe7ce27f41b306c80c18c9c25a0f751f720891f61eb49ff9bb86e61c384be126a2ba27f85ea16fa47127fe72a126a2ba1a482261c3829212faa0227fa1d61d0aa2a86b49ffa80887a46a89fe3b38e128c9a8d6a716a03123aa01a71e13686785127e46327355887a3c6874216aa9c6a8084a60e0aa1256689ca8c99619a71e9c6330959a129a471a71c292110a9c51f3c7ce33b67432d4a741a8ec1322b86a3732783dda8cdeca3cd6a2f1449f8d0cdc2ea138833591ce4720a4aa2b9e386be59a681f98e95b991cc2929e3966aa078ed6308a92691c8a198aec29256ea78e8ae9669a89cfb24c86a232908a4616c657b207a579a87cbda8a950d343482f9a86e3c60c46a170978ef61966a130df838298f55b70208229175d56a17595b5a83d65e55ea2625896a0b02880f9a81d65e1dc9625a80c5e255b423b16a85b608e84f9169c5a61688a6da7fce523da69fb28e8ae1a71e9c69e369f7246a7d5998cbce8ec4187061a66112fc49e12f69f33b8a9e9a7bcbd68f969eb13ea419a79c7d624369e30678905a77ccba81269db06c8049a75c2f27ec69d31afa581a5fe5163cc497f25fa97d12fc4be9079601a5cc91a614696f066a31198fc84a98f884512fc4be58067072f2a705930c90624387c627264a3172a96d91dc93e53844bf550a4a259895be2a18e22930a802578a2ba59ca6ae37da47617584bd063c246038818d928e8021b7a4a21a4966259c95e22ba8a869308e1e1af8ed63d2921e48a8912246918e59187c6a5c85e212f69734b492ce39fa48230496561e68a92912a57f038884d12fc4be55c47972a48795928d54295fa802598961e57895be2ba8a8624fa63a9288b2195fc6dea009672387966258795e22ba8a8624f86be9e564c359882be51057d309786860a156db47a90e55afcdfaa5c46ab1aa86a25f456b35ac96be5b662ef9308e7d47cc4fa16e4c4f0888226012497b09786ee8bb40e73138a9a25e87c620f884e01f80e5448c6fe95f489b2548142330889a362912247c648b2a28aee1dc8dfa92269cf3eba56d987c85a1efa61da72cb2e28f8909a71e19282f861a84a43d309783d177fde2277883e677f69c30968285a6fc7662758a6da6ecae2274a6a99cfc03a277a73da6dccc236065a329fa5a1a6cc3be2eda899a65c45a1148f6d063c18e0cba995a6bddc21489d41a6ac44611085b5a69e7e20c0a9a32f58f29898c77230aa26104dc25a21b8135a67ca4e27684fa16c5ecb2b78f0a0a15cb37b2888a72c699b8759eaa27aa1b5a65c7ce03056bf1a896bda64c84e210a98f2efa3e1a62cede34c8faa3d7648329fa481a61c952252891e53d6983a4b8ed619984d6482d2264318629451e4e626f8b2d3a0c9ce2bb915539dce1e4824aaf45187f10a6ce1e449829a2ab4a1b39d8a1a3a0697f34da681a5edbdea4b69773428f5291ba76da5ccaee29f8c1e1dca5a3) (ReplayFast.packedGroup 6 0x58baa0e199849255b9652aa384a25986a8f3088a19594cdf637ea3725946a8b313a37daa0cc223616a470ba82e61936a33020a9eda64c696a7069830b09619a5dc45e3db51930678d3646469532ef8c711fdc7be24587f5a49d22a4638e71a03cc9e18f657f2b682851ede3c222e40b702d87b58f3e3ce95f665b99688b19d9c99e41e66678e18ccd984c85e25d88b527bc77227ba5b7245a66595adc6aa9c64c70b0962d8bfe3968bf56831e28a928f380e22104a1b5a08a19922e48a6218c2a5dd648b3088c1e5d8640b25ba952967631b25b8b2d89dc79aa8c8c4d7b4c3aa31f5bcb6f2893a25796116f2d42e24a9435451c94245157d32a297cf30783355b6c5e2aa746c31b097cd27bea4627b54a717294a5451caee1dc8c1e45149ef29f8aee27b56bf395a541485ce523b791ff1bf8f61457c60e19984d613ca11a3c7a135455cbca1e951472a291fd402c6969d94de336296da1cc4c6f1f18982a64497ba4b889b423a95d0f4c6ee0f4432fa0097f9062e15a7b4851e7f240e70cb8de206282ba039429b3f3898697640e7039960a3eb829a225cb3257b429b22595fa2bb8a7e039960a3eb87720a6aa6a40295f50a6d5fa1dc87de2bb8ede21e8e5e5808c1e22695861a58f2e3ccaa122f1829a9314897039a5b6582429b64c8c6d039ce1e0a695f6216816624880e657e8aee45195ee92f9602342a97623786c21af912a56a95ca446897a22551472bb8a7e1dc900baa5a56a44a40e70a695f6248816638792ae2c0887a39789d240295ee92f879a92a9602a5d86c21af95aa572825e1a38eea0398ae1402ca8e0a681be21e87de4514aff21591550a6c29aa5695ed0a6c29a5808a8a3078336235e8025724337387824e1af8ed6a80a926489922a431918e39c853214386290a6c87a92f8fce26195ee976894657e8772896aa121a58336768418b378900a062829a50d88d63eb8afe510891e96d943a4578b3250b515f21e87de307877226fa276485a2592bfcfae3b78e5e92f942e2a289161ef85de96d943a8c68aee1dca49a27b8e1a4508f5e449aa89235c18a0a6943651286b2235942e92f94422bf85de2478d0a3878f5248b91329588a1648a918e397a31a39e4d7f3ff90292bfc18a0a6943651288d650ba4be510891e34286b23878f5248b91329588a161ee923643a922a463a97605785de39f8e7a3088df6506a37ea43a626177879a1ac924a491824ea60a95e508941e41e83261a5a9c22088c4e46c80c1235c6b238794362359442342a62e48648d750d89162a2885a3f388d650e89ce2bb87722bf94263baa41237d89ee1a38f324528cba447888d2bfcafe093915d235cfce9f6429b21e9b7a955829a3b78fae916a7da2cd8a4229c89123d78d02235961258596be1778d7e57356bf95597d2aa34d7f35fa5622899122920a40a56b4d7f44b90ba98e912256b48d792285de30796be21687be35f88d632e912e3ca918e6f256bf5af963d922d646595885a1ef8aee1dc88d6445912a32e8c3e9848f290a6c29a6dea48a589961238786b22478d0a3d4922a48b918e44ca5622858e1e6de85de39f8492a4f67571a3a2dd922e802177829a2508c1e2a2a48a387aa02915aa82575648b30795ea1a88666a0390e21cc429b9559b7a587964659c8a8a21689161ef86b20a690de955aa7e17786b21998731062c18a71b9442922a627a009425922e48a5128fae3b7a45a2908d4e3d7648b387a92e48a918ea56942e177a45571bcfce9b7418b71b85de06262ef1248c7d062e59208697d29d5a75e3eb9b7aa99a75a9228c1e250818a59795963878cc28bb648b964821a9d78fae6deaa665859626387a62571be7569d78faea999b7a71b95ce57695ea307a48971bc5de093a7562628b2e28fa75e3eb9b7aa998afe71ba75e3eb9b7aa99a75a307aa025af965d71bd61658989ce2bb915e2159c6d9d5e5569d5aa7fa0095e19d5e5566de961ea9996561dc8aee9d78fae59ca75aa4b922695acc3e37e89ed402c32e378942a402a56a57d500b6de95ee95596022508c1e21687beaa8960a3b78fae916aa7e290a7564026aa36de95ee1ef885a2508c1e9878d0a572900a5f48cc2561656b6de95ee9559602307aa669d795fa3eb960a922ce1e92251ff27b914a30f911247fa569aa7cc2228648932488891aa6d10e1fc6a97251885a9726a939f695f9439d0a24396a8f3eba4123bd868e3cc8bc62c08cfe97f8c922938f5d9adc6f69ad66f32a3a3ad039da3e1bb9b72195865a2d783d603988758f3c7668f344e32a6a4590cdc14256140e713984e20cd80e6182418b2bb8c1e9bc818a30f8a2647fa455aa2cd029586a4f93eaa4daa1cbca2ed883daa0d1fa4499219225c8965616a7f32e8cc23cc86965616a7b0ea8609a9dd0264046a7339486fe3db66cf39486fe9b36a6f3efa6cd225c9520508cc22256a6b3efa6dd1f3d1b239487cda99c98a41e6a63021a699a97ce221748e79a96cbb631b6a57461809a3fd6a53)))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c02a00680f94d7d3624d7840a0fd9cc5ad3cd62a1e48333ad883231f68a3017a8a20356b4b0478e9e05b90424256b472a68b395a0c9961e690661e2a5ce0889682313674b1b8a749ad0ca9a8fc6b3f90aab3b291ab37065a311a07c99ea0782860a38ada02188b1a07e766a076b336f7912634288de0a7a92991ac25291a6b2f06da549acad1561ea87a60218bd299a6b271119e7dac8c73617f6b1f36d8c7da48cedea488f5dac6c57a13b693baaca63e27268bba4e952aa2e95fdac5dc461faa1f9ac4c7ca2126ab32a88a9e27258ff01c906243d82fa330877d63ec86a24358f3aac98f23e18f9a63e58f363c8f8a63f6b0fac298763de9865ac2cf7e3e48f9663d6ab3aac9869968c91e9686727222a7256f0c85a6f068a3a2882f9ac1e3c28f98bc22126b0301e8309abfcde613c6a2f09382321ad82a19acc09601481c2035619b2e59186851c77e43d907584ce9229ac5f6f8669f6e851852a84c619ba8b9fae141a199a8bc502a8b68ef2c3a8ed237d1266f788dd9a5ca9e2ce51ef041860a17d8e423ac91ed791de461499f8d0abc2520ab4c07301a695abecede3eb8f2dabdc70e177a2ad15cce3215c6af33ba868e3cc6aef094a919abace323e2921da81ea0658e6ae77bda1d614da019ab8c70e3df8e1997ace523db48df23888de289a5e9a50c19aa506adf3bd8f5d04fc75e41d907e43d8ff2406877e04f80d5ab6c01e006863210883de2db84f9a4dc0522e3888a9f9c7ea1df4427109a6617a9c1be5f9982e25798657a5de967a98546791656b34089ed1bac6ea18463ff6188f8261663bb8ffa56963acf9a63a4e0f6018d0a5ff479f3838a961e756b39f985fd1aac6aa5ac48f72b688f527dca7627d4d9b366a3b990bc262a4d63438d0a42dab5c93a361533b3e093392aac92e2aa6ad39eaa4499edc2369ed691f3e0a91dab3cc463ae6acb382a37190cca963f28e0a90c65f328fa5f1ab1d4ce3e6950d9a2e68a3e28f9a544668b5348f8253246f71bda6893edcd323ed6ac32778229aafcbc28a96abb3118ec9aade71627f8f35a4acf52289a929aacd87a3e098711f4c7d2240667b59d8f8259b62f38bc846625a5a3f99e9a3e60c667b255a679aabca968eb45cb17295a9aaaca6616d6aa733e843d8d0c9d68d0652f1a5a52daa8c93660a57e75f994ba2589831a8fc8ba22f885e2716a2b7d2a00e0fe9cf136ecdbaa8a69db2d58b7a38557e72568956532497706789762178905319c96224d97e5282cc6620f4973217897116bcb0616b47a31e88a0925fc85e25f5b9b2179b9906ac1aaa76697393d8289a32ca6203068af43d91a525ac85e25aa6819cac6f691e652f2178cfa3cc8f3a22d896a2b78ad694b828981ec4d656a5a3f2559a3d716dc5a7f8834681e667b24c982998bcada09f65df37e9145968cd0a98ba56144ed13a0a8659f021884194ac94aa5c4d278fe8d25936ced6594426f09ba5de01264d7308a4d527cc76e08689f18facede3ea9bbd386c4923865a3f24998515b6cbca8f8520f3ea8ede9364e7f0979a3d386eaa242caa9e397860a3558e1a2c49b7a039920e3eb95f290aa80229c8e7e5d7973e5f3974539fcc2239f520f3978c7e9d3a48a8714e1b42c8e1aa00920e3089559483d5fe2a18e7f58283365724e1b42c8ede386a59ea0095fe561aa9e397860a3558a86556a8aea4f8c22a8f8e7e57e8dfa2b9a67a968920e1db91828d5a8ce24c95f539fce7e31f899694a4e7f8639f823c7a895386cede2c290b2aa78e5e1828d56a328a864ab92aa55695f23088aea2528b2245e917e46391ea5b6a4d639fa72a37d8dfa56a8e1a56195fa8b68696a70822689d8f3631fa3ea86385467e06aa342c84a25806a9f1789559a07db7aa076a3f8678696561a9a67e4a93f0bc9559a32c0e660f68af19b95c9967e59e265aa9da25e35e8f0822628462cf64caa5a8b38f2942cc49242c681f26782862b6a659967e91a8b6869633e8ada3cda52f22ea4e3021a8c9931d0da42057431a89741898c5de94b51531dc9151594ce1e9385557020a35d42cd6522a287de42ca262955a4c655c957aa4fa80255585dea8064c7594a26242ca8021798c2a9558b122a2a8ae039a4c6387aa0239f95e257491fa90a899e6f78a3e3d48d02342a59e57564c71798c2a57a963a90a899e2a3aa9e59795a619a8dfa286626342c96522a282c259a956ea008c2a179aa0257750b359490b29558fae1f78e5e31faaa289885de8716263397860942ccede5948e5e18285de0b080e6a00a4c642c89a23398faaaa7a1d2a699d667e48406a2561a789895d142cc7de3978c7e177860aaa882c2a8f95de199a1a61cc90de42c86fea076aa33078c2a55c64a329f8dfa9286a9fa468cfa99b6a0f119aa711aac6b21aa533f4cf8d85594d6526deaa0ea0095cda83d6526de85de2c4aa0eaa3c0e65836a0f6dea42a9d38a722a38fae585962694bcdfa387a52ea4b69839168a42a735653a0082c2a6080e6a8f95de) (ReplayFast.packedGroup 6 0x5648ed606da532560579f16492925e7a2c390795855e7e4ce29c8a460589b628f296ae98aa2c25e795a256795a65608c1e1aba4d98f2c5d2568579f98a8e22058a6d69f695a25ab958e9269595388ce3238897c95e6cfae9d38db94a4d29255f528b353a6512aace0a3cb45932aa9b624a48b125ab85925a5979e3868fd69d380e65e645932aa9b6254795a29559b620588b125ab8e1a3f5a75e9f68b369d389124a28e222a28c1e5649596164958d2aad292a5195865078fd69338a722cd9b6205895a2547957eb138e228f7896ea00959256081662aa62cf123954d5eccede8b352934a491225694ab31ef892a3428ab2990579706d9b994a4d6ae4a497965618fd63f7869293386d68f78b369b581625688a721d5a74e25b959e30785be507abce56457974a48292a519b62ab895a14a2d6ae4a25293921951d09bce7e09b528b5f080e65ec4cbf021a579306dbde4498d0a24ea92928ae92e48a918e177a481058c16256247c348a918e92045731c1a761058ea2ead0a3f62a695866dea95a564941e2cb89124a292925638b125ab9b6291695a256980e63878d0a547979648a922e46390ba44c91ea9dba562361a94aaa0815e0588a2a28587c23068cbe8c482ae090869a55f85d2a9785728f2856db15c46611882ad5e5d6ae3d18f523b586aea0097969219699ad0e4be5676a2fad095898f7cb125ab958e3f780e656856af8f796ae5698f7e3dd958695dc49e56763df8f795a1956c242390a5752aacaaaa8b507341ca7115abd6ae3dca4ce290ac1ea6063df95696ad301e3de3014aaf29e877224587be2ab668f9a39d9d5abd59ab1d95865abac55b1dc49e56696aeb1d6c7b045abddb1dd5a63e0959daa6e8c654756afb1c959a3e6959e34c959a9948f9693a96ad44bd12e398aa99b1cc6e65616c6f3b78f7247fce5247f67e7017a7e5b1aeb9e6ee6c6726588b5b18cad20a1667313b86c699c6c5f01d8229b16c0861ea6c573e295a5b14c27e93888bd310e2f6382a7fa3106c4f55f82325476c4b9f8a3d23ce68978f4a895718c69e71850b713590b55abc2c25ab6037220a035b11c09e8cd90a705a84df410907d003c2d60f39092429919600384ddb10ea7299385f9b0fcc923658cfda0acbe60d4809ea0a6c3b01580d9b0dcbe230c91a2b0ce3c646150473588bea232816e34590da4114feb0b5811e0258fe98b5c3568b5682f00b84f98b5cbe61fa805e2e8a19a4618cc2a0b406f01ba2d5b0bc09a2f983560c768330d28be6027a831913c3829136c2b43e8cc5b09d10240780d9b08cb022c28fe5b07c462959427b36d8279b06cbe6a0a6c170e986099bec07a9be6c1317aa32e09f6c0f01fa699b02c052220a7e5a23c7460eaa88db01cc369dd80d937bc38e3af463b18e8dee13e65fb2a8a5f921bc86e9756c033e48e19982e6322b7a609affcf920396bfb96c8a6d238c7be24b88e1237c8dea334ab72c3a4862ad6bf7021a3ee9a666073ae8ec231585f534fcd3e9944853283a2f60218e0a2a589d23b08eba17d8bbe312a60693e8851329cca621d65132a8a511afcc742839655f2b689969576bef2a8884dafae57e22e6be70ba82e216a6be33dd8f7a5e067e72e5a7e5af7c1da05143c38f1a3928cd8b420f048172958a3e2998a4a9c083ae2058c75af6c3aa31d6bd7af59f0a0d59c59af5c2ee0d89c59a0ac31aa0a8c2d8a5c05e8a56bd31c181b63db8ad62b7890e29982b5470c13232791c20f76bcf24e8e75af2cfd61d563ab8ea83c5af1cc1e2866bc327684f9aefd2f20399389484c406484a2558dee37a0556bbb1faa815aedc2524bc92ee8be54a752994cd048c12209481b9aecc88aa056483387a481aebcfce9b56bab2fca70220987b22a58c7dae9eba68ada1fe356a201ae9e2068858d768876b772a5ab75ae8e19e7ec834281c6927387a926a746b9f0d6834e7c167eb2fb8c92a34624781783427e75e973b7a7e9152de96152a245ae6c5467d36b971469f6dae4eb92143853a7d46b937dd85228466b8f0e5a39d8a7ca8a3078f760cd46cb083a29e1b284f9043c7be24b816604368af0158b921fa89ea1e0a8ae30d643f016a85290fa29919ec38e19e6b8b10b9e8dae1c0760e981eaa826b8318c84f9895cba6101a8097f3e2567f98ba27f362572ec8ba6895520b135920a93769239458d969594d2b34aa59936ec2522c0a45a3eb8a362908a46a48a31134acede38e8dba34a8f29adfc6fe92548df2379171adec2428ac489b1a98f86170889a9376b773cb8ebe3b08bf293e508f423a4ddadcccfa1a5a709adbe40e9596b6b2ed8ebdad9c2420aa640790183c13dace3a3da4cb727589da2b28ace32d6b6321f87e61df6b5f0f88cfdad6cd622328965ad5cdce2038c7dad4ca4616580b9ac3d8526338f8a6366b0b2d78c7563cd8f2ac2ab0e3e38f7661b467b10b830102ec67a0ce80ba29b68bf36d83bda23c436a235153a2f94c5180d82e24b984d164c9ce45443b33a483b21648601)) (q (ReplayFast.packedGroup 6 0x49d9ba64fc49af0949ba6a469331269d2ae2828b462a192ae3e584fe15d92be386979a26989aea7d89324f649af2a18f969f592b9269d1726f7a92e18844ff2d192ae4af84fe26989ae9219e41282c2c649249af2a18f960b09bc24a0a9f69479172a5e92e1269c9a615d44ff15d84fe269d2ca6de89a513fcb4615d92ae1d692be13f929d188e23a4a044ff1a785d22a18f9618380462de84fe2bd87620b1924a9c689ae6f086062168aea246a9f68489abe45c918a188a4fd269c762009876600d8a9a28289a65f14b471d692d91decf862d145939338f02a3b45771d692da4ab859215d92ca4af875a2368a861dea9f60b092ba5f09281236cb722de8b822d98b56a3494023e593f1175cf923c28f0288a8e6a1cc457716492ae42c92b223685d6094875a4af93c65048f862d1922e44c921a15d93dd175c8da1d685d64af8f92a3b82522dc8b56abb857633f81624bd963a4f28cc23079eca8a252f73e4a92e342922e47a92f64ec891ea6d52f724aa491236c2521d692be2bd87624f0940250287be2a28f7ea4b8e1e48a922e48c918e44c85764f6885a24588da057a4868c495be08baa5e3fe8df6273a90e4fa52b316492d21d692da2dc85922d990b2354875a17592ae4af8f924ac92f64c4892a307a92e342a61e48ba2724be91ea26797b649352b34ab8b721648b6642c8d521d685d64acac0230792be00f803606e92e278b924942cd2ae16490b21d68b563b78fae933a7da9d38a42959935e98da9daa58535fa768f29498e00e76e83ea84350b3a3c80361d692be00f81ba1758fae49292da4a092d20598f928219e31164d2ae42c92b29558592498924a0ae9281498cfbe4d745933f3a6d61d692be1ef8b1249292ba4b692e224b885a3dfa92e039922e4a0913293388da2918591460cf7e03950b34ab875a4af97ca79193c64ef8a8642c92f6a3c93caa4b9232460a9f64ec93760b1926142cc2be42c9261791d2ca79192be5f292ae1d692da2a0a9f61ded1726f7a92e1dea23ba3c92e1791d2ca4ab9bc2a3782c64995e430b082c64935bc34dd92b95f2d2ae1d69bc25f28f963dfa8f24fe5bc34ab875a6f092ae3e592c96f0d3f60b093095f2d3f6a3c93ad5f1c0fa21057c309485755efe9329c5a90d5edcc1eab54a0b1d887662a689a6282535f9338a428c1475b0119b62009935e4f989e208a9b621d693929e084b64c0535f4d7875a1d88026011a2f608a92ae0afa7824a0559b5669e42143852279157a39258462994579b1d8876aa40535f1d692ae12d849a907924d4c7d31e4d753b77db9346ae6ab914d1df6e14cab91490c76a275921f09d8ae138bc2be4bc4e272b78f2915dc5760a14d0f0ae926d1d6c75a331db624b24b471a997991d6c75a1dec2c24a0475ba3c97a24af87621d6a2f649092e24b08ed61a98a762b993b6a33aaea48791724a78e2e3899bde4d1979a3d38aa24b48d0e4ac8fc21bea23a1dc877a4ae8b4633991b6331a2494edd2be24c93b64b457a3a3c8f8a4b8579f17ca5595e6ced63428f4d4f9c7628bd93e5594c25e1c2559b790a8fe142851e7e3534b0e8ab014d1ce422c38242a6f53432b38ac229b4ccb3218ba6332a352a04533b0c984cd347d5125cd81666364d1b7339d0a0fb9d592d0cd1a2d08d1d4cbc6a2607532b5e48f8e5e2529710ba3d14a4dd6239b9da9467cf42359872261d505b4369099411ce423948fe53eecc864114e232e487ea01b4c4f2a78fba3ae4c43105a6f9287c39aa7b49a310cab8d263e9ee3ae47f71ef877221687f693488d9237e886ae8486f21b87628bd486f2a58c410b4c2d22fa919d164c15e8c442cb1ba8267569a2c216482ca5a2a802099885294f819623795823b5958e2ba894a55f816238caaea4ce8a869a8958a56892964a38e0a21baa89237d1fa3b5958e2ba9bc256448530589599099c252058828615d82665664577a3b8f16a4242670948286a00827e1c38b0e05896ae560928e3b58576099a6aa219822e2948a6a0908ae255f8f0a430885256845774a3825209f968a313a6a25658ae615d824296c957e021aaea8d5893256445775aba312a5b815e564893234288dd0b2c2ca567825209f89a233988be021a4662199376acd928e96c42cb5698e2226391fa058959a5ab829206f95925638aea135a4de48c918248b913248a90ba1ae8e32246885aa7d935a2878a168af856e15d88da0b285c6a108ffe41651fba009581263ce22a008252a5b819a4a491fa4cb932a26397a54a4e96e06682524d1934a5f1898f263827e07e80769ed51fb5aba4de48a90ba38ca96e08ba41e8af9585388e53e55f45931a6a761058c5924a4979e955959eacf9b625e68e22058a94295596523f5958647e93421ab97c947ec5d294da7621a691fa5695653acea4cd47eca8a5aba45630791fa59491266f78ed62ac97a14d0d6ae5f297c25ef93425ed579f16492925e78fd65618fae3f39b628f281625ab941e56895a65678a8a1ab8c1eaf39652) (ReplayFast.packedGroup 6 0x32089e6645a30614a9a462b48ace2938a526668e761cf875212c82a66949a723d881ce0a7946e3e0946139dd9162ad8dce3698d1e9154da7121a305320cab6373a3063138486666991614a9a462b48a523208d1e1cf82a669481ce0a79465347d9160d19a2e14a9a462ad89e62b38a4e347a99664d9a71320d99a14a9a462ad83aa64581ce5204c4f645805a2dac45668b83462eb905e8f1a4912adda5e2ada4826454ab7645805a0d88bae41a901a8e089e68c183e23139a5a2da9a6a2ad8daa1f7994a320887a053811666681f29af4c8364587ea69587de274ac5a19f4b6b645805a0d88bae41a901a41b8c4e6969006417a3c68c183e23698c822da9a61369c0d6025a4926664c4f1fb8ab70358096026999a1159a2d279d9168c1852a6918ab6313847e2794c8327487de1fa9a5622a9155313ca361d4a4cd2adc05a3558ab66988ba63139a5e0d88bae41b900645b8c823698dd269a9a5a2f8a84d320cc4e6978ab6698a3060f88a362ce8daa2da9a69313ca363728dce2ce49e7645852a6918ad22b38aca2748a4a2938a5291f8c4e8ef891291583620d19a5e68b8eae0b88bfa115a99611684523208dae32d999a0a9890e694881e2ee81ce0a79a5669b943a51a946e519945e2798e75915c05a2eb905e41aa3c6406a492666809607380cd2ebe3060f8852a2eb9a458efd916016a3060f8852a691a3be9348baf8a68bae2e69a6e9159a5d934da5a2b28a4a417906a8f1901a924999a2408096074947a520892a0356493119845669aa85a68b4c4f69c8d1e313a4830769949313cace275947249494823e48f86521948a34fa64e3138f2a8d4cbee8d44d1f8c18ad22b38aca2928a4e294834668b8456a65845a114999a69a890e69482b63d08d1e3579a6210d9a4a652871607094d191fca36933994a06f991614a9a4691f81f226a899e666811692083626978eae31f6483016a3060f889d2a19906a8a682fa2e287a6695647f28d8b2d8efd91614a9a462928a360d883466979a2e3ab8c7e2fea95221063078c185468ef9a4991bc67e919c9d2277ac5d6b9cf421c89ae58f7c4623d858ff1fa98fd2adca362ad63078f7852a6919a6e2748bc62768e163a69a723c99a4a8c196ad8f7da628f78406652645727689d22ee8ea238563df69b852a69196ae69c87523a69a622e989da2748e162ee8bd28f79a5601c9a5e14a9a46553a29a0e9837a41a991668b901a1fa809a03663df14a9a460cf86098efc9da2778522690868e13e635327689d62eda6a58c1c3fe652467f2b4827d14ac9da14a853614e850669299ae69b9a428a585ea6948f26698994a101868619f871a561629727689dea36628b2b289d299687a9259ca36a7e46531df8652259627f04c88b589cd0260524fbb0728fb9892cbeaa10a4c6345623b232a22ba10907e410816d866c88a6be61232219b017dbc95a25898857b0c9d22b85883825a28e0d59c81152ca7a91f453314c895225294dd14cd4d6258988114bc54a14c852e792853a7b053b74edab927db608729885b14edeb964ed5e63a8f89c914cc54a14b852a14c9e617c0cc8ea16a3be0f15e4701481de0354fbb02781163ee5e333f98e963cd5e2f3eb8b35768c7ea1e05bc336aa7716e9ca6aad44ef73bda72934acfbe34a5abf3eaa92163fc05e86657cb2ec98fd4f1cf764f152fb01c92f95f1c052a1c57c3108921921bcfc221b57b73dda5f52abcaee2ab579b1c3ac015a0cba2ad854135e696814efc9de4ef4f472ec8f45313ce3a3135403031a29501bcbaa01b53d79b484e123dcaca23d4a1f01e8a1d10ac42aa034d2f34b84e14f2e5021384e773dd8e754f1c91e98753c33e4aa814efca52a6753a32bba5bd4ddc5deaa746c31ac86c13d1c0721e148e33d1a46e238535f1b583894ccc33216d532b046a3794becbb29a782f94bdc20e27e808608a52e34b8a71e89552e30198886072814d085c636085a2e54b0df927e08e627e352bf0bc9b8e4acdf820d59f014a9c51e149a01949de4ce271526f70a9c1e3579c21499cb0e2b88a520aa491b24694f9486c3028d78b4e00683dd462ca522b8513322d89c61e488b942cdda289f84067fc4f5305a90364084f032d4a5213b4cd4eaf44e833b78faa3d94b47a3993912bdca429594ab736fa6b926bcd0a3e18f51269c14276644e3138875ba0092a5187caa221244ff0b093a1138c4e212d84fd175cb7a2d58e169ab45770e7a9c513fc4fe4a0456faf8932913fe41e138c9a64b292ae1d685762d184fe26991324a0875a15d8b3213f84e22dc8b663548a9a2cb89123dca3f64ab89ae2d189a644c92be2bd8762921a8ee2ad85924a786224aea6ea4b48ed208ba90e174869ea4b8d0a306885a4b0922648a90de4778d863a090ba175861e15b44e3138857526bc75a4ab85762d184fe26991324af89ae6e9924926bcf023e4930249b90b2247a8f24fea92e342922e47aa9b626b51330ae8f02aff90b26e9a3f649950b349b979a4f54f03))) (q (q (ReplayFast.packedGroup 6 0x93fe5066e464db0d2a045934dc467ec8362886648301d81f991fd57691fa481929c3fa707555355685c25545e9b7a69f7a147a11d691d3761769575346da4682f8d1a0fa9f85924d3768ab64835d697523de975d91fcf963df978991bd8065fe8f7a6004d27349ab6d695da5684d9f7214ea181695da567e4852287564573388ce68bda416021a53a9a65d3b76d852674e63cb998a7123ce63bf0268be69de63531d9876a23f84e18c2e4723cc63072ad883d04bc12e0a1454b2bb8549869e1a657362733b88e023cb44eb2df8e4a01284ea37c51f32d88e5647c61e706ba309866cdfa57661872a18b2141ce30241c613b8a98b5217a5b176c5aada8ec507341ca33984ccee2929a4715dec94e5de612314399d9085cda6085611bab9a0fb83e853a14f9e6583edeaa1539f916c5cb4e2d4a4a60f75b1386b9e9a1539f79585db125859e816c4c5061429e4d6c3c07a8d75b0b13c84ee2db803a0f74ac32b08f29085c2162b853a321693a11bdcd4639386f52bdcaf69335afb2588d896b0cb3226f456f15b957569ce7da08a5a6f4778d811edcada1ed5a6b1d39c51698e1867e59a6214e85368798ece7ab5a638619f96141a13955ae57e2435563907a821060cb4a2d7818144ed5621dc95693d5c8fe2408d02057913a3d55a5f25b8b3543ecba264b90fa3345a5b7509f720faa0ad695c506143a019694c63ea8e52e310192e1692da4a6949f2e0fe9cd5694c4060fb9d11692dd8a7ef83ea83a5a4734683fa1019f2568eca4e84c5a0309086fa995593b356a87964bcba201a877d624d4e662481665c34b6b3d0871e5f7419b0668a6e19f80862da592b89c9011640cb9a0d8a299631c09a0d180d54d0c3ea0fc99ed066c49a06652132d2a89910dc35668b419b07a81f229b819a64b9afa12899022b288b2210843658387ea6c2963207a81f264b845668e9afa01a8aca22c884206f93426c498c66c38d5e64e992a0cf83964849a0164ad92e31f8eae6b0834e55858c71159a3a11280da4f89a0210c99ae2d782794f8c11a0d183ea7c0534306f8bee66b9a020d192126c38bb6b0f84aa31d443707a81f229b819a64b9afa12899022108b2e274934214a992a10d93e21198aca23f9b126228d0aa5d98a14f8caca27487ea1dc9b0a4f8a35223f9b126318d0aa5d98e110dc44a03681f22b49a462b4828609f843610e95860fa9a01691cf9a6c58f220a1592b5958772587419b29b84a264081f22b288b207a88422cb849a6919a5264a87ee6bf819a14a893e245894263393ee8d488fd066c1f22b288b26928199694c1f22b288b22209a52066d84262c82c2623819a5c55a5307c8aca22c9a4b255a5ba06798a9640c1f22b288b207a88422cb9972640996e1f9849a691d60e586988e252819a60c82c25c1593b14a9b0664e9b166c8806a5a087e6440903240780d20028149690cdfe37c5a2f014aa55674ca9629b59af2f0839631d599b2a88841652e0fa76683ea7f94ef3138a7a2354405702691861fb80563fd443b2f3843a8a94eef3bb8ef271a818164dc52e17a93b5645e1ea85286268394e7739d9bb95b6c3eaa92563f13597d5585c5367d55483007810151ac1c26ee4e7739da061519cb860cc823939dc3627c14da7277abc1347e6c61384cb7135a11914ac52a8669b0d313e6660564baf6719b1a27a9b01279e3ca55f452b220a1210e7e382af7431fa1990950c2c39e0c2430f27489de56d40db14a99d227689de036842e692830e0e39a460c784fa1409a410c7cbae645852a674830e0dc9a2e026839669780da0cf994a0148432698842e2b48ace27689d2277865e07684f6156a4b641d907e43d901aa4d80d669587de8e8430f14a99d2036843210b8ace3cd852a67480da10b8ad2a8c8289036c52a67489e68f48bae645852a67489e69c599ae015833e0dc838e0e59a2e6919a5e0268be63139a561fa80da403a3c60c7855a158830e6904c4f14aa30267449e72eb852a6749a6e2798c4e0cf83720e3839668b9a466978b9239aaa1e6978be6645809a695805e1faac05320d01a0364c4f14a955667449e714a99d22b489e66918c4e6978bc219e8289313d9ae14a99d22799a460e3a35a69589ea2928a362eb8c12212991669587ea2749615279cbae64599ae015852a67489d2279833e0dc839668b9a5e0268be62e48e6aa2b9a568e887deb0149e72eb991614a99d20b78ace2b289d22928a4e8d69a5627a956a0d3836668b9a5e2f084562fe845aa6589e669a890e5979656342963d2ebc52a6749e8e14a99d22eb8ad210b82892ebc07a2dac9d2ab04ab701f96d922bcb9a0d28be630c42832b4828114ae46e2b28a4a28d99162ad8b6a6968c4e66681d2369852a2ed8bbe69888ae695884221f87e6535452b2ad991614a834668b8bfa0b88da68c189e61208d1d279cdb63688cb514acda62da9a5a6458c4e66681d20258a4a2b2890214a9a462ad83aa279805a2eb947a51f906a249aa512dad9160168b6a) (ReplayFast.packedGroup 6 0x528d6a40aa22e32ca346b02a1fa8e98bca7eca6360f89901455c11a045a7ea8394dc771180521378b122eda8e2913a0e681c811a0268dc688389ca26d81f206f88c2789816e40e9026b1e83e20fa921266b9fb1371cbb6a38a0e671184de0778dc6252893e22094e287ea3a67eca2d20fa976a12a97ad371dc460778bb6913a072026a8e2839811a014814a40a9016371a1fa455a48f9eaa699371dc461f980d11f4dc4676184de889a87a06f87d288381f20a39e26371a89a222a1fa8e9a48ea2bd1aa8c782222d49bf6a7a689b88681167118052052902a8d190169f9a1fa8e9a4d25f14dc71379c46a1e81f27898b1226d88c2371888a32fa1f9371c116711809606f8052052902240d816d1f4e22622187d28868d761fb98851f4c4de6238912889aaf237183e210183fa7eca0e666b844a04c87d1371c886137a87a06f8052056902a32ca3462afa1fa8e98bbe7eca44e2e98dc6a02687b2c489ca88381de221a87353c895653568672218882889ac0e87e684f0719e25a0cc886222a20ea03c82287e64b788b93e281c62d37119fb293483462eda44e81c40bb3a480b90cac47278942471779545024c55a8b4a19e0cf801602482460ca87d681c80c20eb83928869fb292d907641882fa87e853a96aa2319e8e7a254b62d30e9838e0ea837a7119fb2886a0722e68be68b4677322188829dc67f7555828d9fac44a78944df6fd84dd9f5de260719d859f2cc8e40f903a3ffa366a0e83c60cfa5bb0f884cd622e5ba622894262a44df71484dd9f1c94253b56df60f89525314dc70d1a071137c4de37196dd9e8ea8e588677b50a95ee03295595cbd532251952d5b7e77a92fa7da3f6a48e87e972e9b496dd5cbe7da923a1fa5cba7819dec4a2a2e66e758f97f9371c49e1374d0750f80ca58644df37184de6d88dc61378d065cba6d357c80e6581572f0ae9686386a7795a1d4460399431341e7da2ccaa129e844df5a1972ea90a1ea1c2855aa2e81be598966a1188446117845288ba0e6789a0723418d0a027811e137816d5cbe8ba06f96ee5b497265cb86a687a870a1568462111845e114a22e8399e2681c8d06342809e04784de05c56875e8a8ba54f8e1a8aa4dc75a19b625a186e637161a79fc9fb144ec3ea7614dc72cca4ce2a3a48e87e8dc6a818b329338a8e923a1fa9cc8a462909aea6bba1a61afa1ea1cfa19e114848ead5a07244e83528864dc79cca4ce2918a422cc9aea6bb848ead58dc55a1c6e65a1849a9e356875a185ee54f966a093920a56e45ef1b585ee1d556a7116a0715a1d686126a6e55a1c48e5a184829b496a59b9d62e039a6e59edc3ca2b867b3177873155dcc2655d67a387ea78354c953a1dc952d9dee7529f6a4ce9238a9e87e962258d87725966773889915687e56d70e0a0714cbd6d69dc932e61d4dc7371a2195b5d6f25cd86a65b567731ac86be5ff676f116aba19d2cb8eb06580338695295b7d6de5b857f360097fe5fa8ab25fc62df0f8a2de3cda4724c7672b7519f760faa0b19c6dd467dd840686453333959331850dfa6141a1419c4d8321dc98419badfaa75f83ea83766d3b12a9d59b1c2f27e84e0f38397f196dc95e2ac64c71b8a74a06da7c956cd34a711512f2fa831a9318d1127bc9ee44ba5b556bd5ae1dc95b126bc6ae26b66bf24a8ab33078ab1982cdf6a7742d30b490814f2c8569824d872a3876213893ca8ce8f1a9fd4ab33428d8647791266f78ab190fc0ca55e62d30d1a43d482ced648261338d4a7b1691c70e691593b2e39939768c64a84c5bc32e59da14b8c1164b85ba707c9bc14d1c5be4d15a4335aa2d164bca526e9412711a81252bdcfae2bd590301699015a0c88a64b515f38d9a412afc05e5a048f72af88f504fc05204f50b7170915d1adc6b642d4b4b2d2aba99aece0aadd66af0d5ac359a9cbb69fa520b1ae92099a8c11eb11669f2e6a831999c0c6af5666357a86a255257bf8c097bd94cc7063bb5abf9f1877934bdabe3708d2d91ec7661daa5313bbceee91e611f0c983b57dee1ae7de8522847665b18b86c5995c7c666644df1378321990cf4275a663312585f598ac902138661f8dc8c751fdca7a24587f503ac4e203a660b057890597de1fe7e7834a81765ef2918a6a3ae5a6f8e888bd1e3c8be22d878e97b4c1b24e8d0a3069a6d559cd0a55965bf1beab658bacbb691347ff30987fd5ccc96e8ba572b5ca8f9a5cc4ed31c18ed29e184e28794ed31c18ed206d8a6a0ac657b9598cde903655b17095b9301c80e3015c6b35384e271a653b249961d638ca3616b4c7b6378f7e63848fb1c082423948b0a264a63298282b22b48ade23e8c7a2c98a6d94dc94602f652393089c18ffcad63cb4f570938ed61af8f55238cd0a238586394898623de985d63ae3fe63a653324384e1948cf8a61863ff3e2a3fd618d8623e598ed63ad8ea618555f34c87063d9513b44e955d941e5069489fa21029ce1948c4021019d75941dda67fd83fe88465030d29bb5)) (q (ReplayFast.packedGroup 6 0xf1c4ba0e7c94e7db432b24694f10c7d7ca41d40930c7a1fa0ca8bca0e783c60c7a1fa0e793368868092208a20e0ca8bca1f79d867ec84de0f883eab0fa0e688b844a35a9e26110a69e81c44df0c7a1fa0e793368868092208a20e01f87621378b9a761806645588ae40a8cb28a6834a81c82e202aa44922bc14625381550e7c31e87e839e0ca87d310ca3010e7c31e87e832a0249fb27619c460148bca1f788ae1f481de883839e2078b9a88648af7ec9c460f883eab0fa0e688b8c9e112a8e209e9e26355a21a9348b9a2f8a6b29dd8c311f4dd864559fb2014814640a902232c90168e4990288687d27898456631a0711f4cdb6a38a0e67ec9d869ac8e9e0d187d10cac31e87e80921f79d86889832a2089336a0c88ae332c3928f04c4f0468c8a7b18cce018a38922be21a889a20e35d9d867ec88ae81c8c4e1e148af0d288ae9e6a255313c4060198b8e07292e2313834a1f4d6a688b432b88980920c7a1fa761832a1f488270f8a3011f4c31e87e9d86024832a71187de1378b121f4a20e207a21a2e388267899ba688b8d5a9aba0720dca3c1209c31e87e8bda0229d8601480921f7ac7a40a90169ac833e8f947d30c7a1fa76180920ca8bda0229c4601487de0778886056902a405a3e60cf8372791809a81c432b7ec840671180521f784de2c4832a883881e886a4d2640906a8e0ac7a7899ba688b8d5a9e7432b7ec84062e99c460149aea6bb81de2218c4e056a22e40a8cb28a6833e93483469db8bbe368a3d62fba07264b8e92209431f0c787d20caa226318cbce0f1c4329be432b0c787d202487de761a8320caa20e20da21a0f184730f89e8d0f1d68243f91be2e884de2c48c6264e811688b9ba6789432b0ca83e20fea886839a21a1129e2604583c50cad68243f91be2e88c62ad3811a045a22e0caa0e50c7dd8602487d211ca2267ec84de2c49aea6bb91560c783e20faa0e6327844a09e9e2688683c688381f6370881233289c10f1c1ca51d431f76180921f4847288991567ec8bb201a87de1378b126ba9aee318888288381f6370881220d89c28868cca839913688b83c6789a7d60c78e9d0f1c3c60d2845681c43c732382fa417a3920f151376e9845a789a0720d283c241782f9332c41e97f844e44daa35318c06a8de877d11cdfb201a87dea0c968210190fe44091be40c815a055811a045a0e67898472078a20d11cc83611ca21a64ea22d1f4c7d28b487d27119d8601a80921f7a2262e8888a5a090fe44091ae40c901e20383e20fea0e6110a072318a21a0d58be69ac8c327898d5a11ca22d318cbc20e589e70c188f3020828d203c1da05647d37119d8601a80921f79fb22ec87d2889915626ea20e370839e0faa0e6112a8e21109e262eda072070a21a9349a2d0e7d156203a21a640839e41a480f37091561378b126ba9aee2eda8e283988f2051902a32ca8120cf83460d6a072867908a2fe992e3a4880d23cc1be07089c278988f2115a4b526ec1de220a8151f4dfb2711806a222968210192fa440834640ca072b1e87871159e250e8cbee0e8a50912ee872252a475024dd861f487860248db63709156886a20eb03a1fa51d81be1f49d861e18092370a20ea198db6886915636584de01a94761f88b9607289361df9e2661f9102112935e40ca0e67ec83ea05540931e18d561f49d861378b1288984ba88381f636a89ba88b8c864d79fb21018cca87e807e96a810a980a60e12b84c20e98092561a19e31889e54d7c39201e810202b80a255a4ccb761a7260cf810912ee226244a86633281be12e81ea78981164d7a21a375845a81c947687ea3a67ec834a4b854771f894754d7cda24cda88688ba1fa7ec806a2e884063134ccba19a226332a21a07894d61f8a1fa8e99fb2042840612b9499332e866368933688ba1fa01a8ba20788c4e0f88406a219fb1313c15a8e1ab4d1e1c7d276184de2c488de883988ea1987867dba226a1c915607a828e8b480767eca69a87e8bb2a0587e288683ae2eda2a22058909237c1f627247871f49d860a387868868d7680da1fa8e9a8ae971478713788867dba87207a9e2604583ae4cda1fa01a8ba28caa312052a81640a89568d197765c587860b0829e9c4a1ea12c873e4d788dd1f4dd861f48c4e88984a233254772208b96a054ccb7118dc288381de36da21a1fb94d6220a1fa8e9a4d21259475313cd567118c4e8838dce36a8cca88b4dc72e3888aaee4ccb8869c46371a1fa8e99fb293484063324dc73218b8e222ac2aa4d4c4f077888631394d612e84c65ea976210183fa7eca0e6110a0720d5ab8e8864c4f22181de35580521fb87e6886a1fa368a3a688b9fb232184062e98c4d1f4dc4676184de2c487d2371a21a538a20e27281f206f828e78980965daaa6287e576b8b49c461fa97698b4c28e10c98879c5a6fd5dadc467619aea6bb9fb28b4a8a20f883ea839a5fe0a18ade47054e376187d24558dc68869c4653888829dca48e87e54e31fb81de0149886) (ReplayFast.packedGroup 6 0xd29dd5553dcd20d29d754d7d35e88442070818229526d49a46d54f353c9fa26e483667dd54f353c835a0d79c354ddd376691960553ce18e0d89c09538c1ce07580bd535e0ca7e583ee878549b0d4834a7dd53fb07181da6d751bf0709b9139dd1be39d53f77889c921019dd54ebc40675a4183203845206083394d7dfa20fba0d546fd1be0d283566e452e377583ee77e52776f58e9e6d751bf7e89c360d1a06146ec9d267451b78189f060d7a045455e6b691c8f6544de2027e7840675c506b73e81ca77b4dc704581c23714c2f2f98c2d316e8d231650332f0a3d53eec2aaa2e4f478c0abe9368cb0eafe4d7f96ca311333e34601b4cb329fa691316d39e5028f8a4fc4c4f04589a1056d3ae4fe93923df93f5054c1520018159310ce4217d4c332938ace3d746b708c86b52ffe396a0640fb8e580f922bc052035480f1bfa9fd1ebcc0e31647877a598f11dfca3e24344772cc81090e8d69e9058eca28f8c0d055d5025438f7a54440bb28f8eb9024cbfa3ad80b901ccb1e619405b1f787ad004c0120e8805a3188432711ab8e88680720d596a501cc0120e8805a10cab8e8868c62711809221e9d864558052116a072026807222aa20e07787ee052aa760354073024887a0e8805a10c8c62711ab8e8869d86455a1faac58b96076a815016c0120e8809221e9fb2016833e0559c46116a0720d2a21a8a887de20ba1fa2ff80722ec877e839910240c9d860fa8fb9055dfb20d196a5016dfb20e88012024887a0169c462ffa0e676180660fa8fba40a8cb28a682fa2e6a1fa88683ae20ba2a1016dfb2024887a016815681c84768838bfe8399d860fa8fba40a90161e144777ec83a2024887a22aa1fa7618bb22ffa0e60fa8fba9c7a8110e8c09221ea2260e8a21a2e39d86333880e0cf847671188ae88388be35d8bda8d68c42a7183e2313a0e522bc01211d9c46333807a203833e024a226761887a07d84661139e2683981160fea882425a3828da815201aa80e22b480f004a2260e8a21a761845a81c8be6116a0721199e26113a0e632283fa90144770e8a21a11da0720249d86014887a2039e2604581c2052902a3ff9185203c4660044477004a2260e8a21a7618cce0dc84761109e26839811e0708dc630c43a388980120248da22fb9d862038cce66b83a2004833e113a0e62fb8da266b87de024887a014a36a40aa3465a08c31333c092761a22621e9fb21018bfe839811a35f8fb92ffc44e004480f0248012055a0727618bee368a2262039fb266b844e8398bfe0e8dc460e8882e22f4bff024887a02680522ff902a8da4bff1f7a3464059682791a1fa207a20d203c0920049d86889887a101a25641aa3823ee844e839478702681e603341571168013024887a88b880e0048c627118156886878681c8356761915601498fea16a1fa41d88aa409a20e0778149268c0520708ccd1e1c156886880e0048c627118432024887a0dca35a761a1faac591562e5a8160708785055c80e26880137ec80120559e26112a7f1055dfb23d1a21a055a0720d2a22e024887aa1090764099d8645580662ff41577ec81560044f470049fb23d1a7f1408cbb201c834602687e6851a8393d1c0922039fb2004815681c8db688b887a1129e260279d864558066071814a40a90223ff9036a10816e0cfaba20d188c22329c4688381f620d883249d4157110a7f1004dfb2004a0e688b8c8e024887a05540137ec80128868b9a88b844a789844281c834aa109076418a80a76140137eca22e024887a00491b5055dd864559135004c80e7eca22e024887a1129e2646e844281c809e7619156019815640a902240d801287e88aa88388ca072816d004e3460b3875e3d1801227881fe087ac5e7b151bb7ec91ba1129e2688b9c460169d86b1e902a3ff91be0d1844281c51bf553a8425b551bb203a22e024887a0f8841e46ddd86839915632391378ea8fb9203c80e46d83e27a3913546dc80e0f8a22e88991b646ea0e60fe9d8546edc46024887a110a072ae3a21a0d59d86014844a78981c20458ccd46dc80e44de2267ec8d9f1019d85203e22e889809221e880e886993a46d91ba8e4a346367913671191be839a8460469d8546fc39231084162f58bda88ca1fa8db95567b1513788b809221e993a46fa38246da3c644d918681c5137024887a110a0e6761811a0148155367e22e024887a64e91be8e09fb2367a0e67618fbb019a3b5367c09221e993a46e8cb27ec844281c834a8959d85203e22620395b2761809221e80523678396105a39d203e226024887a7ec9d86019880e367e0e6046815635fd0228e4a881203e22e889880e7119d860eb844281c844a7898fba88381f620d8109203dfb22e9a22e0169d86203a0721158442789a0e6a22ac79203c05a024887a0d1a81241aa3822034ccfa108d7e0524c338f0a1f9246c3e28d743a320d83a1237c052045992a9ac48af04080a2a13459b2e8abb10e8cd9e0e844df1668a6d12ecdce20d88dd))))) (q (q (q (ReplayFast.packedGroup 6 0x54043b3945a56502ccbc6ada407301c849a02c42977e89d760faa0d5048df9683283ea75a40b301c956201c849a0a5807202c812288c954e0ec96623599fa283583ea203c4825ab43b339d810a2c7a5f6208a2f6055c28e03ec07603e412302c8a3201c829602c81229c28756055987e2c784825aba6ea35b95020758831055c45e2d0412328c97c902cc07202c8e7646d873e0ec847902cc2969c280727a580b28aeab1e12096aea6ca6ea4e0896a35b815604898ce23288321cf880d20cc75611781e2724412324da87e63640b35ea97ca1cf880e68d83be2fcab1e120847a5aba9b225a938220c82862b480b20484b1b99e8f8e3de9671233c1563e08f8e545480f35b8b1e05598f6078a6411dde76a5414297127807102bccf695e407301c8b1a2c580ae0a581ea5f288ce39d4297117a58a63c8b169c284ce33e82961dd9e463458e76ae1a2d91ddc72287642979c28cf633e8cde244a3521dd82963488c3a2034d233e1895262e4c3b63c93ee63089466268c462e6d69e97442973e68b9901ccb1a02b80722c58296203407312181f25aba6ea01c93810a5c45e96298f22c5a70a1338cfa0a58c3a345ca327914c3b501987e7e7ab863a89eb6153a2090a5c9128d4829630e89625b74c3b6198b9b25398c12c6c0ae117a70a36d8dc212284a25ab8b1a339a45e91f8b9a49493823398c3a4c6977221b894624897665df87c6afb8aa22ad920130ecf8a5de4b9b5d494725d2975e253a1da3d0a2052c6e70a36d880f39d91b60eceb860a3427355a9ded02be70a11e82722c580ae77b9dd65d883420d29b5e7829e1e0ec8bb62058b1a63c880e1814b1b66799a23ad9aea29b4b1705e97a2234d7562348f923e69785234d7823e5978d05edaee05e8f9a3e1978905ed7823e2979102bc27205e88d239da23207da5f62328d6e2c798ce0a3a96a24280ae9fb48d305e84865ab82729c28c3a2c581f64e0a6ea2328d6e2344b175f288cf2338e29234c8ceac3417b05e827291ea70a13388d255381c61ddccf61dd48d39c2827213383e205ea47a2ed87762348b422c681ca2c58d6e75f4b432ed88164054b17072906a75f9d0e2fa88ca3238e9e4168d15234e70a91e84ce2ed93fa1ddc7763e68f8649aa57a542477754092722d0417b09c817a39da2321dd81f697d807335b80711dde47a9c2954e07182971338cf62e6417b0a5817a0719d7d05ee70a09c829606f84ce2ed88d235b817a20590162c6417b2c5817a0d181c2734417b9c28b162fa809e47697ca0f881be11e9bd649d811e323a7ca424909a3ff90da0c8855a1dd88c2348817a3cf829263c870a3a8a4111ddc1be1dd48d306f8bb623488163b6901712e88362289c3d3b6c90a44b8b1b0719d71234c1be4768b1623491be7344b1751a9cf9234c3e22fa83466f59276323909a4368d16230877733e89c10a5e70a2ed827291e8b9a0a59faa83796da75f42979c2827291e8bb62e6848630e96ae11e996a44b9382a2497ca1dd8296234984e34288ce61b48d33e0960a233d7a27a5429744b985223488ce0a547778089f065b69cf90a5d8662c58b1a2bca70a2ed8c1291e8cba0278bea49699ea7349b927ca80520458c8e38a8f3e344829647291c64059026034814a1dd910938ad8f228ccea29bf42974e6939661d8d122038ef61c191ca56f97fe5bc919638a82323b6829628c525b0d19bd65b69b3d44bcd6e5b54c3b2ed8976a5aa89d2e6c4ce49694c62d0e57a9a2427312296ae09c897377e9dd60fa9c9109cc4a29c28dc236d8d5653d8972494827281aa2167eaa2069a7895a2518ce65dc427335582728179f9e834a1fe0278c8e2e6ac1a3df912d09ccd5623282725df9b9a9279772251976509cc8ca3e28f962568b4247282723ff8c3aa10a061494d25251f8f8a34b948925ccd565d4947225ca05e7e7a0d287f809e2e6ac1a3dea206323912d25cc94e24d974a25c974d53dc4a29c28dc236da5f688c88ca56c8e762c794f6927810988ce06a885834a7ea56d72329851476d1da5b5498fa06898d031c0c64fe618b321912d851ca6aa3260733b7a77d80dc7de2725f6f39bac197b1c1e68805e8f40d900d476d1da75c81c278651db07781d272440a702991d922bc09a22b53fb4fe9c920739b3d791d7ca12e91b570fc90e271554f5539cf938ece3a8f7a64d630d8c26108f8a62c5ba7612983e3de98455d6d4ce5348f7a53157575d597523e397596bbd7565d48f825d75aeb16385f53dac45a1148f6968bceca2a88109674dbd670e83fa6cf593b51082be55058c73598d72887587f891a1895c5e0b286483ee7dd54075c59c314fbd3ee4e58f8a501453325785315f2d7cab1aa0455f2d7ca0d1ab9e7dd57cb6e4834270257ab81a9faa0d19c3d5ddc60eabf549b2c3a8b946dd1b6526a18e0d09fa15daced2a2e5763775834677b57177e7834681756d770c9b3e0729b5d49dd27670f56a75a9a1f21fb9c2d5a9c7e21f99c3556cd06a55381ca55ade1e) (ReplayFast.packedGroup 6 0x28695d61a6896e3b651f737eabc5476e75a1c391da4728e1a54b9542984a6be54d51db39782ba177953a5a3952637e86a628651cb510942650597ce50b51c73c28f1e2c08a8e8cea6f22cb889e09d9ec146fc0e657c519f1af94a943be48617f509b5be80e6612506b9b495293dadb3a9299bd13b6e9568ac4d4796b8b2d318c2ba5464c3b5118c0b0ae95452e6d4ce60d894661149e76cb9b4e0fb9b31234d68650548cf1019d5121bdfe289b840676544cf13383ee0fa9db11c7e10615bdd221019f41133e0060fe9ce90efc1da72540c725294bd004c01201cc07211580c5060d6a615b40c701c845a0b888ce0dfa47a02a81829c28c620318442114871e0ef8c3a63c8dc21228ce65ab905a05098f275c81229ba892225389463d089e692798d10efe70a23380720df845a91e83be1c782e21338dc23388ce6335886e2ad810a2a8883e302a4f1133c072233837e031845a91e83be1c782e29c284ce33e8cf63378b9a90588d23518aa293c8eba3028e0a8c14d4701c871e03188ce0df84ce02aa8768b648d30b8845a91e837eaac88d293c49e762798a23df982d233c0c601c845a11084520ef871e0b8a70a2338dc2125848a47696ae30e8f6a3b689e647682964e08786048a6ea0d887ee3d09dd653988ca92794fd279cce227948cf031807211684521c7a58a4fe8d21031c07211682e2123a47a03180aa060a70a31884825ab849e11084520ef8296048a6ea3598f4259c40c71b984825ab848e1278072116844211483be1c7a70a23387860a581229ba8d663d080c65444c3b23f8c3a20c44df16584dd30ecd3291e83b12e6c2e202ca41668b43bf9c28db60ef468b21e81490efcc3a9c28bb601c8bfa1c782e20ef845a91e868a1338cde2e6468b01ca70a30e8bfa0ef868a17b83891a2c0721168bfa30ea70a2ed8c76120871e0b8a47a0ef8b428b2868a8c3ac4a5ab844247693829ba8d6e319c32a5404c3b0e08071234c33217d471f12888d201c871e114a5891c7c49a234849201c845211084865ab871eb12a6ea048919e0a5471f12698f201c871e234a47a0b88c3a9c2471f234849201c849a12196ae1108452b12a72a9ba81221c78f425824c3b2fe8bb63a8a5d1234c45a01c47874269b3d09cc05e6f04157248894e6134073055807234ca70a01c815630e82723b78d4631987862348e76b0591b5351cc9210c90ee8f74c675e8815509cc1563b78c3a01ca70a3538d465e88492119844e118847e20c8f6209c96ae2908a623948e4604891be4719382476906a0e9a72a1c7856631997d5471c4e227089c622aa2ca21282ea0e99d069ca855e4d5936544bd88e62698b224598cd352c2562b8483320c8d4a3e3aac5352d4c63e49505316e0ce79c89ea8384c3b1b9815509ccc920b78bce3bc421308484ed055c0721198c3a055912e01c848e124847e34891c609c83a64fe42732d096ae3488462113a70a32480b2b0f827247282de3188c5a4768d4a27151cb9c280b23488c92048a72a1c79ea64e089c63528c5a4fb93a63e0938d316cc5a2e651c744b8156123849234891bf0eb93f930ed12e63c848e0554a33621828d15be1fe70c87ea87b44bb9439889055c0721198c3a126a70a15b84ba30e912e28c815655842732a8a2f209c8ec9426dbd60fa9b91203dcfa75d9b3e63f9d6d09cce3e354415709c954e071880e39d810a2a8909a055a5f68bda4aaab291f5055c15639d509b2c7950235ea6c530ec4ba44b80729c28a3230e817a39d81f6553a5f61218b1e5ab844e11881221c8986635e8d1783583ea7e84c3b05e84ce348843246f44bb15b912e9c280723248bb62fba2a21198d528bc87c6b0f84821218d2205e8c3a3a893fa12ea3fe2404c3b9c280722edac3e121912e1208d2210c8c922fb8466791909a61f8c3a25489624f48b9915be70a01c912e63c849a15b93261dd846634591bf09c81c6553516701ea3e544bc072365a709442c252594509b1d9876a98a4d1731893f901cc0729c2841e3454d23348a68a5318f86542505b6e9963a3df8f8a62d40ff00a80fd405c01e13b4edb51c948a3e2947d23fd75a23f8f7e3e595092d2c82e01f8c768a2a32a2d24c3b630894e30e4d17327898f0a1a8028c948ff5458f8a541407301c848e34547af01e898d01cc7ae99480721248d150e8d04245940731eb807234583960e3a5f23afa70a10c96ae3188bce0b782ee8f2a302009a5fa0e88cd63368c9a27288fe53682fe75ca1fe817a20687b98fe35981423484a3310ca7e1236e8d2236939d1ebc0721eba70a10c84929f847af34580723b68396123a70a31884322f382de63ca58a959845e2908a623918e4e91e87ae8b298fa8c08a3298f94da476a1fe8818d6620c4edb1258d179c2807210c88cf2f389e51ebe40e1eb4777233877501cc0721248d1502ec0ba3034e2b03693426574d239a29501345c0721238bf3714a8b91a2e52228c8ad61a24b4337fa44528cccfe326a52120cd4ca5438f96)) (q (ReplayFast.packedGroup 6 0xc8da29b59671368c0323dfa6d659b4d475898f7e5884a9f00c86621a39b622a782ba9b595412a7cb36933899a2a39672480966d262c032204e4ce29182520aa86c311782a51aac03269742371aa86c107bc8a2970410f00ca7d903fe6d600cc23603f810e3f580323f19b7a57b95f23dc8b1241a960607ba9421a695f61ef8faea5095f63dc960a387a5a242642373eb82350cdcc220cd423700c8fd608d8e5e3b6423703f80323f58f722c4823641a40ff00c8fd63dc80fe90a899e2a7898a23840ff3eb8fc63f380323f58f721a391c603f9606582960257295fa29f8dfaa498c1e52f40ff00c8fd6043952a005e3f600540333f18fd600c881203f8f723eb9676386954903fc8123f5810e0948f223c2868e03f498b0658d45204cfae3f188121a38fce00c8f721988696058898a4d0a3f64718a19262c03259d48133f182370438016a5684e23c78f0a204a58d00ccfce3689b7a00c810e08d868e3c88fc61a5816259b8e5aa99898a971962258d965a2508cc29924e5b57996225929abe58d423736880323f5a42a267a7662908a462a78f221a38696058a66e22f823609f92f616fa2aea2d9a45368c0323f18f0a3c78f3e0438b02476924230e881301d8b020058a9aa56a3f62cb8822204a33a08aa6aa01089de9cf8da22d78b6e9218e59476c0323f1a58e30e51bf5b196ca92696cd08ddb7a043899e99ba27e09f946a8e583a69fb403300c8f721a38f223f38696058934247191d900cc68e3cf8e5e0948fd604380323c88f0a03fc69692180fe17faaf64d940ff094ab3609f8236b1740330438f72005a4be8fd8f1e3c88f0a1a5931a0584017094801600da54d005c25295380fe00580320288d7d173c5ce1cc519f26788bd3b6cfc658141ef0ab81ee3b650ef01da6f5043c10e1a49272426cfce580410f426869249c8f723f18fae1a3810e43ba94223850ef6de960658295f257b95f64f195c9043d2721a48fc63c8909a04385be267a42a22fa66e2908a4607e85ca09f92f611585b1426d2721a4810e4268fc692185c9426d09a1a492723dc8b123f19069426cfc6426a3f61a492723f38f723c88fae5cc960258295ee57d9bca2ac509b1a4927258148ef55280e658e45cb172a2ad043cfae04348e36009605043d2721a48fce04396011f0c8e211294e6068948a8ac410f3f1810d1c7e5b28ac44cf133871d043c10e4e7869243b410f3f18692043926a4e7456f4269879043cf723f392721a4939e3c88f0a3f1868e1a581622c4810e4719069043c60a0e387c215b827e23b8cc2582919e57ca3f65cca66e24497f23b5810d23bc7c22c4960a51f93ee306846257da40a41a456f2c482769aaa39623b8cc2467856e61191be5b8456f8fd973253d9a4a58295f61188d0a133856d53dc1320f788ba2d3a65d23bcb0223b919e4fb84625828c1a57da40a57c48ef26981426d3997a0738ae272688ee06e519f51f96091f0d19e1f054bf8fd95ed52ad67ea1a973d4fbdc4e0769d894e7c69249c8f724fb939e52f8f223c28fc61a38696a3b8162094869a4d987c2094827eacda6aa11194891f0d4d252a94ce50e87c296053670588b027b097be4d954bf4fb8f221a594e605848e323894bd4e7d3ee3c8869605894e63f1869a1a492723dc8b1241a8696058869249c939e50a54e7111845e3da88e307681ce723410f54a95ee57d810e0598a2e238410f572952a093810d52fdb3a0719b59043d52a57b95f6342810d4fbc68e4fb82ae8ac82523c88f0a1a58162a3b926604c812a522c25209f8d1a0b7808296c545711083b51b0c6c2a1597dd467d19e53453ef1a38b023c78f223c2869605893ee9bc97be09d8d1a04c9ec14fbc6960588fc63c88f1e1a49272582947e86aa1ae33093ee4e7984637e96294fbe1ae70393ee0769d494fbe316533519f46794551b0c6c24fb547f57286be54a546b69b8d19501e78687953efa1896b549dd27659b53d355082ba51053574d5973949cd2723f38fc63eb868e1a5966e59d95e6058889a570a4863f38fc659b8fae59d868e57986a63dc954630294466de96224e7963625093d2437a95e1249a454f4ced66f7ab323d3964a340819e262a9c94e7c6961a38f2226781fa22fa27e117a302692527349c8fce3dc8f1e3c88f0a3eb8696058931a4d0536704c8d194c6d3661a3931a330939e494ce5e494539f09486961a38e5e1c38b024f4939e5ef9ec204c90ee34653d343ba1cd4e7d39a25ea1994e6cdfa59753671a386624d9539792195bd4d9d67257886a649653575c8a5de5c353431a38fae3dc8b124c680e655285de25e95254c6d63a57485de25e527755080e658c49a72548cc2269497b1a9897949ccfae3f38f721988f221a391c649ca3f6286c5de59c965e57a962637e8c1e286869a998869eade95c549cc68e476526b1248609476e3f61989202476525ba4b923643aa7b1480e3f639792021a9a92e48d90ea1cc9253921aaf5480d5da57895ce1778dfa307a6be) (ReplayFast.packedGroup 5 0x34646ab1a5816203f803200586aa23ea44236e8b12262897a27b9b7a9d78b362bd891234087be330abfe596962207b96491efd66e587965649d87be59149ef510abfe511497b5059b7a25e498b58d953250c979a58c48fb955aa6a92f943a50b924a50c924650d8d2a5118dfa2ab8c2a12594191aac98a6d880fe0058dba23e86aa0ae897b551953a54b897a550498b1a5816203f801636eaa6a92f9b621aa81420ae8989266cdfa9a4498b551953654e972e9e08dfa32c497b3e4a5dd23ec0322cc47bf1dc8a7a1ef89ed07bc7722bb81ed204db066c8888a66240ff00ca44203f47c30d29bcd1aac2ba54c410f58188fa59b40ff00c801603f810e918a75e9f68b36244868e1a5869205896766de96361aa985e62598e66329abe60246ab58d9b7a2bb966e59296221dc8d0a33081ef1ef9115043c10e51180ff1a4810e005803207b868e1a581621aa80fe91887c25828f9259c47c33df8f7658046ab1aa9b7a918a7da38687c258e93565cd47c354a8e1e091897a46f46ab2c488d107bc032933825229182a606580ff00ca4ce2a680162a38a72043868e51280fe3df942903fd42a387943a07b80fe50b41ef89894ad043c692043960604380322cc95eeaa4801657c894629f87721a5958637e81429a4a04a57d8cc271b9601043c1be00c810e2048c39043c68e00580321988696058810e3e48f7e59c963a92f81423518a8a251a7da71b939a597aa069a4964d043c10e58e81422cda4ce2448a722a38a9a4e6965e286aa069a48986593410f38782ba9f68b320439532091953a926952d043e4ce291a7da2cca75a8ac869a4948e1e1cc90de4389bde463a92e8668e7903fc5de926401700ca74e1a4801650a8032910801600c8662511868e50980fe07b944a043943a1aa8f929b594411aad416928912250841ef8b8942e2a28f7e9b591c903fc5de8b8942e2cda4ce094899a2918a8e0aa944250e869a3e491f5005c032910801658180fe07b952a1aa95f6059868e57290be44895a907bc0fe00ca5e503fc0fe005960600c960a3dda2e257b8b3625ba5b657d40ff00c80169b59601005db6203f80328b88d5607b97b200587c23e48c091f0c2ba355968e091a1c644885fd07bc0fe00ca2e21aa9bca23e898a07b82ba1f095352a7c45e8c448fb3e48f8659d47c35528ab255141ef0ae952d03fdb622a7801603f93d1005c6aa138869605880322c08b36933825200588fa28daaf65ac81ee1f04a9f2a79b62))) (ReplayFast.packedGroup 2 0x5c6aa1a5816203f803200588fa6d895f2581960257e8dfa225942a6dea75e2bd95ee95a95f5225ccc20508952812889523ec6aa1a5816203f8016955aa6a92f9b6257c942a58195ee57d95fa0508a7e251877226646ab00ca7da1aa47bf17faaf6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,539329297474124327441930),(4,34418554940),(5,30254661821),(12,67486397),(21,1894364531653877769),(22,15695472822345),(27,22280832846357),(28,17622300164668),(36,2300824817416120389799),(41,8670640303837831),(43,4620674420406049442),(44,17625668504248),(45,8670640303840903),(46,2365677498818774552230),(47,27952979976),(49,1885031734360116854800),(54,55399466),(55,6837403560780425),(57,8812358572575),(58,7259132839403140),(62,14591116779657),(66,26887659657),(67,8953905203446392),(72,3429362083093313581),(73,8988944883603087),(75,49370763),(76,27295045803),(77,27827707019),(79,713739135548108042061222406),(84,18427031855117),(85,4042486451805650961),(86,8953903056781441),(94,4584116889686442536),(95,6838846670840452),(96,4186672297880359484),(97,3735817411837107844),(98,4618383303241695294),(99,27025810055),(100,14321487258247),(102,4439367833957769871),(105,27827715723),(106,7296518382493316),(107,6836922119429764),(108,7296793798316167),(123,1985389600142301769),(129,28493818500),(130,3500503850672786564),(132,25012299415),(133,4512235081417716915),(141,8950049662385215),(142,4440069733091471014),(145,17063653700126),(153,17477874295340),(154,25550470798),(155,2309344500499629018244),(156,22279225379337),(158,16317984118956),(160,55408788),(165,4185966820502566957),(166,32405564111),(168,10066995192540174),(169,21381065870),(170,25543128214),(171,49888910),(172,25543126158),(173,13078081645710),(178,13285986214444),(180,5318266220830557223),(190,20075359784997),(191,14311925762056),(192,30646816933),(193,15691170269828),(194,31321311876),(195,55397013),(196,20210784423430),(197,20217230544935),(198,20217226874374),(199,5318230894447972389),(200,20217230544390),(202,2217327442460668109328),(203,15418957791290),(205,1182883714414265782815),(206,15829951401606),(226,31320526473),(231,8458294943588881),(232,4885920312468735010),(236,4620674626709980322),(239,7328118302055433),(240,13689750181400079),(241,8458294955917905),(242,31590016667),(243,20492646372874),(244,33603546797),(246,8812267649988250),(247,16105367230090),(265,31854512772),(266,31859234459),(269,3699312110344713),(270,31859231381),(284,43323949),(285,17622429147273),(297,3429292678999256210),(301,51216927),(302,7895482993009233),(303,4331351331427132047),(307,8390121213713453),(311,4006810751190003367),(312,105667),(314,2310247085608601717892),(315,25012299410),(316,32529542323),(317,32528492178),(318,32529540754),(319,8739150377304607),(330,8318039591262733),(331,16792833575060),(332,4042416641282449937),(338,23380213668425),(347,1201772164617600134332480),(348,66928273),(349,16042288302741),(356,16866527512223),(358,3840053625231882),(361,4006810751191576243),(362,13081444705446),(363,17208109275802),(370,17068247777337),(371,5769115597764849193),(373,17556808238785),(378,32529540757),(379,17625656948919),(384,2069753352429886537745),(388,66945726),(391,8776878598490248),(392,51182622),(398,33738286738),(399,16105769883291),(403,13081982624938),(404,529828845200978394488836),(414,30651282085),(415,108180),(418,9443501363434500),(429,2201912505165442591),(432,25677345942),(433,25012299413),(434,16656067552917),(436,66945723),(438,25952075406),(439,66945719),(441,130753),(442,66945695),(445,66965179),(455,6838846670836868),(470,99898),(477,4584399468463456784),(478,13449172698825275),(479,16384415077518),(480,11406619797654020),(481,3392699551301261832),(483,2236315537693892510882),(485,4403973803593798316),(486,55939717),(487,33480354509),(488,14872049166469),(489,15696548434117),(490,14595962014340),(491,2365677497984727978630),(492,15696547383940),(493,16245355268763),(495,2291654431117468009005),(496,2364178425472197347848),(499,617602501568634256439709316),(500,62229157),(502,15833181032070),(509,2996110820121608),(510,11548799724179985),(511,3027304756852055626248),(515,2143359760745825859596),(516,9023445422637133),(517,16524007018121),(521,51726893),(524,4476030498623259152),(529,15970888681608),(532,45137964),(539,4259575138252529709),(541,16108059989642),(548,5984022706571452940),(550,4476189295799853),(555,4758337235311401481),(563,3753476315611683365),(564,4474759319295934480),(565,50364474),(566,307595385369844083147812193409),(567,1371630312441518601),(568,8738939662041152),(571,4582845708204831328),(572,49367685),(573,32131618447),(575,4584398364656861712),(576,14321487285390),(577,16383207117966),(578,16383207115918),(579,16383071587470),(582,22591899693),(601,33611420826),(602,31998188233),(604,3392699552106568206),(605,31998188177),(607,32400841417),(611,31456319659),(616,1025164800434560570377),(617,8317820650936849),(619,6885976769963000375),(622,1804294742154155017),(633,4257390679752448008),(636,11976244269723733),(637,23380216818196),(639,31854774933),(641,32400839327),(642,26210255425),(643,65383060),(644,32805062804),(647,32931924617),(650,4512343263576635),(652,34409109669),(679,50151062),(682,17625805859516),(683,4088545417140809),(685,16315023723145),(687,22279761463817),(688,34423822559),(701,66968801),(703,7519155002404807706),(709,8459668278018600),(710,17488096068193),(712,12393708111573072),(714,34423030473),(715,59093200),(716,67224265),(717,67224272),(718,34418831568),(720,34425136828),(721,7894725453447199),(722,1135521116681412915833481),(730,2346201674310380974646),(733,16524537583779),(742,2291078252523834876480),(743,4185825808144715817),(747,4403831274281687125),(764,30115199120),(767,4493234828721066628),(769,1163855207281272557227670),(774,2310319204286102545),(779,6489413298764664871),(780,34426707155),(782,17063674441793),(783,213845),(784,17144351912616),(787,2002275000848751113),(789,4494115958587740834),(790,2254040225464574048298),(792,11566095552529),(793,2217651776130050466320),(795,1996074709655453241476),(798,2347211964076680849473),(799,17074703667368),(800,14254623869373444),(805,16318115456154),(809,16451657373322),(813,3393193084382375991),(815,16039743163029),(817,65373792),(818,51726985),(819,27297354648085),(827,8670639898856598),(833,7895062595785225),(835,7894718998413855),(837,2143215012097314281997),(838,8316179056717869),(839,100027),(840,4584116889680151056),(841,1211282183492808139695266),(843,34288818850),(846,4602202692574348450),(847,17556951106722),(850,17209720673427),(863,6836922118378628),(865,30254930627),(867,32140284639),(870,17693851636392),(871,4618309491118594597),(873,55407795),(875,9059457927827623),(878,34284607647),(881,3842321367702025),(888,605507100067199196887096),(891,9024343214477989),(892,17212950832818),(899,2347067214203172192314),(902,13213634720287),(904,11407790846519817),(905,34423822491),(906,7436844632406061),(907,6874167928717329),(910,34426713337),(925,4185966545633048617),(927,33603810979),(928,34288819390),(935,20493313791503),(943,17625670340792),(947,32932193941),(948,34268069508),(955,9024753373904034),(956,1211143742593697291271330),(957,9024753373902498),(958,8847113526539938),(960,17075108172456),(977,16245360515237),(978,13449243308649534),(979,13449243308645438),(980,9466659827618822),(981,984165112332262958710294),(982,4638442666026172607),(983,17626477227246),(984,17626477227198),(985,17626477223102),(986,4257883673281452552),(987,17557085609150),(1005,34291184369),(1006,7894519029247120),(1012,4295601049061874729),(1014,65397473),(1015,65389249),(1016,32405553809),(1018,7009926146103710212),(1019,25281785011),(1020,7081983121665035268),(1021,5316783586016496644),(1022,7732335187937758230),(1023,203559),(1024,7298155903778819076),(1025,208749),(1026,66970285),(1029,25012299397),(1030,207625),(1032,2002453400643193353),(1033,201485),(1035,12886359923020351),(1036,8742249091649701),(1037,199439),(1040,207631),(1041,9059389608657079),(1042,211743),(1043,8495405234754184),(1044,8742455384328392),(1045,219935),(1046,4584398366280057420),(1048,201509),(1049,28642218644),(1050,4474761657637191744),(1052,29046954149),(1054,59091664),(1057,217897),(1058,33348244135),(1059,22076165223991),(1063,213805),(1064,217901),(1065,10381453501928454),(1068,4620003845936816173),(1069,2264092119917320762935),(1070,215863),(1072,4512343256755734),(1073,213819),(1075,201533),(1076,21793346703397),(1077,66974433),(1078,208751),(1081,164653),(1082,222017),(1083,28501158537),(1085,201541),(1086,1967304213336971277),(1087,207685),(1088,208709),(1090,17480567057563),(1091,215881),(1092,217929),(1094,213837),(1095,217933),(1096,66962103),(1097,211791),(1099,4331351125268684881),(1100,2217868582376511709317),(1101,4258729338926561325),(1102,4618309484537992741),(1105,2310108304884669001),(1107,219989),(1108,2069644981265318058560),(1109,2365785408869195929226),(1110,7444245549811274778),(1111,33619830450),(1112,7083676930625537058),(1113,30645766793),(1114,204673),(1115,208745),(1117,4510276845343252),(1120,4476743217087007),(1121,39487557129),(1122,17209718551703),(1123,215929),(1124,32400837777),(1125,7155734524663464994),(1126,9059526105207433),(1127,16248049338513),(1130,32936921749),(1132,6838365632402564),(1133,4185967782859405353),(1134,8777843493670038),(1136,4511953607513954475),(1140,2374900024502786814614),(1146,217969),(1147,1215699564763461003055748),(1148,4168023892815326354),(1150,45118508),(1151,34426713271),(1153,8777707397673143),(1154,4512335069474330),(1155,34288803473),(1156,16524544678060),(1157,67239607),(1158,12804953034917),(1159,8811376984816277),(1160,4511953607520000666),(1167,13081444705449),(1174,2310319748266096699),(1176,4620001234596714541),(1177,17207031053978),(1179,2365478984454559264776),(1186,66974415),(1188,4403688672367798284),(1189,32932974757),(1193,9023988852352533),(1196,2143142813759340562441),(1199,2143142813770081917481),(1200,2365586930111887994916),(1208,1737062170685143538190),(1213,29176981141),(1214,2678969353654309),(1223,16243074091053),(1224,34426706108),(1225,17074570515112),(1226,11440149525961220),(1227,4584114689855250495),(1228,15899748822678),(1229,31326309001),(1230,8457468047871632),(1231,12428894635872336),(1233,16792832002105),(1234,61164169),(1238,3534861210083680886346),(1239,2180901767518229657645),(1240,22586398345),(1242,2291726769222783893007),(1245,33336414265),(1247,16655125669525),(1248,7331291516149805),(1253,32253993014),(1256,1948551218833166868),(1259,3429357877514492453),(1261,16792833582244),(1263,14524822417062),(1264,6633563740597944873),(1265,2292093695651254843),(1266,16383207052815),(1267,29851489467),(1269,59082385),(1272,3908425483557385),(1273,17141265645652),(1277,4258023999259302414),(1278,12938356226065),(1280,26349670917),(1281,13357122403972),(1284,14664815953041),(1301,8175441703946376),(1305,595936478322430342175223458),(1309,3699934612167178),(1311,6768202503454783),(1312,7048439057683078),(1318,30123327632),(1321,4474338756081512976),(1322,2346201817734237421096),(1333,2180145162780820404269),(1334,8458432946446417),(1336,27952947727),(1340,4185967782583629865),(1364,13218611229224),(1365,23129574037),(1367,17626477224607),(1368,15419110924328),(1369,7259542597721640),(1373,8737285285925449),(1382,16792295131284),(1387,7191380251413046),(1389,28497488530),(1413,6697284814273593),(1423,4041993185411495475),(1440,22279759104525),(1442,41755271),(1444,2345768479916733255710),(1447,8777776389260450),(1451,45154860),(1452,65106614),(1455,4169151857939541654),(1469,8741143252115576),(1474,33611404939),(1477,2180108993246312558637),(1482,2291727612956630876702),(1483,7191377029118993),(1488,4582213068229726239),(1498,8987433857785988),(1501,32931145275),(1509,32400841375),(1510,9980594127391),(1511,33468273311),(1512,130809),(1516,9024756070339272),(1517,13449173917819471),(1520,13012990513317),(1521,18147314506249),(1522,3393192273727485993),(1524,2310319754711430687),(1529,4330505730185798208),(1539,2217651067286368600122),(1560,4584397540019192404),(1568,2365586928871181183017),(1571,8458432946422353),(1572,2346454511205521854479),(1585,4295743293675065916),(1592,17209048799898),(1594,4584116065042481748),(1596,8953905211867265),(1598,16386830994574),(1599,7225763712521),(1600,20080191621641),(1604,8178121091125289),(1605,2364612604068494342203),(1610,9329083434669060),(1611,8107686178672279),(1612,17626477220583),(1613,8601642184831140),(1614,16513918623841),(1618,4258728101983330349),(1619,16247771650597),(1625,8318861773920805),(1626,22860613667),(1631,16247776430125),(1638,8775229331048584),(1643,16524007542949),(1652,4258024410770856456),(1664,3501243204868056196),(1678,2310300989993619373722),(1679,4330717392616596032),(1680,12885122160547343),(1682,8316591373581357),(1684,2310066203852022569131),(1685,9023991549872256),(1686,4617960541015532589),(1687,34418826957),(1688,3429363185316035644),(1689,8318861800668205),(1690,67469983),(1692,17622424167556),(1702,8601234563483756),(1712,4620145757716584592),(1721,4582423495870021135),(1724,8952241019207745),(1726,6633810030940439057),(1730,12806297311403),(1731,23129574025),(1732,4402210933444738104),(1733,6662652217611941),(1746,8177645703238280),(1752,127713),(1753,8596276683761160),(1756,2125489690049353958554),(1758,59085457),(1772,3429009824099616799),(1775,17625803758268),(1783,211839),(1789,96443),(1790,17625800612540),(1810,50687647),(1812,96415),(1814,2143575159334322085929),(1815,96277),(1816,3429362619561047607),(1817,9024343484254936),(1818,17556010027170),(1819,63292111),(1836,4258093259770067988),(1857,6626916879590445),(1870,8601228505262604),(1896,33735661739),(1919,2180108500249846241806),(1931,66962128),(1932,1215995434654985732849852),(1936,13421542163009),(1944,4331774575355463824),(1951,8315766739854381),(1955,139017),(1957,4620675108013701288),(1958,3429221895383317560),(1961,4331350711309991953),(1968,17209721459866),(1969,4258729331405103625),(1970,131835),(1972,17074703667385),(1984,2001149307240846345),(2011,1191836306626005978630),(2014,4402210935327980600),(2035,8317831813843536),(2061,8459670569164873),(2076,17626465401005),(2078,13218583967283),(2080,2180901626505864466473),(2081,7014359037987990),(2088,4494186185598529672),(2110,9019865689030773),(2118,9023991546194048),(2119,8175443314559112),(2120,7436156620010020),(2121,4620286972878451250),(2124,4294759441364491396),(2126,12805892819605),(2127,8742248285587529),(2128,4258024964297357369),(2129,16996028190855),(2132,31328406153),(2139,2310156275844569979051),(2140,4620281192892877332),(2145,12393711334111312),(2146,2273762504370834950),(2153,4618312384736426029),(2186,1025200829231714276358),(2190,1025254872427242722310),(2191,4258729469528560190),(2194,2021525393107865103),(2204,34423548604),(2205,1163753587530411975191178),(2213,28370107059),(2215,4476745497736735),(2216,16455825723560),(2217,30646815381),(2218,17072545414264),(2220,49888918),(2221,4259573757019726396),(2222,8742248280051849),(2223,10915272985439766),(2224,23127162924),(2225,8530935482505890),(2226,8530935485400226),(2227,25949132840),(2229,3842321375579657),(2230,88724),(2231,8601229862179885),(2232,34418825929),(2233,32932193938),(2234,16524545200295),(2235,17074703667345),(2236,54368969),(2237,65383108),(2238,13353362459780),(2239,14595411746953),(2242,4620002474511652490),(2243,16383207117454),(2244,41757838),(2246,30255718093),(2247,15695473642133),(2248,16455825725612),(2251,63530651),(2252,8742248285573317),(2253,10351220562611727),(2254,32805857988),(2255,12806297311397),(2256,1211236066631796819309706),(2257,203589),(2258,16800229193907),(2259,16861283309733),(2260,62496963),(2261,27836909713),(2262,26486067365),(2264,32931145362),(2265,201515),(2268,32805067465),(2269,1921456566119264700936),(2271,32805065364),(2272,207629),(2275,1007260601924973761540),(2276,199467),(2277,55650951),(2278,31730014859),(2279,31317905573),(2280,28506688165),(2281,27432946341),(2283,32805857940),(2284,30646815364),(2286,4602202074095644322),(2287,529875304121149771747844),(2288,51728549),(2289,199463),(2291,561963533549475467448880772),(2292,32928518309),(2294,8460704588861608),(2296,15696548432516),(2297,30645766788),(2298,34288802492),(2299,4511953607518947994),(2300,59093185),(2301,59087561),(2302,34289608370),(2304,12944407090330),(2307,8989020060222626),(2309,8777913827689634),(2310,9023992086743168),(2311,98975),(2312,595927024403319833947885718),(2313,34423797915),(2315,41756302),(2316,33476149943),(2317,2180469699160446112265),(2318,30783661714),(2319,8948392313233929),(2320,67236577),(2321,34423826108),(2324,12393710260369481),(2325,1178124106836380190590101),(2326,66962136),(2328,34423030417),(2329,55388809),(2330,81469),(2331,2347211962709950365754),(2332,17273598334602),(2334,62490254),(2336,14313687686277),(2337,93855),(2338,4330647020657496652),(2340,17068247830585),(2341,66974398),(2347,17625670316183),(2348,605581031477408826433592),(2350,196465),(2351,63292105),(2352,2217904611242115932302),(2353,31998182047),(2354,4258729064066504784),(2355,67224280),(2357,6777925769438981673),(2358,1737314440083822105125),(2359,26268053304887),(2360,32935873173),(2361,63292120),(2362,66970271),(2363,8531211309384866),(2365,32811088027),(2366,17279518606498),(2367,1736990112678251876900),(2368,1700095637231528856072),(2369,8319480007544877),(2372,8777841881485974),(2374,34426678943),(2375,66940575),(2376,2217904611379554885774),(2377,3898336713567707784),(2378,4330716830105901632),(2379,34414107309),(2380,9024753373889695),(2381,7327705597223432),(2382,8458008254521935),(2383,48053905),(2384,4439684908055106198),(2385,24603604110),(2386,48053902),(2388,66974367),(2390,15417615614521),(2391,14114511200901),(2392,11759150178277958),(2393,34426711278),(2395,34426711230),(2396,34426682551),(2397,25949167660),(2399,104124),(2401,276136600307031751799606276),(2402,34426707134),(2403,81556),(2404,95892),(2405,10281058111080964),(2406,65389264),(2407,3898442266671648901),(2409,27955367951),(2412,6836922120737924),(2414,16518488334381),(2415,48053914),(2416,8353980147661466),(2418,6019629290724015633),(2419,27971127435),(2421,14252096430734),(2422,34418830032),(2423,4511929872980553),(2424,34426711199),(2426,17557083487415),(2427,17625670340759),(2430,4620462897025347720),(2433,317515859072250731080326409378),(2434,4421872182921302540),(2436,31729752721),(2437,51721349),(2438,59089097),(2439,2254834446429674904232),(2440,11979535153146388),(2441,37778448),(2443,104084),(2444,32396898998),(2445,8460705125734572),(2446,21319293627935),(2449,28507736741),(2452,66974446),(2453,8775230137141384),(2454,13150835009173),(2457,4186670233060135433),(2458,34423822484),(2459,31730014875),(2460,48852147),(2461,17213353486002),(2463,2365587285125316838562),(2464,16383207118025),(2465,8706511870202504),(2467,8599305179930636),(2469,34425127632),(2470,16313948932740),(2472,1838984329988415503),(2473,2236369828900552376945),(2474,55650955),(2476,9293627406424585),(2478,2365676863363856036002),(2479,4512343270923849),(2480,34420935356),(2482,65373889),(2483,34426708663),(2486,28503517828),(2487,34423030479),(2488,33199580821),(2489,4041993471840518195),(2490,4294053211561031725),(2491,99003),(2493,28501158532),(2494,30646815369),(2495,67233980),(2496,8213862748890262),(2497,16315023723157),(2498,67229884),(2499,34423560380),(2501,32928516757),(2502,4258025376601632813),(2504,4620285322802036816),(2506,3393192548585467949),(2507,50689684),(2508,59089089),(2509,25012299419),(2510,2310066203854308979850),(2512,16731107334316),(2513,2291727651861940238508),(2514,2165675975338118662),(2516,34418823825),(2517,64084155),(2519,34418826897),(2520,49888913),(2526,7050091143659529),(2527,17625794312365),(2528,7473132541086238),(2529,49888915),(2530,33350342356),(2531,15418168778810),(2532,15969947823752),(2533,605636407174237379394619),(2536,4474762207393005640),(2537,17210660976813),(2538,55933061),(2539,16314218419850),(2541,4511883238773978291),(2542,9024748271529139),(2543,2365695371511805860514),(2544,1182753896373262718934666),(2545,2069715347879191941648),(2547,59091649),(2548,12393710260367437),(2550,67224277),(2551,34421700763),(2552,31854776485),(2553,22279223282185),(2555,13766483055238),(2557,25278107813),(2558,34419870396),(2559,14594324342815),(2560,187),(2561,14389802781321),(2565,1804118820294498826),(2566,8775843361131652),(2567,30252824721),(2568,15415752859688),(2569,7258857692533897),(2570,2165675699793579535),(2571,32529540743),(2573,20217629527567),(2575,7859334123912744),(2576,20218434833935),(2577,20493313791498),(2578,26745580834855),(2580,10351222039006729),(2582,20218434833929),(2583,9504111942439942),(2587,15350261967935),(2594,18500448966159),(2595,16317838357136),(2597,28633551013),(2601,9022546548644389),(2602,8318859116304932),(2604,3356741605425482884),(2605,8668024526164630),(2606,30115183760),(2607,17074301029544),(2608,2069717323639313965632),(2609,11839102801951),(2611,24206461151824),(2612,2236279510273802961521),(2613,8706852508228258),(2616,16524543891627),(2618,17209720673439),(2619,65635999),(2620,66946719),(2621,30115962911),(2622,9024274631870689),(2625,605636461217432907840571),(2626,61971139),(2627,32808217284),(2628,33484286660),(2629,8601229867436140),(2630,88730),(2631,2291811122908271675),(2635,26267917517371),(2637,11407241090701833),(2638,1178087050759530154631304),(2639,13216704911909),(2642,6633810993685241421),(2643,17551438220433),(2646,59088585),(2647,5769115597764587565),(2649,27836125841),(2650,16383071298190),(2651,27824827537),(2652,32811088020),(2655,17555863992482),(2656,66962110),(2657,7895474917122637),(2658,66972913),(2659,16040145816196),(2660,88715),(2662,2365585663472347163192),(2664,17625802459813),(2665,17625785651365),(2666,16929735399062),(2667,9023990731393548),(2668,4476031397495134376),(2669,6633810031202572845),(2670,8811375898471051),(2672,96395),(2674,16385489084046),(2675,34290123454),(2676,13449243308357151),(2678,33350330563),(2680,16383207117969),(2681,16383071558791),(2684,17074704208552),(2688,1182883713795790499871),(2690,11564237001348),(2691,34291150479),(2692,9021795216755388),(2693,17549017314986),(2694,18217919598086),(2696,14936870577318),(2697,34287485628),(2698,4620001234596682276),(2700,32927468181),(2701,16311525660298),(2703,4331774574818592912),(2704,4583551739885551135),(2705,25550747299),(2707,2365334589792175872674),(2710,8742248823246024),(2715,17556547420862),(2716,34291178679),(2718,33347174585),(2719,62971962),(2721,8354461990884038),(2725,11757019470249489),(2726,11840994198060),(2728,1903624281370101055505),(2729,14112771101860),(2730,8669056259419814),(2731,33484286612),(2733,17205147290261),(2734,4620463863129805496),(2735,31317904021),(2739,4620463864878575817),(2740,14663336150150),(2743,17626476174523),(2747,88735),(2748,67229883),(2749,33333740089),(2750,34289599164),(2751,32932195507),(2753,3898195765886259332),(2754,8460429710954664),(2756,8178677567555720),(2758,13150433142418),(2759,17074301014184),(2760,17068115456694),(2761,8316661166793773),(2762,17620693782725),(2763,54357663),(2765,41757841),(2769,34418827465),(2770,2002345645007969798),(2774,3101056443290811899919),(2775,8460567284127789),(2780,67213997),(2782,49901215),(2783,66974391),(2784,16655527532178),(2785,24869412489),(2786,49629833),(2787,61167781),(2791,3392558803611570697),(2793,4295746327954907708),(2795,63292109),(2797,6766068979761182),(2799,1885087469502053269568),(2802,15487836190904),(2806,8460291869348025),(2809,25549696675),(2810,31729223868),(2812,3483512069511215146),(2813,2310120247049030284437),(2815,4265087228740127),(2819,16313948932745),(2820,63534259),(2821,33336423049),(2822,2165675699789123078),(2823,34426711231),(2824,17694254546624),(2825,11439874102266884),(2827,20217633197577),(2828,52238241289),(2830,9293627407995398),(2831,16455824414892),(2832,4620675245173469864),(2836,8636416929403034),(2837,122527),(2839,28493292681),(2840,108220),(2841,16245364200081),(2843,66940545),(2844,34270642220),(2846,9432437393461764)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33692,get4 s33692 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33692 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc18b7a1d4993500fc49a00d815a2a04037abb80360118d1e00f8026a2c876e094a8ee05684e22c1876a2de89d62d5828609f9eca9708f128a984fa79faa2a148933d175c5d6056a8f22a088d913fc76638684fd236cede1388b06275876a2b8a8f223685d600980362738b46aed4a8329d8e1a4a04a771d992d9236c766a768d29231c7664ab92d24ae92daaff9281175c766175415b2318f72138a6de29d815aa3c88c629d815a138920e27388d9056c7660564a7712788c73dc87661388a762a093da347a52e4de876e2b988c61a4866e01c4ae769784e12a0cb662e08b7a2d58b72a3484e23dc8a8269787664f78f924e24a8313880162dc8b561208b3625b8cfe9f78aa929dcf722dc8b7a2e08b662d5887a4b4a8d20058a764ab848233fa70929dc7663e492d91d9c4e22dc8b7a2e08b662d58b2230f8d0e1d9a8d24fc8f8a4a294091d9c7628bd8ae629d87662bf931a2c8962a4fa93ba2a08f551d9cafe13887621da8766260a5d607a99992b9ca7630f93e529dccc62788c6e38b8d022bf931a2c88ae629d93b24f690be124931529dca762c88f564b44c6f2bf931a13880261da8c6d3d5ce2e3408afe9f4894a45f91eaa6d8487121876d38bcafe8d481f291e4d0f9b292ad31bcaa297581ea31b4c3f4f58afd2c8cafe1d991921384aff9b292ae4929b620b192c92bce8f64a04aab005828527cc6961db49cf273924e0b19301273de42343498b1ca8071236d25e38b9391231cb722de8b822d98b5623648535fd97ea1dc97ed1f3c29e9a8443f10f931e1dbc7ce1db823308c95a61ba94821f3c85251687ce54782c2b1c47ff03a81f91f3c23256944cb2c287cd099cede3e98aa908cc266561869213295a2099958608c95960a18e0a3f2a425132c26656188521ff82be50788c6563a6ee5608232565928e504958a5ab84ca5f4959d231d1fa21487fe0af941e0999586132959e252823256586922ba96ae18386be25f95a22a5a4323828fca41c88c525fca86a4147ff1ff951d231cfee90647ff8b0826721482c60b082651dbd58621482c6507423308c958621482c61db82673cf951e099941d1dbc23256182c221442cb1bb93326dc423352b8232712951d08ce80227c87fe08c84ca56f42332148a762b989ce3cf8af25ab8e320b284ca5e9a4de1ae92329e5823209996a90b2c85229d8ae65ab82ca2c891726f7a4de13297a50b2c76e2148ae62738af25ab891213297ae5e997ba93787c648988c60b296a9231ced638c8afd1ffc85244388522b98a761ff8e325ab86ba9e589f225f89362bc89ce937923208ca41e5144233415823209382a22318ff925fc8522b98a7638c96ae1aea796244a4de4898ed61db89ce2bc897e528949e52587c626294522bfc2320938afe3d5497f56488522b98a7638c96ae1aea796253876e563958a25f959d27cd57e5608e322148a762b996ae93786ba489a79630f896225289321a4941e564885229d8ae6563828e27ca3551dbe6ee1db849a2148ae65aba57691491726f787fe937910f524a41e52247ff214948e0afa41e5a5476f712849a95d94ae8b394522148ae65aba45245f91ea45e910e2558d561f78a762c48c261ff9afa1db877232eaa3e5a854af214849aa31548b0af9699520ea9a214546b9e181ae0ab54670059c51516c572099543b5a2aad120ac016a0747bf202882a29b40ff1ef80fd30bc35230b465b196857a90053ef71d834682353d33958b6216d85b218b85e90bfe666716a3760bf539f0d59cc14e6d94ea2a5367a299a294d5c3f677353434d09c861029de14d0c4020ff9c994cfe01a8a48406770532b1e7a61d03ac19e03a531b1d8a35613843c70e783c6537a7c65405277abfa44613c52736b0a73149adbee1449b8d44bd12e54f51bf46f981114ce4fa9ef439f0e78531494c25e196453314c989a25198b1490ebe6519520364e966147de0526f3835a7c751db4ed86c614b50b72a890b5472ce3e2a8aab9471c3426eb51bf6039815457ccde8b1a416ab346b73b58e321ad48ef23b967544bd5423e39545445c02e52050fb1d0a19d438e2f251647ff03287fd031c96203150df24d985142fe4522558c264cf50b738fa54112cc4b23e08f8e608509b426893294e509b59189565844eff260a65526ecf8258248df7598e6a77043b33ea83b10e1c1c223740930e18091245c7e626e41ef24581ed172eaf617244bb12e912d14cc1be14c4d4b2778d493b6c052b1e4e5b3dda6bd368ca5e64b4d473b8915d34ac016abe478fa42878d349e4562834cb315690b5302c3568ef4ab32c39a3929fc3fa4ca44eb2de84e91edc4321ed4a7b22290f9015c3560154a1b1999c6106bc1b613881ad0f6cefe0f644b36078f7a60642cb12c82c901ccf7201c49ef3ea8f263388cd6349499b3e096f924fc93e52e498b34da4c525ec2c254948fb74a84067d248977c2a07e1019cfd1aaca963ae4163256894e6094033a2e80171a480329f6801503fc5fe1728d19) (ReplayFast.packedGroup 6 0x98ef9402c0268b24ffb009a2c52e1c0262e1404b00980493fbc48208c874e23ed262a8a83ee23e4f470a389fe3d14fe3282a0e674a83fe7d24f630a38286086a6229094f573f7882a3f8a7ce00584829d14e7f1029f867c4834e6e84e2f1008e2e70783426f14e2f0d683468134d9f36784026d3835a7564d9f6cb9cc20d39ccd12cc4b246f4d873619ff60f9a0fd361c4020fd9f39347c4829fd4d0f0d49cc133fc35e0d29cf533accea0d7a4d933adf060d49f75331cfcaac748f744d88f6100840a73745e32998a4694945c717185e25f64c6f100840a7334c67113843d30fd55217185da56a4b83a0091d92dfda3e60b984e24a98652d6cb5a6b74b7b5f99ea65314b732d999e26b4852269e4b672d9a1226874b67141853a6a74b5b68a853a6ca4b572ea89152d1cb46758852274b4b47141853a74f471f009871d2c8e01a0fa9dc12bfddae80083ea8404af3369a7b52b9ca3a2968ec12a0ca82830850682a4a8314e8522826474b1d285f529dd1f629d834e4714a7770a83467e44a2b19ba78d275c7421ce84822758231286df420ff9d21275c9d6282ca0a0f99139282dfb20fc9cf1273c9ce7ec9cf2102a00d273c9ce367a225273c40227349d71d0873a120823274a9f4a0ffabf1273c3fe76e48f77f983fe766489f22788f684a852687348f7227853e142a175236def2142a179231c7ea10d489f7bb9e8a1439ea11f3cbe61f3489b05a9e8e033489720291b9218c86278f486f1df9f45218de5a0fe9c9d1dfe00a0fe9ced1d6df5e7fb850e7df432b1d6832a1df892224d98b11dfcc661d6e9861d6893224e94ed1d6e98653a896262a432b633832a25398ad1afe4ce1df92711a5c0163cb456b00990b65a7455f831a1d20fe9d65065c026008869209481b60688b0e921a786501a2b213b8a462948a6a1d686be351856a0658c963c985cd065c0269e1a48613b856a2c381a206d81960948022501a2b22948a6a1d686be9548a6629186961db8692218827e020855e98c8d19218cad63ca86961db8692218886e22594da09f80769674863009802200589c2271889e218827e5a78076311ab1121bc86e225e61622f486f23d827e0209a4a79f90b213387223d08e0e13597dd15ac0262c381a206d8196094a48600894068ac8a5229a875a1af8e5e1a5876e1a480163f08f2222685f63ab833e09f808201d80866929e7e9e48456b1589c6a8f84ce5369fce02f8896a16856a2fa908256f916e21b8d5a90d8c35226c89a157c27e0209a4a79f871a15795a9226c27e0208d191afc6961db869217285fe231889a3c886bd226cad63d88899231c6961db86923c986bd226cad61a5876e1a480168d08f2a63c8c96831887633c827e759a2a61dac3ea7e4475b8ac8a6a2948a461a5876e1a482522c392669708ee63b88f123c285ce1afc27e02080fd173c026008a60511ac13211aa472499459333a876d008c02219a44ff402876d008c59223184a200885920b0927d008c76a00892de09492ceabb876e226a5be4a6402313f875a5e886be1648022173927e38688c70b19245173c5ce4a686be0088b7e0b982de0ba84d617f8cb269593b6abb8f2279f876d13fc5921d686be00884fe23192e60b1857249548c738682c6495476b13f92a11d9eaee1db475b5e885921d682c615c92791d8cede38e46bf1648f963e28f9a1af940e4ffa4ea1d6c2c24c146bf3e282c24b7a55249f46af0d59b8513fc68e13f468785e852280345cf39482e20ba870209085b9164d2c61648fae1738d2919ac0224aa459300885924aa45d7370843d164d2c66d892de16492c600582e60ba92d618885d64a846233df866649645d7097a401164d2c600580220b982ea1a6864e16493a64e18a1a1a8936eade930d164c2e60ba92c6005869a193802216493721ae86be4d4a4864bb45930b982ea005869a19386b21ab86a64b9a4864d3429b4a9a17279940231a480220b782ea1d0873e4ed85ce12082321cf87420a682e60b782ea1649d05173cb7e2d69b62a3e45930b982de14085127c983f2733429b0b782ea01c9fb285285061cf90f9010c512731402300882e60ba864e4a8402312082320b982de0ba9d06164848208c866e0b982ea19382de01080221899a627e58752147829a69c9ead164c48208c866e0b982de01080220baa09e7ca8506147a0b279c87526459a7201c44ff3ba8e7d138e2da1db44b73b3a34a17a415b19a81590a6c07287a415b42385cd011c3fe7ce403f1a1876d00dc66e482402700f849a00d80262c48af100fc0464ab4027009829a4b2402701180264c084b64e440270118a760568026361803eaef429b00987622a38592a434047011870e009876213892ca2a3a90e0a68d8616488c5011c70e29d815a138875a2828a8213f8252a5ba5be188822e430929d00fe7ce009c0264ab804600f82ba49240470098d1e00d85d605687664c292f24bf92ea28a9311009c692347848e1d98b7a2d58e169bf80262d58482)) (q (ReplayFast.packedGroup 6 0x88f2a4ee870e005a8ba4858ede3ca89f21a3a67244b8492457512f1c385fe1a8801644b9a553e5cdeab0746b73e586b54f6c5c217796b94eec2522accede1c1a5e247da58a33c8ab13e1c6a20058de325e96d11dee0ae148a1151adcf925c946a30b093e61a880164ee86b627c93da598ab7e59a8ed60ae8f8650f93f21de8f4e5908d0225d962e3308de14fcc0164f993da59893ba1ad89f2adf966a0ae943e3e186a248d90ea4fc4de30678016198a96a5868942124956e1768c2637853f3a5785da124956d4f6c4a24f653eb45088f94f9c68e4f946b71ad801656e53e700582c257753df8259f1e148a0411adc2c21ad53bb0a4870e00593ba4f6c2921c380314f5d2fe457882649d46b70a4870e005a8ba1ad82921c380164eec4a2598979a8aa46b71ad80165e896691adc5c219886b6005868e57753b33c98eb94e9c82622e41270948b0e04c8ae22948a4e04982b14e8d2964b78ebd1e8c2261e8539735185cd4e2ceea1a392514b3c1da737527b49e84814a8d2fe09f527798b88b93bdcc0e2e14dbb36d8dbe3af4c0b2e587ea3024cb77509cbe1499dc11bae0f676483ea7f7457327c8fae4d48db908bc6de5509466598822e59c86de55086ea58085724a84b1b1b7a46a55046df08b96721b786e658046df1b795be08b96723b792ce1c385c20b096620058fae34a8f322f18b1a17f8ef657892761998cb51b7c22e59c86de580938a59b91225988f960af93a14e2c22e59c86de5808b1b6d8938908bcb1a580822e5508f3e4e58b124ec53972c6960208b938a55050bb638a31908bea7e08b9466598422f4e58b1a5808f8a38ca4de48a90ba08b52a30b1944108be2be0b1822eacd94412c6cf3e08c8b12a0095e24a8966e2c693a656fa4de48a90ba98ea41e55053a708c8b12a0092a271293a655052a31a48fca4a895e14ecc2ba29c53a74e9960208c82be4e482314e9d66e1c38f7e0ae93a338694414e4d3920b096014e4c49a5104cfb38d8e3e42d8cfa3cd538b0b096613f1c67219b97fd1e5c47a470841d1a5cfc61a5476f1e5876d498e9921db43e30f89261497c3e249743d30f4876d4e1c3e26c5446b0f884693d1c3e23d1537b0f8a8954dce7a61db520f483876d120c4821db51570f891554dbc3e29fd498f0f8898d4d4e0721db534f0f8a32102bc0ae1db533b9df876d4ccc3e26c352130f892114c7c3e2768531b0f8aabd4c5c3e284e47b71ed876d4c4eb721db50730f890714c3c3e26c2530b0f89a51470c3e247053070f8aa35486c3e248653030f893394bfc3e255552f30f8a39d09ec3e209e52ef0f8a6354bac3e2b0f52e70f8a6f94b7c3e2ae352db0f8a3d14b5c3e291c52d30f8aab527fc3e227f52cb0f8a7412ddc3e22dd50fb43e876d4aec3e2a6c52af0f8a9a54aac3e2a2c529b0f8a16d457c3e29f841270f88125450c3e29c551070f8a2a53fec3e28d641330f881313d8c3e28d34ee70f8a33d33ecffa1db4cdf337876d10cc4321db4cf70f8a3b110bc42e1db463f0f8863d108c4221db4417105876d107c41e1db441b106876d0c0c3e20c043070f8830512bc4ae1db448b122876d0f7c3e20f74aa733d876d12ac4aa1db447f11f876d283ccfa1db47973b88f0e4a646979768a8e0058a0e382a2f689c8aa61a58f3a0218ee622aa69a45787953d5c2425af453314c876d2a9c0169fe8e12a434a7308c96621fe967229c94ca3df9b625434a733dca44220a9b7a9f6a75e3dc8b3624480162aa828e9f7821a32e8a723df98be62998e64e898d529cd84260c98524e898591fed6626d887f9061c18684c47fb510966208c966e0059c52386954108cd6623f58b3258796629f396565988fde59b92aa3d591062a9a3f229c8fd60058f6245291121fea7322448fd6120823200581424ab82852a9d1269cc89122a98aee58c896e9729645441d1064508aee1fecf569cc963225b96461fe848e55c5143450a3f229c8fd60058f613d5cf5651052af9f7a60a90952ab51995414a9c07286752a3120823219b80114a7c07283946cb1a484823ba825eabca59290092529d086c94a6ccf6457528fa46876d4a2eaa61db52834718ec549eca320f8828e7b2aab528cc3e228c4daf3f28dad49cc4822635263a8da309497cc7e8b8a9b1496d36235f52571a48d1d2a0ca827c89f461439f25493c3ea2d1524b74b83ea7d352430d3a859132c072889402700984c90b2c0260b252330099439483c026a9345330098531482c026490515f009915d06ac02606a51fb009a3b927bc02627b43b300983b135fc02635f51f7009a53102bc02602b4d270098d25471c02690551bf0099a013bbc0263bb51bb009a4ed46cc02699f41870098185464c02696c4ef70098ef544ec0269ae426f009826d037c0260375137009a275443c026a5f50fb009a8d5430c02646c4c570098c55082c02608250bf009aad105fc02605f4d3f0098d3d34ec02634e50b7009a4f942cc0265a7508f009a40d415c0268be4efb) (ReplayFast.packedGroup 6 0x7558e6676b48df2378e624a453f7005a4262aa4c6f31b9d5a0ff9f854e1dd0a0f99ccd4d0ca0a74a52836d8928231f528b327898d367cd9e5f252836de8a9a8fca5b9011c0467464fef4d093f539fc91a0c0801e90e4e2f38b83f60f99fbd38bdf2e100a0e9367cd9e38b8e7d3dec9fe0a34e333b78fa634f8f2d26bce3226b42d30b4832102ece3e02e4efb008928125fcf7a25f415b1a78159196ceea1964d270e38d1d302c05e30246ef3fb843d188c6a6188465727c9289161ccd634944234e18421139c5869b843db1bbaa463be86560f684e62e142eb0ba8de62e154e74158ae1455cd324554d273828d253dfc6663df8fce9188fda53946673f3a7da53b8fce53aabae5198b2a5cb8016a84a78287ea25a53f8eea199952553fc0163708f3153dd0b63cc54ef0ae94eb3f3a462519abae2c48fda23454e75198c39537c0229aa8d7d1e3c2e62d78b6e327878d533cdbe10f54cba1291a1531c7e21fb9bda0f99b95445d7164459f26100a0bd445c3e60fd9f8534de30e445a131032c0ca94d49872618d36112a9c952fd746251974952ee7022e15487323811e0f354576a5850a671534779e850a82b524f750850a72f4ca743d82712dac1322b84b67618985527bc39a4cc49a31d6850e2da85be5668b664d189a227b813248784461108ede4f69fc616a823527bc75a1438b6a16f8a8227b877d268c68e4d1488723a8ca51d6d3461a4924e221875a268945616f959a01d94862a88a968e5849204154871d689a207a8b6a515924e52e94866ec54bb16f952a17685c254695220eb9205521c4a216f94beac954574dd8492268d3464938016a2e88874d185be566827696f93da30f9e7e12594bd177d42a17794451d6cb6a16f88861d689a25159b8a4d18016079942aa2e85c29219421515db8a4d1801616f874e69581e62c7943d268d3461a488864938b6a16f81fa1129e7e3c894ba52f488749394c62da9b8a22184a24d185be77494520708116014869252f9f6679f89a25f19012409814a32fccc208b49a30d384427bf48876e2934616f9dd251481c25218cbe1a485be514811652fa5ba7d99e7e110844e0cf88867bf89a27da4cbf16f934632f8692515a5b9521c5be3738dd27d88ebe8499a560d994861cb84c253354c7493844a32fc5be4d19e7e370869252f4b4b2ef8b49221d59a21e888a2219f5a32f8759493c9f24d14b6b4d189f21a0c50614e8b664d185be514924e101a0aa85d8c9e1118f223c5a156695930a11384421a0a58a85f85aa80f85662da54c3530853a1419aa1530da2214399dd27bd4be36e93b60058f22695802227b8ce641689f2514814212888fd514cb4651454bf4ed8f226958f160058b72566802252f8bb609d94c263c8b0a8fe99323258b85530cbb60088ae63518c964718c562e18ec22feaa2230f54bf4ed8f2269580163af98f248585c952ecdb6695a1261cb93b60058dba370986a2c7875952bdad614899e5528df4e4ed89f20bc9d2e492a09a112844e780a12e11081ca04588ca80b949f027a229053c1e2053549734f8709524d9fa6a285066ad548f5859e99522da866ac850667d548301d90c1516c2420845453732850e73b46531f8806a2e58651413c8c28008d566eb80521fb86527f7a706413a31d194c8821945443423aadd3d5cb0e3d549631489b35254c962254543b3c98f220a6541f8009eea153a28d503df4a79e854e845540b36994094ecca364ec540b6a99a261489b25501db8e6db854e70953ff250982d4fccda62dc509b005909a956530f6aa9a2a1489b2918dc6369cd51530239055437cb0ea3a462f18b8709419d0667949fee14f9f7d419d0667b8853a7a7506714d854e86f4b7f767852274d4b7b16285f524fc6a2556429b0a69f7224fa18125ac2361c2a24e7f2852285644bf12f89c9258c9627f185267d54963153851e85549537a09e4e1489ecd1e8c7a27fb9f5e1499e511e8c7a2858851e7b8493f1539e91098cb0e36984ee00e82629f0a42d1e8c5221539e8506bc0222a487a21e29066973822206b8d7d24ed152253893d031c93a0318b7924ec93a5318952598493b253894a53240c7258893a25a80c6610493b24e90de5324963598983e25a893b258984e24e94c5258c96224c94c1255c0162558b7e4c3891e4f94b7f94a893260e4957598a52a61049270058b7e1a889565989706249971d255c01625593e624a9701255c95624c96fd4f9c0165c686a2613530f00597121a8983d44bc6324c34f873e186a244b53db11284460ab53bb7c69e3a1499efd11adb666e241a31a382ae068846a065512f57c8cc21b74f8754c8cc25504cb332c9f3a1019d1932cc3ee0fe9ce11ade0ba87083fa7554127485912e3c989f21a38ede2c286a21c3801604993da1ad8cb29e285fe6b6930a15746b71ad972932cd12e049868e3e18e021a8870e17f8cb2548412744b868e3c989f23b781264ee93e5049c70604953e71c380fd4eec252450827d44bcede))) (q (q (ReplayFast.packedGroup 6 0x16c865e6188c7a2d9465f2b380163cc45b36c8888a6c1452b28d8a4e3b289d2656998a65d986239b985e6378f7e63b44f714a996e65e887e65c430f0c3867d0a0c67e0a0830f27f84310a2cb2ea2e428327489de56d82820c3828a33089d21b8a3a227689de2938a5210bab828a584f603685b60fe837265b993e4b689ea660430f0a289d21b8a3a2277830e2eba5928b9428b33085b26b29a960a2842e515850e4509b190a2c5b26a58ad26b8865e036828a3309aca10591421438b41197dae26a58cc26b289d21b8a3a26c08aca22e8ad22b383ba282861a19784821c9885116ccace16c837211080da1d586be11080da0dc82821d5c42e4bf92960fe884116cc30e16c46bfa8c8f3516ccad21af8aca27486e28e888ba1d58cc22938a5216c89d21b8a3a24b78cfe6ae995a6478d0e6b14cff33f91163ec9951445c50a15899a93ecc9d21b8a3a26a3991a6a48d0f22287ea5834cff27486e28e88cfe343850a56b9a8d343c9d21b8a3a266f99c2641888a1fa97e133fc9d21b8a3a256b996d330ec620e3842e2b492a1282ca0a6b883fa6574b43660840a6c646e3b1886e229fc82627c4a0b0fd83f265e49d701a888a29f9681210d93e660852665446e32b486e2ae282851b8c6e20208a4a28d884a0e5ab051b8ca4a28d86e221292de1d5c42e0a046e32b486bfae28289140ea222108a6682144b30108cda12084b22c49272af285021239281140c9d6120804611882323598a1912cc6e61af8f1a0108cda12085022d0a9c20f78e5612c8dad140c0423368482a7083de36bac1274185021b5ccc20fc94d91b3c3e665046cb4459f2e0ff8fb11afc0aa9bf40431a48cfe01042d32fa82d1010c69202a84820a38042450a6fd010c0aa120849e0a1a4262f1ab5e0108fde9f6a789010c49a12080aa395849e0a1a4262f192ea2869c5201080463599201010c48212780aa0a1a4262f192ea1af8dae95f8e560a386ca3b39d060108b1e4e0a522484845e1d583aa343404312080aa3958a1a1b296623598d6e0119382272883601086ce19b94b11b3c3fe0769b851afca0a02a848295f828e126849e1b886ce1b5846211792ca4df86be7418dae186a78d282c0aa1208a0a0a387566fd9116126849e12392ca4849c520a185ea9099d062f18d0e18992ea011a78e2868d662c48231445c1220fc8fb1438d0e20fa83f279250e379c83fe78f4fb30489d120f99cd5399d4522d19ccd398da2668a8ae138bd2c238ba01a39b9ffd38bce6a399a0011d6df4e6778759286e6ea28683f238b4e5728293427d283fe4a74e2f0f99ce936bc0aa00444b319b84b1347db9e0f99be1343cea2a2f4c0f395aaaa3034ceb1c282361b18c3e6c44cc701194f2331835e0f994d9331ccc60fc8cc20d99b2d331d4da0d99b85330d38675149337ef9d8a0ffa1e11d4cd7635a935d1d3c7ee1f99d8d1d0e1920fe9d451b6c7ea9f9805eb0942e3907a78d075c28e7b291423cd40fb244832a8c383c502ada6a3f5848e126a82234786da02a848e126849e1d087521d3848203e8fca3ec92023618cc6330a08231f8d0e33a8932075829e0b8894a5184d87112843d24cc9128c38cea075829e24c4d0f81d9fbe0d0a1a933ade0e778834277c493351789325184cc33318d623308cea34382e27ea840a73a42e3113846638b8d860b88bee31fa9f2075829e4388d51343c3ee100834281a844e8084ceb4458cea11384028654ceb445844e7e24cc735d8e62113927a44540fb123849e1208cea5138cea331849a02a848e1d087521d384828bc8fca3c693268dc80fa28a97c903ec49a12384824d8a82611e930603ea72d33ac49a02a87521d3848246d8a2ba008a291b6cd0e120874e1238dae1b6928a02a849a1d4804633a8fd6558528b36b848e1d384822ed88f24a2544f3f292b923cc8f20c1528b343849e1238dae1d087521d38fca3c6938a3c09935343cdae1d38cff4a28481331c48e3314ceb33a8cfe0ff83f253683527be4cff4e18cfe3434daf3478dad4d5e1920d4a0654b8d56655e4d1f123874e3474daf3f28dad398d2e27e1834a8134daf3f58dae112844e02a848e126849e1d087521d3848239893560aba821398c49a1278742398535723d82964b8a5068ae8d9d4b8c3520d79f123569f1549ec3520d79f1138bce2e53542e377f92e210082e1398c2ae48040ab1d3927a02a844236bc74e10f42e34d59dfd08fe21270e836686440ab1d3823e02a82e20cec28e0a18076415423f115874208f8bfa0ab833908fc742123845608f8dae0cec74e0ce84564fe8442123849a1d087521208e621b6c6da0a34e6304894f2513829e25c46db2f380820c1433b3f58e6108fc6da0ac823e0ce4e631268e621108742120938a28a4e6311587420ab4c6f31b9d1a102a0fd31bc3f60fc9da50a5cc6e9c640470a580460fc8e61536df2674283fe82c535f76ca21e0ffa00526fc9be53688f54a4dc8a72183e67244e630f99ce1361cd864d748df2379daa) (ReplayFast.packedGroup 6 0x32d83fa8a4a17a1499ef117be0ae79e852684545b374e9cb913dc4f6534452b00584a2127a8b90ecc15a128848a127849634c8ede14a8fb6a9c83b216c85c6a628a4229885ee4b78ffa4cc884a9de9b3917bc49e056848a3b78fb634caa7216c85c60bc83b2125852a73343b3122849e125815a12883b20bc856251c43b317b848a3b78d3200884960ec8faa3a0844611792ae77883fa77345ef34c848a1278edea9c8fb6125852a056802212883b23ea8e8211192ae34681c652945c313d946d056c15a12885c217b465f67d85ba08d45c317085b21768022122849e1258d3214a83b23a08446346431732e831518ac3360c5c31632c83fa1ab9ef9170c49612785c214a815a12885ef0b184f651245e796f85f5170c48a12592de16c85da457821e1a39219056c49e00584a2a2e85b2176848a0bc80161278496094a4ea96f966a1a381a217d95ba577845e05684d618882a63dc966651693a27d345b3128849e125856200d4573805a1120fa9dbd158c01655682c655b452b34c8edea9c8fb617e45170d483666e0447310f844604b91550fde4fe0d8834a6ee43377c49ff60d59ba10c5dce27308356279430f7cd83fa73742af32283ee087847210f830e730845a1338d5a2f882ae1c3873a1bb9cd639b8f4234491ce45a8f9d0abc4720fb821e0c39cc211684ce10f8316115845200582aea2e43170fb81be07d81ea7379c862329a4204791d641081720a78452735430f0c38c8a0fb8b8e0fd83160cd8d5635da5ba07d9cdd0cdc77e39a8be60d48c2ea0a91a20cd9c850fdcbe60d4843e2e3873a1bb9cd635c8e6e15994ca30b43170fb843e2f9835232283f6721846611784ce73585660c59082436902e3c788f90fdc3520fb8b8e0278f1e73c8d727db430f10f83ee0c38e6e39a88fa3c7877d0c3c30e0fb837e7308be60cf8c8a2e38c2ea0a91a2721a3c68e48336b068316002855a15883ce5dd9e7d0cdc0a2008877e399853e7278076083804a044a3928f183160f3855a18386c50c3c3ee0df9cc22f9833e10f8016650939a2e38d5635d8d723569cde23e84ce07d8466721a336420916e3c28f1e1df8e6a14f8c3672787de48788ea271421f34686b604f821e3daab8a0c39d0a0fd9d450c3c3fa102a0b1087c13e0878d1a0c383360fea01e1158dc677d433773d9d0a0dc92da4bf83022469d6272a8b520078526388845674b90f21169c8e13ea392757860e521430f04fa2d6087cd1a08783fa102a0b629fa0b1087cd1a7539d0a29f83f61d0413f346a0be75682d60fca192ae28a7e3daa1b21fa8b960c3a1ce4a591420cf83727a8a04e026918641d813e43d821e09c430f0fca19229fa1b22e58df60c392fe0c0891a7a8889e2d4801e38884fa39f90f2183855a8f1a392b0ba04e115845a7839486872430f1fa833e0dca04e2f982e230d8dfa09cac3243c42e31fa91a646b90f6406a7e605088ad093c24e0b899b215099d90b8c51614499a5093da8267b851e66d403715c824e50a803651282e21a89416094870606842e3093803651282e23eb8bf10b8c24e50a80365128ede49182e20c3943e0b09416094955e2ac81264c8430f00582e2511824e50a80365128ede15c9246177867244391fe08b85fe3e4a19d0b8c036512924638c824e50a86a20c39415093c0361b9944900dc5b250a849e989822e17085b250a80365118a86123852a50582e20cd941900dc52a505824e16c942a13d82e215c8fca17b803650845c316c942a14a82e250f8fd63f7a7322cc9446234942e127896e170822d16cc52a50582c216c457315c944a120942a16c8b1214aa8b915cc48227c84fe08b85722fc45d3947a8b915ccede120942a27c8b1215c8fae505933a50cabfe6d8944516cc5b250586b20b8943e19987fa6d89446234a3f650b8c1e2a2865e509824ea748ed6a80922616f85d217990c6508941a39694368c68a42291a8b6134872618a465f50f85b20b89b62234a3f650b944619987fa0978eea42e85c3396943516cd46650f430f0948286a00830e954944914adc5213dc68e0c3c30e50894261ae86620b8a4de48d90ea1a4942a17087310c3e4861a494161a894290b8c30e0b88f8a50f42e30b894290c3db622c482e23cf830e29c8f7e50a42e31208f7213d8fde1a4807214aaaf219b82e114ac4f61a48fde01c84820108ce619ba80252d8f8252c44f73cf849e1dd8b1229c830f3dd94450a0c2821a4ac610a0c2822b48aa90a0c9d21b8a3a233082820c3852a2b288ba58a84f62ae8a4a2938a5228d89ca26d819a24385b22fb99ad16ccad22948a362928a4e2ae86e2274a3a20c382822b288ba58a84f6330852a272819a26d890e16c865e3b18f1e0a1465f330830e0a089d22b286e28e888ba58a852a29284f626d8a362938a522ae89ca066890e16c8d4e3f945b31b889d28e884f62b288ba26d82de2b389da2938a363b2881263ca9a234e452b2748aca22e962a13d8ace2938a3636a8dd23738f5e3b2852a)) (q (ReplayFast.packedGroup 6 0x8e34a0b53094ae69f4a071c282367de49f702a8eaea9e49e73728eae7b4430b020830a1aa822924ce2aa38695191d6c53a1438759199c55ab0b45ef19985ed0c3d94a24c84060c349870fb83ea842854e79d42e31fa8be60b88c3524ee10a24e9e764418b524bf931a83f838e04f850e829868e17a493b209a0f214f852682fa0a627b9be60e392f239fa0fe156857e388a02643c8be60d5a3c6a1443ef226854e72e83ee729489b74983ee76d42f710f874673982f60bc9d1e21481be07c81f672689e6047809624e86a2226493b10f8746a4f9ce524de53e1d249337379d9a0fb9d1521ccb02526484b09688727b043bf0ef84920088d3e17f855744885d10efc02234f86090eecede0ee439f0088f123c786920e78d3e0eed1fe17f439f0ee80ca27c91421a48f1e3c980160e798f223e84920ec439f0ee80ca27c91423c78f263a98ea217c89f21a482761a380160e984920e781a2a2e439f1248016111870a11781a623ea3120218d22299884aa8f839ea4e80be53883bd0eec0ca27c91421a48f1e3c98f12005866216f8df608683ba23e8b160bc855642b914e24e98f224d8e0a3a88462133893259889f663a493b38e91fe17e493727c91423c983ba69280161a480ca0088f1e23e8b160bc892e1a38ece63c932e08d8e0a3a18ea29aa8932133845a16e948218a49333578d667fd43bb032869224b89f2450868e3b382763c78f263c4801619885be37d821a0ee81321138446110ac4224c82f21558e6242a98f24288e863a8840e197921e6829a6635c932d197ca52197493309d80162c58e62170921e6c8840666245c3a0f996513dc4f61a885c124be48617d49231a89519241d0c216e48eb124a8b9234c1be7e182f23469d5a11384461128442872a1aa783a04e045809ea1088cf41f9042a174853032a5b91dbcf3a1db8f2d210d1ca2a88ebe3b08c5238d91b1204ca1a3598045043cd560438f923dd96091dfe0e20fa9d811b2e78a385ab5e9c3451b4428236048c6ca04845131449b926ea851a6e245131449c021519bf1144c5121489c41069c49212381a6a2e47775fe82be5b046f32c8a115069c47e10f8022124848e032a486b158ed251a84ce99686f21179e7e35f81a61dda07a383477700d822e0b196424b18d0a3b496691d5dfae838a06e71093e27604743324908d1c5cf363cb91ba3f941ab06aa9e6012470f4c88c9242c46d7963a8b91afc3de12144973eb9321032c49612280ca055936d127c49612280ca05592da4bfa97111cc57a15f84790cbc2f21ad426b3ba92d5032c32e14a8446032aa6e3ef8a4211c8b39032c32e3f684a200d832e14a898611284461289466aeb815612284960328f7e58e814209a8922593426b1bb86d62ca9892042a43e6cf9b421c59b55032c32e14a8986110844a111844e1289466aeb8156122849e12580ca1bb8b2a058810a9de8dc23fb826a05086da1af46ef3748dbe23d46d73fb8dc272540cb0cb852a26184a2519abae2c4849e12580ca2ca8f7241a426b60e81665b840cb244810a09a86d6032892e60e46d7609892260a452b0cb84a2aeb8156122849e125843e5338db6370a6962ca80464e0852a09a8b9a30a95ed14ac15612294ce125849e0cb843e370a6961b5a6ce14a8b2a4e0abae3df963a25196251b5c60692481ad14ac4a200d432f055848a12786d614a843e37093825338e5601c8b1e19b832d14ac15614a8c9e26384891b6db4e1009b2d1b5c48a055852a36f86d63708d9612884961b6867201c9d867eca22e8839e2607282f223294791b5c44a39580721b5845e1b246db95f890514ac156128849e14a46d71c580711afdd867349d6a73e9d7275f8dc23738f42941834a5d74473370815611c8489180d882720a26a1b6a28d179c3620d29bc5158c932158840a1009cd5158d3ae7e5452b10f83b34f6a8b909ad4be51c4263abc83e106bc6d69ca4157055849e125852a9218c3d056d6b60af97d5055c52a12784a205683b213d8016125815637381ae17d860aacb8c5e180816106bc15636d86bd055c52a05585e615881ae1bb826a127815a0ec8016b158dd61a38f263398f16335826236e9a56528a46e2c7963d1bbe48614a45e714a849e09484961798dc21afc52a09a848a4f68d19158c52a09a849e128815a0ec84f6122849606b85627df41af127825212585e5055c496127852a374815636f826a12282521799f7e233a1b9058c10a9de80bd055c52a12784a205683b213d801605581ae180979605841af12784a205683b213d815624d852a28195f5055cdd214a826a12784a205683b213d801612284965d482f21af8a06055983e06b98563f08f1e182986a37e9f8d1afc49e128815a0ec84f6005860224e979660f46bb058a8c109ac49e122852a09484964b7915e09a844a179821d09ad15e4b786ba111826a48646bb094a54617d821d1ade0027c783566eb46b32a586af3ae8c423af4603180895aaa845630bc856119fcaf24c24667) (ReplayFast.packedGroup 6 0x778845e065a8b903ccf22047808e7fd8f1e8028b9205f800e1a488520f29f120cf9ce67cf811a7f5801651d846a0c39ba237483a6798813e03c853e0699e590f2dce60df9ba2015c1da00d400f3c8811e05f808e3c7800e7f5868e739a00a1089e5a09f9276284853e27a83ca18d9f8658a863e15e857e2209f3e692830e07d8055003c11e1a38f2205f9fd606f808e7fd9ce66839a121a480163dc85d209d9f3e124852a04694760c381f66e887ea10d9f121149a4a06889223e9800e2268366234417f05f870222f8f220479a1268387be174868e0239ff61a48f1e005852a3f9800e23489a230f92f6481400f3c8811e1a48f1e00385f505fc70222f8f220479a1268387be17480860239ff61a480163dc8fa63ea817e248e2aa08b8c2224c47033c8811e6849a0e1ef85d20218016069417f008817e1c080fd22fcf220479a1268387be17480861a4801606988511efc68e3c8811e3c7a00a1a480161089e5a09fac1214f825609483ca18d8dea7e1ab1a18f857e1609a4a7cfa8ba3c88f1e8029e5a14f9f866839a121a4808e01583a61ef807e47b405706f9f127fd833601587ce07c9de11ccc4124398731227c4ee218eb1a1608fb916cc3a6214442310885b285d851e7bb45b315385227a244238029e5a1499f65047c422124811d11ac7ea0b888ae37e8ca640444231a48016a2ea58e020802211a9072108a6aa4644423963825210882a511ac2520a98a46108c45e8ac42a702094de0a98a4641c430301787ea080c09a3fdac2d047c68e0c08b8a2d4891a01393324bf88261a48f223c7808e486ac1216c846a047889e24e811a214842224581be1faa81610d8f223c7889e1a4808e108885209f825200582027a29ede79a81f21149dca72c862b0a7862637896c1080c7ea06f875e18aa27a85d81f20809e360258fea40380d118ac7ea1498e2280e9102115901e22f9e05047e2667b5852685740576e89fe67c48056796400f02aa5ba24d81be156886e08b800e118845a1199a4a22682f23059de27cf9f1204782f70a7809e0b6d0a60c8400f2e4855a02384ce2f88d6a0c381f607c82f611c9e7e0b68dde1489de26e89f3e04780960148c8e00386261369a4a961845218a92850c5c0aa023a5ba24d88623e1822e4f58d76356830e13381f607c8315218c4223e193d632c442383fa2861089ff60fa9da5108d2fe19e827e7b98b528cb852685a431702aa5ba06f808e3408462116822e0c5886210892fe209937a8909e2a897a2867b9829e27a95390c5cf864f59a4a22682f20c5442302a808e3dc8d82478909e21892fe19e842209f8b5279aa0928cb852680e4863692889a0bc8335108c6620bb92fe19e8826104827e2d4a32e108846b71e9b761499bfd108c8c60d5889a88d441b3c88f0a3e98fc217c8e8e02380aa106844296e8446112844e2188422242868e06f97c29d8846a0bc88e724f951918cd69259e446b11a932e18c9ff67f88d627fe463318c8d7635aa00518cdfe63569fe911adfb67ee9fc277688ca88f93e64e4971d108ce8e3c2841a3f085f202a84421118862112a5ba3c88eb202381f6952846a16e86321088da629b9a66644a83d11acfa617c8e9a0238a522978582174868e5f088e60bc846a4ee83567ff9e561499f61239c952964889b24894a9218ca662928a5616e867f18c813219f45fb3f9aa7217e48073398041177cb0a2c3a86e1c29491168c2361c2948d023c9f24b78f223c785de168808e27d9599177c08e79f8f1e21b850e27d8d19168c08e27d85a23a58b7228285d309d8f0a1a38b69168c9f637282761a4ac223c78f0a1a393f22da408f1a4868e02389f23b78b0a369880627c92de3c885d2168886221d85de346486327c8f1e4b78f2221b808e1688f7227d8d1a14e853e21886c69478b22238486f21b889a0fa8406842487737283aa96e422714e8225174c1be174480744b929aa9c45d30238022005868e17490165da47ff57f86a254f471b2efa421168cfa6023422714f8861023c0163728fe63a28eae27c8f0a1a38da6023912e04ca9aa297867d023c8e6023818f1248031023c68e0238b52b04408f0058dca27c88524b7868e3c28fe63ab8e8a3aa88e63c88f1e0088cea08985a2063808e03b905609f45a336992de31d8b5e2d88bf6482939a169408f0058dca3f98f1e3c889f23c2868e4b788520898eae2398cea3698eaa4e68d1a063802209f8ada415ac66a59808e3e1881e201a4ca26185a6255871a7ef42273698f1e008820e17a82762d88b6e4e68c764878b2a089a6f69aa80861688efe2658875089e912089881e1ff4b2b46690ed2c8c6a209148e72c88eae3a28eaa3a582522c38dca27c8f0a1a38da6516a70229bab3636992de2c3a5ba5e78c6a1b184ee239802e1f64b230058dca3f9446b11a9b66700854e6da48e70058ae216b88e60f1906522fc09603445a322f999a29587c69ce421316882112c7dd02728853e73d4acf01480cd29cc06a2e8888a)))) (q (q (q (ReplayFast.packedGroup 6 0x8594173112844e04c802200380163c481723d892961b991420e483722f584920e38156111a52203e8eee06285aa02f84f608d8196868850a853417305c8f12112844e04c800e1108446962818a08582b216a867e29682390acc442111800e113a58a04c844a062821644b85de48785a1085cda64ef8236522418b2c382521c041733c4844a1138132003839e110844696282b2437839e055800e1138446962801604c818a08d817223a860905cc5f205c418b0558f120038016699821606298f223a81710acca522938da616e82b208d865e66e851e6a14707003aaf11c0d18a0ad46e704c93a51abe1c686da1d27849d663719c29187c22ab178086187468700386ad174ca429a144a79b6828d08ecde608eaafd123cfde123870212080aa9f684a61b980162c08b122cd8b32b1887069e28e161748f0e20186ca9bb8b621a191c208c896e35486d51c1c0aa4fd470312084a600591060a346d72048fe1174c0aa9f684a60088e162d885d1098c01609845d300594f5129c4a633c8041129c01602aa7090f5c03a11083d612944cf0e58ded05ccf2605d929617d8171084c5f205d408f1a3873a27c8462117845200384ce084a4ae3af85d28c4a6521c28e4205d8ec202380b22a893d231d46872d48b6231d421327c84ce008873a00380161178462111868e0848b1663cac6e04982f23b78706959a4923ca92ae2988e463939f7ea53900a255421300380161a182128c4863a84685ea3c089222bf463b003891a4ab801e18e4687003846a69544cf1ce860a27c873a17d858e15e86fa117846217d81764578d46390800e00584ce09da48207ea46617b8c9618d863f2a58bfd18dc0220039c6652e8eb917bd30e2c5822e0bc9a0635b9a19133d15e1e8943a239822e0bc8d6e797a0121499f69023c00e3b0808e41942f79448aca975417700392161a3855a9218176174929604aa66905de5ba00582f605e82f217b822e35785fa133817669244cf118844613345ef06f801608b85fa17b9f3e739811a692845211784627c49de28018bea027832241f904205a816e1a88d0a58245fb1c885fa26eaa4117ec99a5bb45ef111844e1129fbe8019ae677842f796e81be00385ee1108446113844a23982f273c9f1e7f2a01677a81162fa82f50b6c29e0b645ef00388f9174d3a210b45c373c81da6eb42ff24982fd14ac00e50786b6620854e0d89b7d145c00e101a9ad128c00e1a1417f05f80be0768b7e4b3446b003915e4bf85ed05dc44e7f04173abf85a1002c1720028175108ce023848b85106cbc223c43ef20988450f2e32e0a142a702982a50ecc0161ff43170d1a0890c3e88a3b6408f28f8aa202342e36f683fa6d142af9ff95390a9d0ee9fb88968ce41e72e582e105fc17e07881e62589b2d0a0c2c6556422729289da3bd41a72e7835e145419777181c272d417f07881e66d4413f005a6e5003c00e27c411f25293fd03cc22621b408f2428925003c6923c88f1e003811e1a3808e124874a1828fc23e9841a0c5408f04784921a3811e03c800e3c8808e04f821e113921a1289f827e28d5a08b413f04f86921a3811e0038f223c7808e4dd8c3e3f08fa6390920628e8a46a6a8f8608ba6124f58cb22688d5ab0484ce2d88b6e354413f1a48f2202382524f6813e087817e96f8c3d05fc492047413f04784921a4892d04ac38e4bf411f1a4811e3c2813e09d80820a08022005a8ba2c382a62b8812a117871d047c692005811e1b5413f00586d5047c69200583b2003811e0fe8692214833e03c8f223c7808e0059f3a21b8b8e04f837a0e99efa6e181da11a817e7cc413f3c78f22003811e0fe808e1a488520058a821a386c60698076847411f1a380f26519942174800e0239ce21a488523c8801604f811e05fc086069413f1a480f2731808e73888520038f223c78e660aba11e1b1411f73688520de83a6730a2d66cb40f31a4813e00586d63c78f221a4800e04f8f0a03c84061a3817e3c7811e0c340f310182ee00580f221b83ee14e8276083868e2278d1904fcf223c7813e06580f30bb80f1065cf1e003813e101811e065830f17499861489955065cf1e003840604f86920bb868e2d1844e0bc8f0a005a58e11180ca124895217e8fa6226413f1a386923c88f0a04f8da60bcac122db930a111830d04fc68e00384060bc82ee3c88f1e21b83ee14e82760f2411f6548522660400f04f800e0bc811e3c88f1e1a3819621b8986148853a09d9e7e0f2cd1a1b1858215e82aa69284921a386922268fa618241971a3813e00382f204786923c88f0a3c78196b04912e3698b6e4c29b1e14e9ace15e830f12485c104fc00e04786923c88f0a3c7868e04f819605fc44605f41973c88f1e6a684221749b1a1489a9505fc132005ac122db863e499a8b904fc01621b8986148853a09d9e7e346820e21886c503cde7e148886d003cf220479a0e6848f0a3c7868e00385d204c930a2bc8421003c00e1a38f220479ce61a4801603c81c6) (ReplayFast.packedGroup 6 0x4c8196062803e27c418b27c81e600b818a4bf41e7065802e04a800e8a481e6450842d079c00e06580fa04c419700b812a27c89fe3c982d904cc8fa27c402f27c802e04c80fa00382a604a802e0b6813303e867a0e38bd604c402f04a819627c823a00b868e03e800e3c98f6249381e60fe934500bd2de209868e00b800e7bd9c82770a28e89a850a01483661faa1823b9863a1568372825809a0808142180423b27c80fa00382a684641e700388d9065c9f203e800e04aa1d63c9855d04ac12a27c829a003a0fa09f81e608e853e7bc83fa065423b4b780fa08741e7003a0fa4b7882637d868e00b915e065833e0dc81e670aa0527aaa1b6a66a1c6149827284d90f23b9a3c619941e737d802e003853e08e82b26df9e6e39a81e50a6c68e27c812a37d802e03e800e09d82b614e850e0a6940a23e8b5a6959bae73c85c23c5ac121b1855a0aa88520ab81fa1158a767c7809aa868acd0abcdc248892c90aac12a27c827e00382b614e850e0a69cf2046802e37d868e69586c62d6827650280fa23e8c9617083260cf9bae0149f1e0ed809a09e8ace21e99290a6c68e00b800e10e92fe4c59c0685e818a750427f1a380fa003a0c614f853a1439e7a7d2931682b413318e846904ac13209f812a27c427f27c813237d80fa2098a1209f838e11a427f1a381320058ee618e857a17c8242a2ea2aa37e8e1a54e413337d868e00b800e50282aa27c827e12485f639083020a6aaae04c857e160ab7a23982f214a80ca68a9e663ada7021c69fde0ec89ea0ab43030aa8df609f849217d8e4227c800e1a3940a00b80fa09d88fa4d98f16325830217a857a15f85822d8ab7a23982f20cb9cf27d29bae36d827a046871a48886ea2d59ff10c0c00e03e89f24d982761a38df650288fa970827e06f82aa00b8022696852273c830233885863398db6370a6aa9eb8afe9c88b92413430303e89f20039a5a351936609d868e50288fa3258f1612485f6390802e24b88e60c0832e3ad827a18d85ae488a3ee17889269c8430303e800e7d2868e00584521159fca18a9de909fc9f20aa8016a2e825221485f209f89f21a3802e03e800e1b19a5a14885c200d42ab0aa89f1090e2b209085fd0aac01618282aa09f825223a42ab03e800e18283aa2bf837a0cf85fe156868e23e8f1600582760c0820e160ab1a0aa88e90c0c27600380fa4d988fa1a38df6502802e69693de1489cf26eb85c201483020809fde1f7abf5062c1da06242b703e800e1579d6683189fe1da418b29f80fa003842e0fea0f64b7a102a4d910240787ea0cf837222ba02900fc02e03e800e6fa83fa71f402fae282b600b800e75980fa73c853a14d85067709cbe750820e8b98f2623e803d00bc02e0ad800e0e987460c2807a4d289ee0628a1e2d48cb6182868600fa82ea06430b0ad802e0039cbe03e9cf21539dc227c82a73c988f900bc02e0e98746182402f1d182b60e2839e00383a617d8e420a9a9ae73c934a1eb802e0c242a7390a46601d85829bd8a960a9438b003998d0d4c022005a8baa8292590adc2b627c42db03e800e1bc42b7003ab8a03e88fa0d482b600880160b683a61a48f260e6a11a3af9a560fa80760838e2e5bd825251a91be99643530ad89f20eb82db1a488510adc9f20b682b6ae280fa008800e4d983ea23e81ea07d83ae6898bb636d8f26023835211e8c924d38bee8a8a2f23bc435336d8bb6205908a8ba838a390883a1378ec10b6c2b604681beae280fa00380ca27c83ea23e8afe07a81f61a49dea7fc8f260b6857235a9a4223291d641086de00242db00381ea77a81f606f845a7c78be602782da0cf83520239f927f2829e05a903e3ff832215685f50b6c00e06f87ce1189fc90adc2b6ae280fa003a10e1a482da3c9839b03e800e7d2877a845940e083853a831ac5eb0584e61aa42db03e800e0ada10eae2869207d81ea7d29a7636d83ae3c9808e1dea116503853a2d2a0c60b6847217d42db36d8bb627c80220038c924ba8bee8d58ef10adeb8a03e8cba00388fa12142b3003a28e14f9ee908ec00e89a853e7b641970039cbe14f9d65062c39a45941730b19af259940fb03e89f104cc00e846857a0a641131beab2103ec69203e842a1a38f1604c930605ca9ba044849221c411303e868e4c1801a10981563c58446003844e3d98132112818a10a801604498f23989af60bc8899044ca5e0448a5a05c80fa1a381564c1803a0068f165c284423c984460039c663ae822a17da8e247c932905cc0fa10a827d044c0fa1a3930600684263c584460f582b103ec7061a4844a113800e00581723ca8ac23b78cae4b5931e0558442111811203e819608e98f24cf93deb0584a24f6851625a9bae7f2a01677a85c2156809a2fa82d908ec1560038f2a3b88e2608482160ad8a4629a85cd085c01623a85f5065c44611085aa4f689a228140fb00381723ca81564c78ede112844e04c8016209921a1b983924b784ce124838e94880fa63ca2821ab850e)) (q (ReplayFast.packedGroup 6 0x4a58b160138ebe08798f2176ac6e171404f00c842e45780ca00b800e00585f6485821263c403301380c200c8746055808d013c04e963408f08b802e0ec8f9a26e404f1a48276055813204a8f2604489f203f80c200c802e03e8022003801663c868e013808e03c870a162845e1188d4617c996a02e900a21486b21a18b1604981be9c18a3a2a882f23f48c9626d8b862308b8a08b8d660319b9e7389f0e7779f627ce9fd2026811a2fa816e3778c8e1d783a1023c00e04a8f26030802e00598f2013a5ee1a381320448032023813e324846604d8d522d88e3e17a85ba0854137030812a27c8f161a38f2604480fe03e8b0616b81362b892ca22185ea07e817e13d413f030802e00598f2044803203e847a04f85f2085413f030802e00598f204489f203f88521a18b1607c819e2a882fd023c04e030802e005868e04489f200c837a2c5845a0bc822e17e9fc23599fb9013c0c200b801663c868e04c811204a89f203f80320eaa88e3a48eb617d8b160bc808e01384528ba845616582f607e8c0604f99f9023cbb63c589f2008800e324934e1188bee16b8ef1013c0fa65a812a27c801600b80320ea8b160bc85f6156a88e06f80c21a3813204480fe013990e6759a1a65199ce08b80522fa811a02685fa0c899fa41d907e03c845e8d990426779996521816e05a84da34286a24ea9001013c12a27c801600b80320ea8b160bc85f6156a88e06f80c263c8e92304868e3c58f260448cba08680fe16f80221988c962b8827a21e85ae8fb9222219a912023a39605c892631185e240285ba13a84d2013855242a9086428836e0da840e104809a046814a40a8ffe0c88b3e2fa89167f64173030802e0059fb604fc5fa08b413304a8f2604489f203f80c200c802e03e80220058a362948a4e29289de27489da2ae80da04f98f21a38132369822aa2e822e0eaa6a6021819a17e85f6239855a0bc99f668799da664990a67f9a162de8dde025875e2ea8c8e0b499c904fcaba2928a4e2948a363388cd63708d9636d82260de885206681f904cc00e29393b1044c11200c81321cd82762c3812a0038f2604fa65a35181721b08a5229a8c96173417329186c104fc6fa04c411300c811204cc6922c3812a09da2b22948c9629a8a469e1ab7a00c800e090868e13b8f264e5412b27c812a00c8746055821217d849200c874604a821217d83aa0058276003a8ba0e781a297b8a9d04ac0321d180c200b801605598f103fc0321a4ac1604a8f2604f869227c868e03f827604c8032919800e00583a607d85f6390815a7198eba4ba8db609e92ca32585ea17b415b01d863d04fc12a00c80fe04f90ee351a6aa1a4813201d80223368f2633c8ce640291c600883a607d808e17d8332241413f03f827604c803291980fa008800e504879e8bd8e0a04a8cda3c5858622a91c68fb86aa36383aa8baab86023847904ac9f200c83a604a41331a480fe00c80760e9835104ac0321d185f6055821103fc692030802e96383b203f86a23e29549049c0ca02340ff963952a030960a055802e3e086dd03cc0c200c857a18b40c771c83167ff40c31a480c200c800e0ee40c3003876102cc1a62e780b29409b8d02cc3624ac403f7079c122229b3900cc9f200c849e00f80fa00c8d1a1a4800e02c80c2946802e005979e63c40c300c86921a380fa346822e03080c679f86c6abf80f1031c02e1cb960a3e0813d030c03203e86925e880fd00fc0161a480fa00ca8ba346803e12480b330f81764dd403f12780331a4802200c8d2e3398f2636e8dc236d803e00b801613188fe416814200388de9a3894e00b801605c986900cc02e003801600c80b263c80c295b8e5217240c31a3802e00580b263c8b0a00c8f2600f8492b1b812a11788321a0875a73b81c677940b31a3800e3c58e3a3c993f200f800e3af8c4a31a80322b989a202c8f16005849203082525e78c961b184f2ad782ae16b9066354909a03140c3063803d00cc03e124803200b8016030803e1248d2263c800e3c98ebe31283820eb868e4fc8ae602c8f1600882525e78c962b88c56ad788a221788a6351887a35486c650190660779cce7538b1e4089d5d030cf160038e3a3c9802e03e8022003801604980c220cac6e04c959a2a0924a1a382762ac8776135815904cc68e04ac00e9ee8f9613c40c3124803f00b80161a480ca2c580c2176803e00b800e30f822e3c591fe26e40c3005869200b80ca2c582f2214800e67899e63c9812a1a380b23c58132030ab5e326921e2bc9599030c00e02c8f166798f2692b8ebe678802225d88428ba8c762fd818a07d81f248888aa0308276454418b7df808e9d8892504cc00e3af80228a888424d3412b1a480ca005802e2c582f23c9885200398f2049812a11693267e08e2e4af987207d8d7a7df412b032801600b86923c598f22c58f26214800e9628f5e114808e39381f6a2f92bd00fc01657f402f1a480fa003812a00b819600f9dc24fa89f100fc00e03e8196) (ReplayFast.packedGroup 6 0x36922222a8b263c6a33a33c80a2214899225b9b6201a802221e9466a00828e096a3968bf851a06e9302054887605c8b628cb8512015800e4a4880e073867250a4173336900a1f68d523928df21698795054c00e64d9052847414f028800e2fc40db00380da38a83f21b3414700381373f88655049c0a201a8656040db620438fe103fc00e097a40237983c903ecade02040a3126800e12386567148a2a36b4083003828501ac00e01a86121b4aa268fa873e12c406b003806a0208655027c00e00440835e885ca17f81ad01ec00e01c8f8e19b97f901dce1a09188e101ac55619584925e8800e182937606b40670978c965104063027a189002c00e1254003000800a00d4007019a595000c00e0019e220008466887400700381c675e4003001800201d800a0dc8061001c00e81980020028006018c0a22144007003800201d806a0189c3a001a2020e5a2b603e406b003806270e80067b140630008076340800a03f8392214400300380760189c3a01e80020028392a8240630038062819800e01d841601aa0d9018c456000c00e75e8006880800201d8d020029e2204588ca072949e819806270e8096ad28135018c2de01e8376062400700380760028062105800670e83920618851001c17600380760188442819809a105800200288520e38396864a21211284464909e22878907e073808240680060334063003806283640a3495807501ac00e0009f020469d79018c00e0189c3a002803600381da75e406300380760e49d7a0028186214807a0b7828e0189e22028820a0a14063003811a01d8e9e07190968e08069000c00e01d800a0cf80627888102061885275e8416045a0da3a790968e0800288081c601ac146054806a21ea80687d40033a790968e0811623281ca0518002ad241030038076040812604dc416836412700380760189e220409c3a0c39d79040c00e0cf800a214813623c8bc208f406300380760189c3a0408bc2115a0660d3812686441370038d25049c5760054103003806270ea2120d58125018c4560039d7a01d81360cf800a0618852105a0da046a20201e80a2040a846425a3820189356884882e87d806a220814d018c00eae19ebe01881e205141370039d7a003833e01d800a0618852105a0da046845600380760cf800a0618852105a0da028807a040882287d883688487de4d5a846287ab86424a2223339ebd01dc0760038d85049c45681940ff00380aa06184ca88983ae1308b1288498c608c40770039e227e99d7a10f80fe01d9c3a0038096070811611184428788172819407701d800a20d83ae0424077003843e7e9a21205f800e049a1f68849d7a10f807670e87ea9ac900e8f1a84204d4077003843e1108075061c00e00280aa11d84c901dc00e049a1f61d79fa68849d7a019811610f82ce340800a819809ea1090764188ff296581fe05d85b2864a91614da1427afa3628b98076191864a1908c0e0f6826e384a39505dc00e0614127003a212002812605d9c3a20883a604241770039fa6002836205d900e404a3c6418a842640a0660de8852061c0aa12384c905dc00e7e9836275e81c2025806603587de002811605da066a10949e41d88c2418902664080ca1a289bd05dc00e0614127003a21275e843e0499c3a04d800e0709fa6864853610d9ebea4581571f7a4e1049c00e8649fa62088536a45a4e27af40ff00382e67889d7a0458d02002a20207288ca0499c3a03fa212ae9865287d807e05da1920d78156819837e062cd3651e417701f800a0e98d3603294f903fc00e0499c3a7889d7a88081ca23280660458442819809e055834205ba19240e902603fa1f6220814903fc82e85489e603f41270039e228809d7a0728116003a202049834604d41270039e220558135002c00e002817670e4083025829e4299185002c00e07da202002808210f81267889d7a04581be062a066055844e887418b0038082061c44210f400b003800a884808210f9fa605fc34a04dc442819400b0039d7a0209fa6019843e0499e2204581be1138446887a1e205d9c3a07da2020a788ca002903a409814a21e888204d41770038126788808210f8442819809e111a1e2113a21e7e99d7a04581be05cc346233a859020c00e04f9ebe02084861248919055c09e88e413f0039c5d04dd33687d41332ee82e904ac00e938828d049c44a0039d7a07a9c3a06f843e12184921158ffa819a1f6231841a88441138e9a6461748ced03fc00e97684c903ee212302882687d40f30088b85031c4ba06183c5030c00e27340bb8aa808f0039c5100ac00e42f822200aa3cd013c00e3cd4033003898900bc00e3ce40170a3800f1a4803210b92de29fab8a00b80fa0038016032804e0e3849202398f234884ce97e8f26a8f9e62087a8ba5e7822e26995f23e6a559023c04e1248032008800e005808e2f391f6a2e408f00c842e3b7800e38e9216013838e4b780fa172821d013c0ca00c842e4b7802e03e800e005915e))) (q (q (ReplayFast.packedGroup 6 0x47c01e3dc8ede0c3847a2f18b0a3cf96624e3807a01c8e5e925a6520998dfe1398fa232492ee9a991ca1f2923a4338676183824e15a858e1d9855101ec01e07b80ba01e80bf3e3822d01ec01e598803207b986a4e380be3b78f7211e830e5ec8bc6047985627483ba71a80670078f7211e8ede0c38bc62c2806601e80ad047c01e11e8ede0c38df632e982e3078a8a60f811e2c289e22bb87722ab854aacaa2526bf984e452911244787f222387ba2158ae2353816107bc01e00c80be3dca6520998d0212f983e615982e11e83c632e81ee61344bf007803215884be57c4563007803257b44bf00780be099803212fa7fe02082525ba44bf00780be3dc847a32e83c600ca65234081ee57d43c79948ede11e830e2f18dfe0088d3902fc0be157847d05ec46a243416326d8ada12f890d02fc55e12180bd042c01e17d40bf0f189ca007817a007810a01c816202f8b1a3e68d05157c07219c855ba00801e1568071093c9de1b88da6187824d156cfc619b98063e097f90d9c3663a88c4642d830d155c01ea2e43bf3dc8ede0c3801e0ef45533b78f7211e8cde008830e2f1908e95ba8020078022525a2a9060cb4eac2400f0038181153c00e1b5453f00385d5129c00e1294533003936d14bc00e674452b0038971149c00e286451f00392a50fdc00e0fd424f003824d146c00e39d451700390e1144c00e1bb450f003a1a506bc00e06b450b003875513dc00e14644f3003871513bc00e1db44eb003877d139c00e1c344df00386c9136c00e39540470038045135c00e3fb44d300385610a5c00e0a544cf0038751132c00e1e144c70038d9d075c00e07544c30038f7912ec00e3d144b700392d10f8c00e0f844b30038cf9128c00e316449f0038c65126c00e12d4497003a9c1123c00e23d44830038b81099c00e099447b003932111dc00e48c4473003937111ac00e95f443f003920d10ec00e14c442f00397c910ac00e4764427003aa1501cc00e01c41230038121106c00e345440f003898d0fec00e4fe43f300393510f6c00e8b743d7003a4f50f2c00e94143bb003a2710ecc00e78c43af003ac610e8c00eafa439f00391390e6c00eae7438b0039e950dfc00e65f437b0039d050ddc00e6fe436f00390bd0dac00e9ea4367003a6c10d7c00e73e43530039f050d2c00e67c434300399610cec00e65743330039a310cbc00e75d4327003a0610c8c00e7604317003a06d0c3c00e3cb430b003a1dd0c0c00e81542ff0039d6d0bdc00e78542f30039c2d0b6c00e83342d3003a1f10b3c00e81642cb0038f310adc00e78642b3003a2150abc00e75f42ab003a0690a9c00e7d4429b0039e490a3c00e67b428b0039fa90a1c00e7ca427f0039cd109dc00e7e642730039f9509bc00e6e442430039cad08fc00e7ac423b0039d3108cc00e693422b0039921089c00e6ab421f0039925085c00e66742130039c35083c00e863420b0039fad080c00e75c41e70039b3d078c00e70c41cb0039eb906ec00e77b41a7003a031068c00e811419f0039bb9066c00e66841970039e1d063c00e775418b0039c9105fc00e19341770039df9056c00e808414f003a0d5051c00e838412f003a0b1040c00e6d740ff0039d4502ac00e70240a3003a219010c00e711401fa00800e12080aa28c800e02aa70a1208042028800e04b9305004c00e03f8012028865620a801e01c40ff00484920038146004843e3c6882a028806a19594ce3f980da336802233c91c604080fe3ab93b606b8eaa3c18c3e0568b6205399368cb8a5e0b2415b00380a21958012051882a01a94ce3f980da10f8cda0088cf2471810203f8eae3c6852e4ed820e31d932a08aa55e0a1414f00393b62d88bf664d85a6494410300380220a1828e0ce8ac6037815a02940ff0038146004843e3c18f1a20a80a201a94ce3f9802203f81020de85f60cc857e99d9009040c00e03f8012195843e028814601a8f063c69c5233181021149251040c00e4ed91da1678122124813503fc00e004843e336882a028814601a86565338fe60088cf24718f1a03f810206b8ec60ed8a4630f85b61188a1a25d92e208b4103003801210f882a028814601a86565338fe63c69c5221e85be040812617c8136048857a118845e7418512286955a003843e32e867225c87561489f06313873104dd4aa5d08631049c00e08d870a0484103003825e196849217d40ff00386560288e76007c67219b88d5004c00e03f801e0049bbe08b40ff0038656028801e0048f2e01a8102049807203f8175049c00e0078135040c00e0078125004c00e0288656007806a0538102003814e3ba801e028806a195801205dc00e19c866e5fe98063e08fe1053c00e10f8ce608b401f003828e003814e0078176021817d05dc65603681523c18f1a339814e028806a08a817627e88728fb82520a2401f003801e08884a5061c00e05fe57e22c41778bda90e3f941730039381054c00e10f414f003843e0038dd20538b023c18656) (ReplayFast.packedGroup 6 0x84821e03383260c58e6a8c484e5084cbce0b7838e47e83f1033c1c20148436033420f009804205d814a1798262033c0ce084820d033c0960d380ce403a3c6a1083120ac8566118830905bc04207080264b78116025805205d814a085807a1798262084820e0d380ce403a3c640da8420c6816e0ac8bde2308c925e88d51098c0960d5a83641f901a033423f27f823d085c042070803600992de003817626a809e3c6a0a2084c38e457419f3dc80729a5925d066c19a0bf82ce0b4819e06f8435066c19a06f81f20849682440901e085819606e835622b42170458599084c32e8b5835d066c582113844a06682ae062832e0d78d5a0258061066c44a00d819a070a2d606e41e726a81e1067c036070844a0bd419b00d81c2112819505dc01603e9142013414b0dc8531047c1160468175010c04213284c214b410305783f9010c60201081e60008406075826d01ac29e3d48149010c1e6000840609b804201c806a0e58bc20c1801a098406b01080720098002047800e0848d7201a858246789aa26ca48a040406b000804235c81e6101826e110819e00982f22e8833e0e380aa39b8c2e468a3c601a410391098bd01ac44aa0d8101009c026066806a078c03611283f9066c8260544063321833e018a24a3cf88c213b89c63978c6a9d2832d01ac0ca01a412b0ab84060a2406b01a808600540775e88f6ea7c85d101ac02601a807604aa6468f8a98e2f4804e9d58ede02381520f284420fd84461248136134412b26583b901de3a21ec87aa0048b4e103406b009806a125812a20983d901ac026000878a6de802211d85e1009cbca032819a27481e201a82164848b76ad790b632688260898c9611d825e212836a9a694e61829b7a3c6a37e0098fa613d858e44d40273dc84e613b807600996b206b42533078045085c1e212e8011074c1721fb8045049ce9a0ed406b032858200d81e206689d22f281ee209801213282264ba92caad785263268c964f382528cb837a01a8126162821611785aa0ea854e3c6850a14881da09f406b07b81e20ad80ca5e880360788bca209806a132852a4ba9212ad781d2326a5223eb854e207a3310adcede5e8aa0e16996b220981ad078c19a0328bca112a8e222a878a01e82b600d81e208b42b72f280caa3888aa08cc44a07e419b2f2819a8e887b21e9801a021801232785dd078c95e08c81e10a3c9e60274233074895e0ad422b05683ea0d7419b06688aa18a42270d082320fa8349074c1d20708201087c0aa03f81a210d820d085c3fa00d419b18a862e066825a0979306004419b032861e3c188262298966187887a1f780120b9844a066a3ee29289da08a828e0ce8216213900a0cc8385066c7de295821e0d08586066834a2138eae0e1835a08943332fe833118bc7922f28cf518ae706005461fad1809d178ccbe178962d184d21231d460b9d4809d181cbb636c8996ad74603327840d17fc26a013414f05387ea0b645fb0bf8c0a0cb45f707481de06245f306587ea0bd42830a0956d0ccc3460cc40bf31880bd17bc2be15445e706782ce1fa8325003c8460038079178d5320b0855d177e5920f745db1e69262009836d175c08e15545cfa568079172cb3201e45c72a68079170c00a34a8bc63eba9ce1d0a58916cca9a20f42e331b87e21fb82e2715401f00785b116fc01e1ae45bb007887101dc01e01d412700781250a0c01e0a044f700784f513cc01e13c410f007810d16dc01e4dd4237007823516bc01e51f41370078135169c01e172456f007856d168c01e41a459f007932d165c01e3d643b300783b1163c01e411458b0079301161c01eb084583007885115fc01e5b8457b007983d15dc01e57d457300796e515ac01e57e4563007967d157c01e57c455b0079605154c01e57f454b007960914fc01e572451b007860913bc01e3f944e7007a2a912fc01e5bb446f00796c1102c01e5be440300795290fcc01e18143c700798690efcfce2cd43bb11a88b50cdc3ca146833610085e50cdc51a0f28336102939e6cb437714f81710d9c84601ec07a07bc0ca08b407b023952e01e82c201e81ee58690d60d98f92588436707b961a43583660a4961a0dd942d0d9c2ba01e41ef589a802573807a188836607b96190d9c366023952d0ddc82a9e843670b08079093cf7e08b41ef6d89621058cfae0fc411f0bc888a07940bf007955901ec01e57b40673ab836500aca9200a40330078f72019803263c83f23b7830e01e801202ed142005407b0078f7201998f200c8ede0dd82ca336807a423a56611ba56d01ec2de0b98011019c0323dc93123dc8032157a496994847a11b84c2004403300c806602f801e02e8f720478ede0c3847a2f1807a9948dfe4bb802210e83be472411f007806626e822d019c01e01e806663c8aa24e38f7204784ee3818e0a37f843a4a384e231187ca095861d047c55a019c0663dc801e3b7830e11e8bc64e38c92423846295b4067007811e61a8f72598938e30c8065)) (q (ReplayFast.packedGroup 6 0x1dc09200d891202680764b783ed01dc08202480360269b7a00c80ca2448ad22b18ade097809e01d92ca47081fa00584da021ac123c6884611589f6140842901dc25e0968ade6de803202380ca0308152127844611086be12484d201d81360ec8335027c256024803602680ca24481fa11281522dd80e9026c0ca03b80e21258082a00825641592aa0b78b76054409306f891203280929868329024c1be24480ce0248912026809d024c09a02480ca2dd80d211781b64e2812215585c216740cf244809a06f809203280ce03484669a0852621a8d6a09e8045034cb7648492ca1f1a30e24092ee4d38d4e2b58bca2f1aa8616c8aa213c40cf244809f06f8092054409b112844e8c340931f18b0616080920e483960448a466d2409713383c9024c5820e48396211407337489c2112844e930406f4129bde3d38f4a3408a2e28882a24f2915901ad4660ef806e01a8f7e552806a0ae803501ac06a92fa4e62a3807a5199c6e100857600d8166aa5912a446856a1dc8aee1fd81da224406b0ef806eaeb806901bc00a3648af501ac55e3df9639019c69a08d923e04d40330328031017c7d606c40573079575014c74e1f89b45010c97a577402700984ba12a402702093d61ed400f06187d20ee40030108052015800e017818e070803607e805e01480720a182d60158042003818e0708036045809600982761d78002032806601188c62e587ea0d4807a116845226589aa14981224b2809e3238be20a78f1a05a820a40f903a8d191968d9806e37794860a682a618385e9019c056010800e014805e06381c200d849201c8116025800203280265008092149806606b806a40397c6034839a1f7a2e901ac0968f19036490816a0d4829e1148121019c0022ed8056010800e014805e06381c200d8492032806a2dd92ba0198611024cbb632486068f640731808001017c002180805d01ac996267828d017c0560fa800e00080ca014804214a80da08981c200d805e0cf83620d68346106812e08a845a8ba8bfa422a96a36880922a88eae390809e3018b39017c05200080ca017887a01a81ae14e84ea2f18f1a027a7da6d884dd01ac002032805e21e92ca48480520158042003852a07080360fa80260b68bb2500809601a807a035860a4048f1a43d81461e08522128837aa0085e901ac7de0538bb6af6405f0158042003805214a8026500811e070992a5f1400f015804200980521128456119845e149812200381f200d8582050805e0fa822a0b698fe10683aa06b853a13a8536141851601a8379017c33e04e996a50082760a183521d78c8e0268beaa1690768d98ff20f381fe18386260a9805e4588dda13e405f2eaa2e6082400f01480021128466149845601580ca0108026500800e05c81de00d8492067850e01782760d487e601c842e3ab80124ae4073026815d017c3ea08a82da2209021015c0560628456015818a00982fe014827e01094020d7809a0d1805e0cb87ea11982ae01ca859017c042014827e0d783460268056062844a00982fe50084660ab8bea0c6907e406845e01785820ea80fe14e85361418322090823a01ad38a3b3405f06f81f203587e608040570408036015849201480260bf8002032804201787de1fa832e2ed818218480631038011017c036014827e00080ca01e899626a92ca0278f1a0c88522020a32e08e40579698035000c042009805250080020548056017848e1f9806211285f605b4063000815201881de2afa34644f87e621fab5a1138129017c02601480020158152010940201780ce06f81f213580960458406222844601a8271033c15200d81c2018c44a135405f0178026014800201580ca0109402033809e05687de01881be07c816f135809609f81520008442113835e04a8346057cff6a16406309f815200085820cf8382113844a0d7812a135809a018831ea16415b0148152078805209f805e03280ce02789e60a5853a0c8814b3a5a2ed033c05e03280ce26a84926d88c7d033c0520788151017c0260148002015815201083ca1fa807a079802601483ca010800201587ea05480ca027844206640570bf840609d405300981760148dc236d800d014c176009805201580ce00340530148042052835e02680260bf805e160833e0e5832e46187ea01ccc8241f405724482ee05d8cba014841242791e2010814a0d7809a00982fe01781be07c818a033832e17e87ea0d5807a03589aa40380728f1a842360405305d8042052805201580cf0e5915d015c02600380ce01581f217c40cf03385820e385820cf8036050813a05782ce06e83260688b96119844a117a7e60aa815a0c090f243f8be2323a39246b83ce30d860e1898e6a0698f620c5415f160833e026815e06584660aca85a41f901ab0e89fe072415f02685820cf8036050918663f907e406ac3a08f40cf06f81f20bd819623181b9014c0420148176052802605781c200d92de003816e083807a26aa792265809e13b92124b28f1a) (ReplayFast.packedGroup 6 0x3728e963c69c1e01c9b8e2e980c67058096704801241b900603380a600f9c223218045033c00200c9c2a3729c1e01c8151031c00200c9c2a3729c1e01c822e13b80aa3589c2216580a670380c66f4409701e801e03b407308b84160e590326ce9bd20259c222758d62704807a70540136e380aa1509b6e00c9c2a37280020be833e0358012126403b2ee800200e8072037841e10c80ba6f49b3a033811a70880f2432a392a1140f36e3800202a867618380d61508ece6db40df040822e0b2926e3288ee22fb80f101cc10604080023a58f1a70780720258d9a01e9c220449c1101cc03a00080aa0cf83966e380d6150801e6db8ece46a860e70490d219d403b040800200e80723a5847e025407302a872a70a40633b78fae43580dd00ec102000803a3eb90d611f838900ec10601e810208b8bba00e811670a810e37f80720088061045c10601e9c120008f1a3669c1e70881133218a7a6ce403b704822e000833e0e5803a6e3810e4be9c2a3c6803d041c10208b80f6705895e01041033728dce2cd40ff7059c1a70487e20d940cf02a9b8e2fb80ce04c854670940cf6f480aa6fb861a00a846205f40a72fb8caa6e380aa15180d604c9c25007c0a60e880160078a02033401f029801d037d93284f40cf02184a5016c8aa01640c71a686161098029010c5c62cb402b14f804200a822e14f824e03195e900ac0fe14f802a574946654982ba037846a033402b00a9b62579402b00a95ea14f8b12460810100acb1214f90d6519802a5799526aff95d1040d46654940ff14f8043023804103dc00203840ef06fa03503ac1be270403707e803501fc07e00d40e31218035037c99e00d40db12a8035035d26a02a40d3000843d02bc00202b40cf02988b5031c00213f40c3000847102ec00233740a70008a0d027c002164409b0008aa5025c7de31f407b2078079024c82201e408b1e2807901fc98201e4077200807901ccc4601e406b2068079019c00212c40630008439015c00202b8479014c6b64fb83621f0404f01e9b7a00d40470008cd100ecc6a01e402f01e89aa00d402b0008161009cdf600b400f003838e8f0400f991a3a62a48bda0b7800210c8026122839e38282661a584b20038ec5009c08a2f6a3e6000843212b801646a83d600b804e3b78aaa13b401f00b9eca013401b00680024a384e246a83d5006ec0e202882201f80022ad8cde3329336008801a3c691aa3828422976803200780261698029009e5da00c8a922748f5600980f616d802b1479f921509ea9009e5da155401f3c6a5da0008cde00884223828a92274851a5ac80f63d58555006c01a0078a928eb802200a401f008800200790fa16e8cee49890c1007c3a6042401b12080022a98a92337801e00680f616d9b7a00c80267e4851e151a1d5009c0220009b7a16485da13b401b008800243e8a9227485ba006401f3828ef9006c0a60db401331c86f613b400f0ec84ee31190b5000c00e006801e05c8012009808e07da802000866e010853d009c5d6004c00e006801e0dd8012009a8026d8803651981524848cba00e822e011807aa968251011cb122a68b32a56a45a3dc804603982ba157404701188ee54d95261a98c19011c40a15c857e11b8ed65eda4baa52403b30e8559009c01a003801e0dd9b626de84924a0807a08b8056011401f00580fa12d401b11a80fa1808026007801a00382ca013803a0df85121238d4a01c844e1108446112808222e82e6096825e0f7805201f882206a89c5014c05213b8f6e298a14663e913201240533a5812500ec0ba0134027124801f180804e0b28582032844a1118442023840e075803a13484d60a781f6000871215884c60cd8ea2a7c401b519801a16080ca6d89b7a125a8024a0844611293060f881d613484d64da83c9006c492112844600d801e020801618083d645084d607181ce006401f0cf8392007802500ec00e180848d009c2e61709466020a80200586020f58ece01984d1006c6da000400f01d807a0038036257801a009abae08b402701d807a0038036257895a0329661006c07601e800e00d8946256801a16f82ba0239711006c07601e800e00d895e01a822d003c01a180802600380ca0068b7601d807a244803a2ed8bca01881ea0118052005846a920822e041894224a8c26064976d018c00201880921f99fd20f9a0ed024cd1e00040635318001014c91201181d201480de02040531f8800201483fe6e5403b003801a4ba8026032852601d8492184804635a822d009c492457801b003807601e801a054a3a600e92f200992e62f581d600b403b0e58392009c2e2000401b0068912125826a0138bd64b98231006c49e00680ca01d849600983ca133822d009c0ca018401b0b9800e03281be01d891200b804e0f68f722b5801a00e844e124a9e2031988e96687fa31f8095003c076244800e8e6802617fa66eb1440270098011018c26a05282c9003ccda244800e018407701d891200380121e3840d))))) (q (q (ReplayFast.packedGroup 5 0x1fc07e00d400f034800d022c6220034087091800d020c0ba003400b02c800901ec0a60024077958800901be92e003406745d8009018c85a002405b2ba8009012c69e003404701e8009010c076002403f1a9800d00ec04a0034037023803603d8042007403703d802e023801e002800e966954601280c641e953900bc0f60ae800d007c00e0b182ba54f40170b1800f00397a2005400f0038549005c01651980162c4800e007a9821188af5007c0d6007401700b80460a4801500bc08e12f801700f80f5003c00e023840217b8f3e00e8059003c00a005821a020824a0238f3e00e80223b58afa19a802e100805a1548aea01d897e156805e15d800e15aa8ce45d917201f806d003e2f60038035017c00a2ba885a027405b2c49b62032404f3cf8039009ccba009403b3dc80de00c403700080fa03080822b1a2f62a58e0a019800600d400b018808e01680b6024800a6d88089002c086002805e0ae804e0338021002c04a0028d2a3eb8cba02680ae37d8d020ae804e78b806a00e8912028872602a40b70b0805900dc9d20db80b600d40df91080d501cc47a0158cba340807100ec03a07b40d704381ed034c9ae07b40cf8a781ed007c01e15b40cb00785a1031e5de07b40bf93581ed02ed3c207b40b345181ed02ae4b207b40a74f181ed027e91e07b409734281ed024c01e58b408b0079635021c01e4ad407b24781ed01dc94a07b407336081ed01acc1e07b4063007855d017c01e58e405b0079531014cd8a07b404b3e481ed011c01e00c857a03983c500fc2be100403b355806100ac3d200a402f18385ad008e80200a401b3ba8029003c01e0064007003803a024807a008802e5199b6211f851a16d800607680be75583627334023038802211f8281008c0160328022038803a01d8456116844200f817a03a403f00388aa05440230cf803a01e809200380b200c80523749912021807601a802208183ae4748519008c086038803a024808a03a82224988022042804a430805d00ec016021803a2f2805900ec08205583d5004c0d23508055001c0aa0019c261519b8d001c0020049c1a00e841e10c809e2f18f1a02e9bd26e3822e70a9b3a3599c2203582ea3009bb602c800641784660f09b5900ec002707803a1059b3a6f4811a3228a72704800f007800d00ec1527078012706803a70a8d7207b403b6e3801202a803a37480fe150801e46a9b6d00ec012706822e356844e708401300080f62ee803a00c9c2a) (ReplayFast.packedGroup 3 0x1e85ca54f400f00b808e54d8046001954600c927e3b780560c38d0237d800e47791e6449918e01d8a16289808639e400f00b808e49f803201c400b00b808e001954600c927e003954a3b7847a0c3809a37d801254e800a173807e005953d003c036244802e02380065518e1e01b922a48b918e47a800e54f805a25f400f00d891200b808e001954600c85ce01a8a8a39c802601440076d88002023802e54f97a2552800e54d8036001a2f654e813e00c8066005807d003c002016804200c808e00b80620178096006935a00a800e5484033023802e00e804e00c95464359549)) (q (ReplayFast.packedGroup 2 0xb808e55180323eb953e010805a2a1a18645e918e004952200580be00340131bf8ede97a8d020028fae023801e000808e00b800a3eb953e01080065518032016a18645f91ea020800f0369519002c08e00b800a1a6804a00f952295c9549002c02e0238006551800a54d800e552805e) (ReplayFast.packedGroup 1 0x8802e023800655180020229549000c002001800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33692 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 0 4 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1113,(zp true [55,59] [32] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z1864,(zp true [28,31,59] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z190,(zb 33 5 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),Z190⟩,⟨(R u26 Z1308 26),(zp true [7,47,55] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2044,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z2787,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2201,(zp false [17,39] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u126 Z2978 126),(zp false [6,24,27] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [14,47] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1617,(zp true [14,35,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u126 Z3185 126),(zp false [17,18,27] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 6 4 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u12 12) u76 76),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1885,(zp true [31,37,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2659,(zp false [3,29,57] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z263,(zb 41 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z263⟩,⟨(R u26 Z1324 26),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2061,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2061,Z2061⟩,⟨Z2830,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11] [16,32] 0 1 (by decide)) u12 12) u76 76),(zp false [30,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1503,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u12 12) u76 76),Z1503,Z1503⟩,⟨bk107.2.1.1.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z991,(zp true [21,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u88 Z1660 88),(zp true [19,28,62] [] 0 0 (by decide)),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3220,(zp false [17,20,54] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 5 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u88 (R u87 Z1229 87) 88),(zp true [7,19,55] [] 0 0 (by decide)),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1956,(zp true [35,37,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2680,(zp false [3,57,63] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨(R u87 Z329 87),(zb 47 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨Z1389,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u12 12) u76 76),Z1389,Z1389⟩,⟨Z2082,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨(R Z2864 u24 24),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [39,57,63] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),(zp true [14,19,35] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk43.2.1.2.2.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3078,(zp false [9,24,30] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u88 Z1022 88),(zp true [28,59] [32] 0 1 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1755,(zp true [19,47,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3272,(zp false [17,27,51] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z139,(zb 26 5 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z139⟩,⟨(R u88 Z1245 88),(zp true [7,31,38] [] 0 0 (by decide)),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1996,(zp true [37,55,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2750,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩⟩,⟨⟨Z354,(zb 53 5 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),Z354⟩,⟨(R u26 Z1414 26),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2099,(zp false [9,51] [40] 1 0 (by decide)),Z2099,Z2099⟩,⟨(R u88 Z2882 88),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1591,(zp true [14,28,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.1.1.2.2.2,(zp false [27,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3101,(zp false [9,29,57] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨(R Z1064 u23 23),(zp true [35,55] [32] 0 1 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨bk43.1.1.2.2.2.2,(zp true [21,55,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R u126 Z3301 126),(zp false [17,30,54] [] 0 0 (by decide)),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 3 1 (by decide)),(zp false [17,54,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),(zp true [59,62] [32] 0 1 (by decide)),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1870,(zp true [28,47,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2628,(zp false [3,27,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z194,(zb 35 3 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),Z194⟩,⟨(R u26 Z1312 26),(zp true [7,55,62] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,(zp false [3,18] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1467,(R (R (zp true [11,35,38] [] 0 0 (by decide)) u12 12) u76 76),Z1467,Z1467⟩,⟨(R Z2206 u110 110),(zp false [17,53] [46] 0 1 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2989 126),(zp false [6,27,63] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [14,62] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u16 Z1628 16),(zp true [14,37,47] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2435,(zp false [39,54] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨(R u126 Z3191 126),(zp false [17,18,53] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 3 (by decide)),(zp false [18,27,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u88 (R u87 Z1179 87) 88),(zp true [7,14,21] [] 0 0 (by decide)),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1889,(zp true [31,38,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2668,(zp false [3,33,39] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R Z271 u14 14),(zb 42 0 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨(R u26 Z1328 26),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2065,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2065,Z2065⟩,⟨Z2834,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,19] [16] 1 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u76 76),Z1514,Z1514⟩,⟨bk107.1.2.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z998,(zp true [26,31] [16] 1 0 (by decide)),Z998,Z998⟩,⟨(R u88 Z1669 88),(zp true [19,31,47] [] 0 0 (by decide)),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3236,(zp false [17,24,29] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,(zb 20 2 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),Z88⟩,⟨(R u88 (R u87 Z1233 87) 88),(zp true [7,21,28] [] 0 0 (by decide)),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1965,(zp true [35,38,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z333,(zb 48 1 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),Z333⟩,⟨Z1393,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u76 76),Z1393,Z1393⟩,⟨Z2086,(zp false [6,17] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2869,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z724,(R (R (zp true [11,21] [32] 0 0 (by decide)) u12 12) u76 76),(zp false [53,57,63] [] 0 0 (by decide)),Z724⟩,⟨(R u126 (R u78 Z1561 78) 126),(zp true [14,19,62] [] 0 0 (by decide)),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk107.2.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3087,(zp false [9,24,63] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1027 88),(zp true [31,47] [32] 0 1 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1770,(zp true [19,55,62] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3282,(zp false [17,27,63] [] 0 0 (by decide)),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(zb 29 2 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R Z163 u12 12)⟩,⟨Z1254,(zp true [7,31,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2015,(zp true [38,47,62] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R Z2759 u62 62),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z360,(m.conC 3 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),Z360⟩,⟨Z1420,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u88 Z2886 88),(zp false [6,17,24] [] 0 0 (by decide)),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,55] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1602,(zp true [14,28,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk109.1.2.1.2.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3105,(zp false [9,30,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z1070 87),(zp true [37,47] [16] 1 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R u126 Z3305 126),(zp false [17,33,51] [] 0 0 (by decide)),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 5 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1126,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u12 12) u76 76),Z1126,Z1126⟩,⟨Z1876,(zp true [28,59,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2646,(zp false [3,27,54] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 37 4 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1316 26),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2053,(zp false [3,29] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R Z2813 u23 23),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 6 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1473,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u12 12) u76 76),Z1473,Z1473⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z962 u23 23),(zp true [21,26] [16] 1 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u16 Z1635 16),(zp true [14,41,62] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2456,(zp false [53,63] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨(R u126 Z3199 126),(zp false [17,20,24] [] 0 0 (by decide)),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u88 (R u87 Z1183 87) 88),(zp true [7,14,47] [] 0 0 (by decide)),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨bk109.1.1.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2672,(zp false [3,39,54] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z307,(zb 44 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),Z307⟩,⟨Z1362,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u12 12) u76 76),Z1362,Z1362⟩,⟨Z2069,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z2069,Z2069⟩,⟨Z2843,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,35] [32] 0 1 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1519,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u12 12) u76 76),Z1519,Z1519⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3063,(zp false [9,17,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z1005,(zp true [26,55] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3260,(zp false [17,24,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 21 3 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u88 (R u87 Z1237 87) 88),(zp true [7,21,55] [] 0 0 (by decide)),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z1972,(zp true [35,47,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 51 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨Z1398,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u12 12) u76 76),Z1398,Z1398⟩,⟨Z2091,(zp false [6,29] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨(R u88 Z2873 88),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z750,(R (R (zp true [11,28] [16] 1 0 (by decide)) u12 12) u76 76),Z750,Z750⟩,⟨Z1575,(zp true [14,21,37] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk107.2.1.1.2.2.2,(zp false [24,57] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3093,(zp false [9,27,53] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z1031,(zp true [31,59] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1775,(zp true [21,28,38] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R Z3287 u62 62),(zp false [17,29,51] [] 0 0 (by decide)),(R Z3287 u62 62),(R Z3287 u62 62)⟩⟩⟩,⟨⟨⟨Z174,(zb 31 2 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z174⟩,⟨Z1292,(zp true [7,35,55] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2021,(zp true [41,47,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u126 Z2771 126),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z368 16),(zb 55 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨(R u26 Z1428 26),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2155,(zp false [17,27] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u87 Z1606 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [29,53] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [9,39,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z1095,(zp true [41,47] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1849,(zp true [26,35,37] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3310,(zp false [17,39,51] [] 0 0 (by decide)),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 5 5 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u88 Z1134 88),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1880,(zp true [31,35,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2651,(zp false [3,29,39] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 3 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u26 Z1320 26),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2057,(zp false [3,39] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨(R u87 Z2822 87),(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 4 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1497,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u12 12) u76 76),Z1497,Z1497⟩,⟨(R u43 Z2225 43),(zp false [18,29] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,51,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z980 87),(zp true [21,47] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1647 u24 24),(zp true [14,55,59] [] 0 0 (by decide)),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨(R u126 (R Z3208 u110 110) 126),(zp false [17,20,33] [] 0 0 (by decide)),(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 0 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1190 87),(zp true [7,19,31] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk109.1.2.1.1.1,(zp true [31,55,59] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2676,(zp false [3,51,57] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨(R Z324 u23 23),(zb 47 0 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),(R Z324 u23 23)⟩,⟨Z1385,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u12 12) u76 76),Z1385,Z1385⟩,⟨Z2078,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2078,Z2078⟩,⟨Z2851,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2851,Z2851⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,55] [16] 1 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1530 26),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2242,(zp false [20,63] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z3073,(zp false [9,20,29] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z1016 88),(zp true [28,31] [16] 1 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1742,(zp true [19,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3264,(zp false [17,24,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 0 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u88 Z1241 88),(zp true [7,28,47] [] 0 0 (by decide)),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(zp true [37,47,55] [] 0 0 (by decide)),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 51 5 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨Z1410,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),Z1410,Z1410⟩,⟨Z2095,(zp false [9,24] [40] 1 0 (by decide)),Z2095,Z2095⟩,⟨Z2878,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2878,Z2878⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,35] [32] 0 1 (by decide)) u12 12) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,(zp true [14,26,28] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3097,(zp false [9,29,33] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z1035,(zp true [35,37] [32] 0 1 (by decide)),Z1035,Z1035⟩,⟨Z1781,(zp true [21,37,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,18,24] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u126 Z3294 126),(zp false [17,29,63] [] 0 0 (by decide)),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z183,(zb 33 0 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z183⟩,⟨(R Z1302 u90 90),(zp true [7,37,55] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,(zp true [47,55,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u126 Z2777 126),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u88 Z389 88),(zb 55 4 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u88 Z389 88)⟩,⟨Z1448,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),Z1448,Z1448⟩,⟨Z2177,(zp false [17,29] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2942,(zp false [6,18,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u26 Z894 26),(zp true [14,31] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1612 87),(zp true [14,31,55] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [30,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1103,(zp true [47,55] [32] 0 1 (by decide)),Z1103,Z1103⟩,⟨Z1858,(zp true [28,31,38] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3319,(zp false [17,39,63] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 5 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1114,(zp true [55,62] [16] 1 0 (by decide)),Z1114,Z1114⟩,⟨Z1866,(zp true [28,31,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z191 u76 76),(zb 35 0 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),(R Z191 u76 76)⟩,⟨(R u26 Z1309 26),(zp true [7,47,59] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2046,(zp false [3,9] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2792,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2792,Z2792⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 8 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R Z1464 u76 76),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2202 u110 110),(zp false [17,39] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2983 126),(zp false [6,24,53] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z932,(zp true [14,59] [16] 1 0 (by decide)),Z932,Z932⟩,⟨(R u87 Z1618 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [33,63] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u126 Z3186 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 6 5 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u12 12) u76 76),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1886,(zp true [31,37,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2662,(zp false [3,29,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z268 u14 14),(zb 41 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨(R u26 Z1325 26),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2062,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,11] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [30,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1509,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u12 12) u76 76),Z1509,Z1509⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z992,(zp true [21,62] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R u88 Z1662 88),(zp true [19,31,35] [] 0 0 (by decide)),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2505 49),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3232,(zp false [17,20,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 19 3 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u88 (R u87 Z1230 87) 88),(zp true [7,19,59] [] 0 0 (by decide)),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1959,(zp true [35,37,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z330,(m.conC 10 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),Z330⟩,⟨Z1390,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u12 12) u76 76),Z1390,Z1390⟩,⟨Z2083,(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),Z2083,Z2083⟩,⟨(R Z2865 u24 24),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (zp true [11,19] [32] 0 0 (by decide)) u12 12) u76 76),(zp false [51,53,57] [] 0 0 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1553 78),(zp true [14,19,47] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,30] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3082,(zp false [9,24,39] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨Z1024,(zp true [28,62] [16] 1 0 (by decide)),Z1024,Z1024⟩,⟨Z1756,(zp true [19,47,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(zp false [3,17,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3273,(zp false [17,27,53] [] 0 0 (by decide)),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z141,(zb 28 1 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),Z141⟩,⟨(R u88 Z1246 88),(zp true [7,31,47] [] 0 0 (by decide)),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2003,(zp true [38,41,47] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R Z2755 u62 62),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z355 16),(zb 54 1 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨(R u26 Z1415 26),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2100,(zp false [9,53] [40] 1 0 (by decide)),Z2100,Z2100⟩,⟨Z2883,(zp false [6,9,39] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [11,47] [16] 1 0 (by decide)) u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1593 u23 23),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨bk109.2.1.1.1.2,(zp false [27,51] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3102,(zp false [9,29,63] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R Z1065 u23 23),(zp true [35,59] [32] 0 1 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,55,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R u126 Z3302 126),(zp false [17,30,57] [] 0 0 (by decide)),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 2 (by decide)),(zp false [17,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u88 Z1122 88),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1873,(zp true [28,47,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2635,(zp false [3,27,39] [] 0 0 (by decide)),Z2635,Z2635⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 0 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u26 Z1313 26),(zp true [7,59,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2050,(zp false [3,20] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2810 u23 23),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1468,(R (R (zp true [11,35,41] [] 0 0 (by decide)) u12 12) u76 76),Z1468,Z1468⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2996 u90 90),(zp false [6,29,33] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [19,37] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1629,(zp true [14,37,55] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨(R u16 Z2451 16),(zp false [39,63] [40] 1 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u126 Z3193 126),(zp false [17,18,54] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 4 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u88 (R u87 Z1180 87) 88),(zp true [7,14,31] [] 0 0 (by decide)),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1890,(zp true [31,41,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2669,(zp false [3,33,53] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R Z272 u14 14),(zb 42 2 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R u26 Z1333 26),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2066,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),Z2066,Z2066⟩,⟨Z2840,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,28] [16] 1 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u12 12) u76 76),Z1515,Z1515⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z999,(zp true [26,47] [16] 1 0 (by decide)),Z999,Z999⟩,⟨(R Z1674 u80 80),(zp true [19,31,55] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3237,(zp false [17,24,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 4 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u88 (R u87 Z1234 87) 88),(zp true [7,21,35] [] 0 0 (by decide)),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1967,(zp true [35,41,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u87 Z334 87),(zb 48 2 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨Z1394,(R (R (zp true [11,21,41] [] 0 0 (by decide)) u12 12) u76 76),Z1394,Z1394⟩,⟨Z2088,(zp false [6,17] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R u88 Z2870 88),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z726 16),(R (R (zp true [11,21] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),(zp true [14,21,26] [] 0 0 (by decide)),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk107.2.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3089,(zp false [9,27,29] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u88 Z1028 88),(zp true [31,55] [16] 1 0 (by decide)),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1771,(zp true [21,26,28] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3283,(zp false [17,29,30] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z164,(zb 30 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z164⟩,⟨(R u26 Z1255 26),(zp true [7,35,37] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2017,(zp true [38,55,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2762 126),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z362 16),(zb 54 4 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R u16 Z362 16)⟩,⟨Z1422,(R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76),Z1422,Z1422⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2887,(zp false [6,17,29] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,59] [16] 1 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1603 87),(zp true [14,28,55] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.1.2.1,(zp false [27,57] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,33,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u87 Z1082 87),(zp true [37,47] [32] 0 1 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨(R u126 Z3306 126),(zp false [17,33,53] [] 0 0 (by decide)),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 1 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1128,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u12 12) u76 76),Z1128,Z1128⟩,⟨Z1877,(zp true [31,35,37] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2647,(zp false [3,27,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 0 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1317 26),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,(zp false [3,29] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2815,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z503 78),(zb 62 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1477,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u12 12) u76 76),Z1477,Z1477⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z967 87),(zp true [21,26] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1637 16),(zp true [14,47,55] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2478,(zp false [57,63] [40] 1 0 (by decide)),Z2478,Z2478⟩,⟨(R u126 Z3202 126),(zp false [17,20,27] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u88 (R u87 Z1184 87) 88),(zp true [7,14,55] [] 0 0 (by decide)),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨bk109.1.1.2.1.2,(zp true [31,47,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2673,(zp false [3,39,57] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z309,(zb 44 2 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),Z309⟩,⟨Z1365,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76),Z1365,Z1365⟩,⟨Z2072,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z2072,Z2072⟩,⟨Z2845,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2845,Z2845⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,37] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨(R u26 Z1520 26),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3065,(zp false [9,17,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z1009,(zp true [26,59] [16] 1 0 (by decide)),Z1009,Z1009⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3261,(zp false [17,24,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 2 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u88 Z1238 88),(zp true [7,26,31] [] 0 0 (by decide)),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1975,(zp true [35,55,59] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z341,(zb 51 1 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),Z341⟩,⟨Z1399,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u12 12) u76 76),Z1399,Z1399⟩,⟨Z2092,(zp false [9,17] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨(R u88 Z2875 88),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1576,(zp true [14,21,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.2.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3094,(zp false [9,27,57] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z1032 88),(zp true [31,62] [16] 1 0 (by decide)),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1778,(zp true [21,28,55] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u126 Z3291 126),(zp false [17,29,53] [] 0 0 (by decide)),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨Z177,(zb 31 3 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),Z177⟩,⟨Z1293,(zp true [7,35,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2023,(zp true [41,55,59] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u126 Z2774 126),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u16 Z371 16),(zb 55 2 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1431,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u76 76),Z1431,Z1431⟩,⟨Z2169,(zp false [17,27] [46] 0 1 (by decide)),Z2169,Z2169⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,17,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,28] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1607 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [9,51,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z1100,(zp true [41,47] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1850,(zp true [26,38,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3315,(zp false [17,39,53] [] 0 0 (by decide)),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 6 0 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u88 Z1136 88),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1882,(zp true [31,35,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2652,(zp false [3,29,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z244 u70 70),(zb 38 4 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨(R u26 Z1321 26),(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2058,(zp false [3,51] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 5 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1498,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u12 12) u76 76),Z1498,Z1498⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z982,(zp true [21,55] [16] 1 0 (by decide)),Z982,Z982⟩,⟨Z1652,(zp true [14,55,62] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨(R u126 (R Z3209 u110 110) 126),(zp false [17,20,39] [] 0 0 (by decide)),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 1 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1193 87),(zp true [7,19,35] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1939,(zp true [31,55,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2677,(zp false [3,51,63] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R Z325 u23 23),(zb 47 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R Z325 u23 23)⟩,⟨Z1386,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76),Z1386,Z1386⟩,⟨Z2079,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨Z2852,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,55] [32] 0 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3074,(zp false [9,20,53] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z1018,(zp true [28,47] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1743,(zp true [19,37,55] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3269,(zp false [17,27,29] [] 0 0 (by decide)),Z3269,Z3269⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 1 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u88 Z1242 88),(zp true [7,28,55] [] 0 0 (by decide)),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(zp true [37,47,59] [] 0 0 (by decide)),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2731,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z346 87),(zb 53 0 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨Z1411,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),Z1411,Z1411⟩,⟨Z2096,(zp false [9,29] [40] 1 0 (by decide)),Z2096,Z2096⟩,⟨(R u88 Z2879 88),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z776,(R (R (zp true [11,37] [16] 1 0 (by decide)) u12 12) u76 76),Z776,Z776⟩,⟨Z1584,(zp true [14,26,31] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(zp false [27,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3098,(zp false [9,29,39] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z1039,(zp true [35,38] [32] 0 1 (by decide)),Z1039,Z1039⟩,⟨Z1782,(zp true [21,37,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3295,(zp false [17,30,39] [] 0 0 (by decide)),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z186,(zb 33 1 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),Z186⟩,⟨(R Z1304 u90 90),(zp true [7,38,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2038,(zp true [47,55,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u126 Z2778 126),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u88 Z398 88),(m.conC 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u88 Z398 88)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2178,(zp false [17,30] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2946,(zp false [6,20,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u26 Z900 26),(zp true [14,35] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u87 Z1613 87),(zp true [14,31,59] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [30,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1104,(zp true [47,59] [32] 0 1 (by decide)),Z1104,Z1104⟩,⟨Z1859,(zp true [28,31,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3320,(zp false [17,51,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1115,(zp true [55,62] [32] 0 1 (by decide)),Z1115,Z1115⟩,⟨Z1867,(zp true [28,41,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z192 u76 76),(zb 35 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R Z192 u76 76)⟩,⟨(R u26 Z1310 26),(zp true [7,47,62] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2047,(zp false [3,17] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2795,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 59 3 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R Z2203 u110 110),(zp false [17,51] [46] 0 1 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z2984 126),(zp false [6,27,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [14,59] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1621,(zp true [14,35,59] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [39,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 Z3188 126),(zp false [17,18,39] [] 0 0 (by decide)),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u12 12) u76 76),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1887,(zp true [31,37,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2663,(zp false [3,30,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R Z269 u14 14),(zb 41 3 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨(R u26 Z1326 26),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2063,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z618,(R (R (zp true [7,11] [32] 0 1 (by decide)) u12 12) u76 76),(zp false [30,53,63] [] 0 0 (by decide)),Z618⟩,⟨Z1510,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u12 12) u76 76),Z1510,Z1510⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z993,(zp true [21,62] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1664,(zp true [19,31,37] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3234,(zp false [17,20,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 0 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u88 (R u87 Z1231 87) 88),(zp true [7,19,62] [] 0 0 (by decide)),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1962,(zp true [35,38,47] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z331,(zb 47 5 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z331⟩,⟨Z1391,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u12 12) u76 76),Z1391,Z1391⟩,⟨Z2084,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨(R Z2866 u24 24),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R (zp true [11,21] [16] 0 0 (by decide)) u12 12) u76 76),(zp false [51,53,63] [] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u126 Z1554 126),(zp true [14,19,55] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3083,(zp false [9,24,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z1025,(zp true [31,37] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1768,(zp true [19,47,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2522,(zp false [3,17,24] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3274,(zp false [17,27,54] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z160,(zb 29 0 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z160⟩,⟨(R u88 Z1247 88),(zp true [7,31,55] [] 0 0 (by decide)),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2006,(zp true [38,41,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2756 u62 62),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z357,(zb 54 2 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z357⟩,⟨(R u26 Z1417 26),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2101,(zp false [17,18] [40] 1 0 (by decide)),Z2101,Z2101⟩,⟨(R u88 Z2884 88),(zp false [6,9,53] [] 0 0 (by decide)),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),(R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 (R (R Z798 u12 12) u14 14) 16),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨Z1599,(zp true [14,28,37] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.1.2.1.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3103,(zp false [9,30,53] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨Z1067,(zp true [35,62] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R u126 Z3303 126),(zp false [17,30,63] [] 0 0 (by decide)),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 4 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u88 Z1123 88),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1874,(zp true [28,55,59] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2639,(zp false [3,27,51] [] 0 0 (by decide)),Z2639,Z2639⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 1 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u26 Z1314 26),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2051,(zp false [3,24] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2811 u23 23),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z459,(m.conC 7 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z459⟩,⟨Z1471,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u76 76),Z1471,Z1471⟩,⟨bk43.2.1.1.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2999,(zp false [6,29,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),(zp true [19,47] [16] 1 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u16 Z1631 16),(zp true [14,38,47] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2454 16),(zp false [53,57] [40] 1 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u126 Z3195 126),(zp false [17,18,57] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 15 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u88 (R u87 Z1181 87) 88),(zp true [7,14,37] [] 0 0 (by decide)),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨bk45.1.1.2.2.1,(zp true [31,41,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2670,(zp false [3,39,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R Z273 u14 14),(zb 42 4 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1360,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),Z1360,Z1360⟩,⟨Z2067,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨Z2841,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,31] [16] 1 0 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u12 12) u76 76),Z1516,Z1516⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3047,(zp false [9,17,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z1003,(zp true [26,47] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1678,(zp true [19,31,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3246,(zp false [17,24,33] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 5 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u88 (R u87 Z1235 87) 88),(zp true [7,21,37] [] 0 0 (by decide)),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z1969,(zp true [35,47,55] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z335,(zb 48 4 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z335⟩,⟨Z1395,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u12 12) u76 76),Z1395,Z1395⟩,⟨Z2089,(zp false [6,20] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2871,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [11,26] [16] 1 0 (by decide)) u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1572,(zp true [14,21,28] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.2.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3091,(zp false [9,27,30] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z1029,(zp true [31,55] [32] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1772,(zp true [21,26,37] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3284,(zp false [17,29,33] [] 0 0 (by decide)),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(m.conC 5 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),(R Z165 u12 12)⟩,⟨(R u26 Z1260 26),(zp true [7,35,38] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2018,(zp true [38,55,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u126 Z2768 126),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u16 Z364 16),(zb 54 5 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨(R u26 Z1424 26),(R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2893,(zp false [6,17,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,59] [32] 0 1 (by decide)) u12 12) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1604,(zp true [14,28,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk109.1.2.1.1.2,(zp false [27,63] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.1.2.2.2,(zp false [9,33,63] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z1083 87),(zp true [37,55] [32] 0 1 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,(zp true [26,31,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3307,(zp false [17,33,54] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 5 2 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1130,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u12 12) u76 76),Z1130,Z1130⟩,⟨Z1878,(zp true [31,35,38] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2648,(zp false [3,27,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u26 Z1318 26),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2055,(zp false [3,33] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2818,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zb 62 2 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),(R (R Z509 u76 76) u90 90)⟩,⟨Z1489,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),Z1489,Z1489⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [6,51,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z970,(zp true [21,28] [16] 1 0 (by decide)),Z970,Z970⟩,⟨(R u16 Z1641 16),(zp true [14,47,59] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2482 u110 110),(zp false [57,63] [46] 0 1 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u126 (R Z3205 u110 110) 126),(zp false [17,20,29] [] 0 0 (by decide)),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 4 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u87 Z1188 87),(zp true [7,14,59] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2674,(zp false [3,39,63] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z321 u23 23),(zb 44 4 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨Z1371,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76),Z1371,Z1371⟩,⟨Z2076,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z2846,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2846,Z2846⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,47] [16] 1 0 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1521,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u76 76),Z1521,Z1521⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3067,(zp false [9,18,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z1011 u24 24),(zp true [26,59] [32] 0 1 (by decide)),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.1,(zp false [3,9,24] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3262,(zp false [17,24,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 25 3 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u88 Z1239 88),(zp true [7,28,31] [] 0 0 (by decide)),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1981,(zp true [37,38,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zb 51 2 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨Z1407,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),Z1407,Z1407⟩,⟨Z2093,(zp false [9,18] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨(R u88 Z2876 88),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1578,(zp true [14,21,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.2.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3095,(zp false [9,27,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z1033 88),(zp true [31,62] [32] 0 0 (by decide)),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1779,(zp true [21,35,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R u126 Z3292 126),(zp false [17,29,54] [] 0 0 (by decide)),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨Z179,(zb 31 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z179⟩,⟨Z1296,(zp true [7,37,38] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2025,(zp true [41,55,62] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u126 Z2775 126),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u88 Z385 88),(zb 55 3 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),(R u88 Z385 88)⟩,⟨Z1444,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76),Z1444,Z1444⟩,⟨Z2175,(zp false [17,29] [40] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,17,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,28] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1608,(zp true [14,31,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk45.2.2.1.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [9,51,63] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z1101,(zp true [41,55] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1853,(zp true [28,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,20,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3317,(zp false [17,39,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 6 1 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1139,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u12 12) u76 76),Z1139,Z1139⟩,⟨Z1883,(zp true [31,37,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2653,(zp false [3,29,53] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z250,(zb 39 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z250⟩,⟨(R u26 Z1322 26),(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2059,(zp false [3,63] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2827,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 63 1 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1499,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),Z1499,Z1499⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,39] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,17,18] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z986,(zp true [21,55] [32] 0 1 (by decide)),Z986,Z986⟩,⟨(R u88 Z1653 88),(zp true [14,59,62] [] 0 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R Z2486 u80 80),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u126 (R Z3210 u110 110) 126),(zp false [17,20,51] [] 0 0 (by decide)),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 2 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1200 87),(zp true [7,19,38] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1943,(zp true [31,59,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2678,(zp false [3,53,57] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R Z326 u23 23),(zb 47 2 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),(R Z326 u23 23)⟩,⟨Z1387,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),Z1387,Z1387⟩,⟨Z2080,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨Z2857,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2857,Z2857⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [7,59] [16] 1 0 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1547,(zp true [14,19,28] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3075,(zp false [9,20,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u88 Z1020 88),(zp true [28,55] [32] 0 1 (by decide)),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1745,(zp true [19,37,62] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,9,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3270,(zp false [17,27,30] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 2 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1243 88),(zp true [7,31,35] [] 0 0 (by decide)),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(zp true [37,47,62] [] 0 0 (by decide)),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2734,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z348,(zb 53 2 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z348⟩,⟨Z1412,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u76 76),Z1412,Z1412⟩,⟨Z2097,(zp false [9,30] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨Z2880,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,(zp true [14,26,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.1,(zp false [27,33] [40] 1 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3099,(zp false [9,29,51] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z1042,(zp true [35,41] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1784,(zp true [21,38,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3296,(zp false [17,30,51] [] 0 0 (by decide)),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(zb 33 2 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R Z188 u76 76)⟩,⟨(R Z1305 u90 90),(zp true [7,38,55] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2041,(zp true [47,59,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u126 Z2780 126),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 59 0 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1461 u90 90),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2196,(zp false [17,30] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨(R u26 Z2962 26),(zp false [6,20,29] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z906,(zp true [14,37] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R u87 Z1615 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [33,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1105,(zp true [47,62] [32] 0 1 (by decide)),Z1105,Z1105⟩,⟨Z1862,(zp true [28,31,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.1,(zp false [3,24,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3321,(zp false [17,51,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 3 0 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Z1117 u24 24),(zp true [59,62] [16] 1 0 (by decide)),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,(zp true [28,47,55] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2626,(zp false [3,27,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z193 u76 76),(zb 35 2 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R Z193 u76 76)⟩,⟨(R u26 Z1311 26),(zp true [7,55,59] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2048,(zp false [3,17] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2801,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2801,Z2801⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 59 4 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1466,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u12 12) u76 76),Z1466,Z1466⟩,⟨(R Z2204 u110 110),(zp false [17,53] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2986,(zp false [6,27,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z934 u90 90),(zp true [14,62] [16] 1 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,(zp true [14,35,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [39,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3189 126),(zp false [17,18,51] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 14 2 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),Z35⟩,⟨(R u88 (R u87 Z1178 87) 88),(zp true [7,14,19] [] 0 0 (by decide)),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1888,(zp true [31,38,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2664,(zp false [3,30,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z270,(zb 41 4 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z270⟩,⟨(R u26 Z1327 26),(R (R (zp true [11,19,21] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2064,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14] [32] 0 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1513,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),Z1513,Z1513⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z997,(zp true [26,28] [16] 1 0 (by decide)),Z997,Z997⟩,⟨(R u88 Z1666 88),(zp true [19,31,38] [] 0 0 (by decide)),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3235,(zp false [17,24,27] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 20 1 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1232 87) 88),(zp true [7,21,26] [] 0 0 (by decide)),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1964,(zp true [35,38,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 48 0 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨Z1392,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u12 12) u76 76),Z1392,Z1392⟩,⟨Z2085,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z2085,Z2085⟩,⟨Z2867,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (zp true [11,21] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [51,57,63] [] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 (R u78 Z1555 78) 126),(zp true [14,19,59] [] 0 0 (by decide)),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk107.2.1.2.1.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3085,(zp false [9,24,57] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z1026 88),(zp true [31,47] [16] 1 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1769,(zp true [19,55,59] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3281,(zp false [17,27,57] [] 0 0 (by decide)),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(zb 29 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R Z162 u12 12)⟩,⟨(R u88 Z1253 88),(zp true [7,31,59] [] 0 0 (by decide)),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2012,(zp true [38,47,55] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2757,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z358 16),(zb 54 3 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1418,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,18] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u88 Z2885 88),(zp false [6,17,20] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,55] [16] 1 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u87 Z1600 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.2.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3104,(zp false [9,30,57] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨(R Z1068 u23 23),(zp true [37,38] [32] 0 1 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R u126 Z3304 126),(zp false [17,33,39] [] 0 0 (by decide)),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 5 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u88 Z1125 88),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1875,(zp true [28,55,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2645,(zp false [3,27,53] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 3 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1315 26),(R (R (zp true [11,14,21] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2052,(zp false [3,27] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R Z2812 u23 23),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u26 Z469 26),(zb 62 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R u26 Z469 26)⟩,⟨Z1472,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u12 12) u76 76),Z1472,Z1472⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z960,(zp true [19,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1632,(zp true [14,38,55] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R u16 Z2455 16),(zp false [53,57] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 Z3197 126),(zp false [17,18,63] [] 0 0 (by decide)),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u88 (R u87 Z1182 87) 88),(zp true [7,14,38] [] 0 0 (by decide)),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨bk109.1.1.2.1.1,(zp true [31,41,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2671,(zp false [3,39,53] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z300,(zb 44 0 (by decide)),(zp false [24,33,53] [] 0 0 (by decide)),Z300⟩,⟨Z1361,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u76 76),Z1361,Z1361⟩,⟨Z2068,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z2068,Z2068⟩,⟨Z2842,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,31] [32] 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),Z1517,Z1517⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3052,(zp false [9,17,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z1004,(zp true [26,55] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3258,(zp false [17,24,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 21 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u88 (R u87 Z1236 87) 88),(zp true [7,21,38] [] 0 0 (by decide)),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z1970,(zp true [35,47,59] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 48 5 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨Z1397,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u12 12) u76 76),Z1397,Z1397⟩,⟨Z2090,(zp false [6,29] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨Z2872,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,26] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1573,(zp true [14,21,31] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.2.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3092,(zp false [9,27,39] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z1030,(zp true [31,55] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨Z1774,(zp true [21,26,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R Z3286 u62 62),(zp false [17,29,39] [] 0 0 (by decide)),(R Z3286 u62 62),(R Z3286 u62 62)⟩⟩⟩,⟨⟨⟨Z173,(zb 31 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z173⟩,⟨Z1280,(zp true [7,35,47] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2020,(zp true [41,47,59] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u126 Z2769 126),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z366,(zb 55 0 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z366⟩,⟨(R u26 Z1426 26),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,24] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk49.2.2.2.1.1,(zp false [6,17,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,62] [16] 1 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1605,(zp true [14,31,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk109.2.1.2.1.1,(zp false [27,63] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [9,39,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z1093,(zp true [37,59] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1837,(zp true [26,31,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2575,(zp false [3,20,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3309,(zp false [17,33,63] [] 0 0 (by decide)),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 5 4 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u88 Z1132 88),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1879,(zp true [31,35,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2650,(zp false [3,29,33] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 2 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1319 26),(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2056,(zp false [3,39] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2821,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z512,(zb 62 3 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z512⟩,⟨Z1493,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u76 76),Z1493,Z1493⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z979 87),(zp true [21,28] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u16 Z1644 16),(zp true [14,47,62] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨(R u126 (R Z3207 u110 110) 126),(zp false [17,20,30] [] 0 0 (by decide)),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 5 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1189 87),(zp true [7,14,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk109.1.1.2.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2675,(zp false [3,51,54] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R Z323 u23 23),(m.conC 4 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨Z1383,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u76 76),Z1383,Z1383⟩,⟨Z2077,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨Z2848,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2848,Z2848⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,47] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1524 26),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),(zp false [20,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,(zp false [9,18,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R Z1015 u24 24),(zp true [26,62] [16] 1 0 (by decide)),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1731,(zp true [19,37,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.1.1,(zp false [3,9,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3263,(zp false [17,24,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 25 4 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u88 Z1240 88),(zp true [7,28,37] [] 0 0 (by decide)),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1990 u110 110),(zp true [37,38,55] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z343 87),(zb 51 4 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨Z1408,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),Z1408,Z1408⟩,⟨Z2094,(zp false [9,20] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2877,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1579,(zp true [14,21,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.1.2.1,(zp false [27,29] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3096,(zp false [9,29,30] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z1034 88),(zp true [31,62] [32] 0 1 (by decide)),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1780,(zp true [21,35,55] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u126 Z3293 126),(zp false [17,29,57] [] 0 0 (by decide)),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z180,(m.conC 11 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z180⟩,⟨(R Z1301 u90 90),(zp true [7,37,47] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,(zp true [41,59,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2776,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨Z386,(m.conC 9 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z386⟩,⟨Z1446,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u76 76),Z1446,Z1446⟩,⟨Z2176,(zp false [17,29] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z883,(zp true [14,31] [16] 1 0 (by decide)),Z883,Z883⟩,⟨(R u87 Z1609 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.2.1.2.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1102,(zp true [47,55] [16] 1 0 (by decide)),Z1102,Z1102⟩,⟨Z1856,(zp true [28,31,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,24,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3318,(zp false [17,39,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 6 2 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1146 u70 70),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1884,(zp true [31,37,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2654,(zp false [3,29,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z251,(zb 39 2 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z251⟩,⟨(R u26 Z1323 26),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2060,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 63 3 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1500,(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),Z1500,Z1500⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z989,(zp true [21,59] [16] 1 0 (by decide)),Z989,Z989⟩,⟨(R u88 Z1656 88),(zp true [19,28,31] [] 0 0 (by decide)),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3211,(zp false [17,20,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 4 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u88 (R u87 Z1228 87) 88),(zp true [7,19,47] [] 0 0 (by decide)),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1955,(zp true [35,37,38] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2679,(zp false [3,53,63] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z328,(zb 47 3 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),Z328⟩,⟨Z1388,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u12 12) u76 76),Z1388,Z1388⟩,⟨Z2081,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z2081,Z2081⟩,⟨Z2861,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2861,Z2861⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u76 76),(zp false [39,53,63] [] 0 0 (by decide)),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1548 78),(zp true [14,19,31] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,27] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3077,(zp false [9,24,27] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u88 Z1021 88),(zp true [28,59] [16] 1 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1754,(zp true [19,38,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3271,(zp false [17,27,39] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 4 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1244 88),(zp true [7,31,37] [] 0 0 (by decide)),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(zp true [37,55,59] [] 0 0 (by decide)),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2737,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z2737,Z2737⟩⟩,⟨⟨Z353,(zb 53 4 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z353⟩,⟨Z1413,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u12 12) u76 76),Z1413,Z1413⟩,⟨Z2098,(zp false [9,33] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨(R u88 Z2881 88),(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1588,(zp true [14,26,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.1.2.1,(zp false [27,39] [40] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3100,(zp false [9,29,53] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨(R Z1063 u23 23),(zp true [35,47] [32] 0 1 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,38,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3298,(zp false [17,30,53] [] 0 0 (by decide)),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(zb 33 4 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1306,(zp true [7,38,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2043,(zp true [55,59,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2783,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z406,(zb 59 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z406⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2197,(zp false [17,33] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨(R u126 Z2973 126),(zp false [6,20,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [14,41] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1616 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [33,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1112,(zp true [55,59] [16] 1 0 (by decide)),Z1112,Z1112⟩,⟨Z1863,(zp true [28,31,55] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.2.1,(zp false [3,24,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3322,(zp false [17,51,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
