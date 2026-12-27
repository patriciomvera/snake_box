import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 8707709969688055742500) (lf 57349)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 1008916274136809500) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856929871) (lf 9298113889528636407886) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11476787339) (lf 3285391) (lf 7010609518202224869418) (lf 11476787339)) (node (lf 64325524299797) (lf 1134986279256490000) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038938879508502) (lf 9371873817837565493278) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 1153037514493132842) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 139651063988248) (lf 8781505966376422457404) (lf 12013723795)) (node (lf 12819325103) (lf 95661135872024) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 837765192095285294) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558077) (lf 9445579717244617195528) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 86864908501020) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1135009369000722486) (lf 7449944167) (lf 7449944167)) (node (lf 17248952545) (lf 7674647256766074994708) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 9445804912619148918820) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 711647907975233552) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858316945) (lf 1080980466318344220) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192058031) (lf 9372081019704308629600) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863553039) (lf 3473789) (lf 9003074050948594499626) (lf 43433863553039)) (node (lf 94902964506261946789871642) (lf 9298086833846011674640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777753) (lf 1008901980485435432) (lf 1777753) (lf 1777753)) (node (lf 64329148440629) (lf 1071972722408276028) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 2080579607) (lf 116553869975580) (lf 9003074060844199149628) (lf 2080579607)) (node (lf 1548465) (lf 123151745187864) (lf 1548465) (lf 1548465)) (node (lf 8657838161) (lf 8265060175009817395246) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527037) (lf 8707628892800135020558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035923583015338118) (lf 139648916504628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 112155286634524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040680) (lf 1135039055815114806) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293455) (lf 9445669795834234535956) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 8781451911086266007590) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 711647909451644944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353681) (lf 1134993975837786142) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 792723699941113892) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 878297594512916496) (lf 9002857881465015205936) (lf 113810124955787)) (node (lf 7010609527555859234970) (lf 112155286536216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 1080966172666970152) (lf 680011) (lf 680011)) (node (lf 2023667) (lf 7010501413119470108680) (lf 2023667) (lf 2023667))) (node (node (lf 12550660251) (lf 107212987334686) (lf 9445804936808404729936) (lf 12550660251)) (node (lf 125907840344261) (lf 954865381221548056) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 9372026949020989390894) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 6493992585651732906004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 90068884532267569981440010) (lf 918841538850160698) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513101) (lf 1135002771930857500) (lf 15906513101) (lf 15906513101)) (node (lf 7449960491) (lf 9371900854828492554298) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 6494019616045590200356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 8781695105466144456742) (lf 79790579942186610048679940)) (node (lf 131953275027600) (lf 1134986279256391696) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762089264516544363790356) (lf 7527109338470707314718) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084153425) (lf 1004399485067329574) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3288473609) (lf 13086654488) (lf 8560136024794692288562) (lf 3288473609)) (node (lf 8389107741) (lf 1008893184392282136) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 1080977167783411752) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 6936741458422261956616) (lf 2056315) (lf 2056315))) (node (node (lf 2080612377) (lf 10939187240) (lf 2080612377) (lf 2080612377)) (node (lf 8486430125394151096454) (lf 1008919572671741976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 1080976068271767604) (lf 7315693637) (lf 7315693637)) (node (lf 1729453183732678752) (lf 6936741465019331723284) (lf 1729453183732678752) (lf 1729453183732678752))) (node (node (lf 7315365937) (lf 954875282128011340) (lf 7315365937) (lf 7315365937)) (node (lf 131405532684431) (lf 116553870131228) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 9371954905720602493000) (lf 8389501005) (lf 8389501005)) (node (lf 3457327) (lf 8560081973902582349860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 8707718976887310499876) (lf 1204357)) (node (lf 61026049777679) (lf 711647907975200784) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 927853678659469340) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856700463) (lf 9371954909019137376334) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758505099) (lf 3457393) (lf 8707709972986590625834) (lf 13758505099)) (node (lf 11363716799950764670996) (lf 1143993478645465104) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023641) (lf 9371900839435329765406) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 950367285326413872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29139004497941) (lf 13086556188) (lf 8707746011679214305340) (lf 29139004497941)) (node (lf 17114325167) (lf 927837185984806936) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1144009971319881774) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658288700) (lf 8781695088973470040072) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414891845003001860) (lf 1135014320159031342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7969930299079227113608) (lf 918821190502694940) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 954875276826345526) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8560136008302017871892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 6936741474914936373286) (lf 4630683653)) (node (lf 105015105904783) (lf 79168461307920) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353743) (lf 1135030259721961500) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1004393985495842824) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 7010564485504485965872) (lf 81604190059559036492267526)) (node (lf 94905178115550791936065562) (lf 9298167898639304491024) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288969) (lf 3624304680) (lf 6510288969) (lf 6510288969)) (node (lf 112434676543674628493180980) (lf 1153055659186454644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546503) (lf 123156241842204) (lf 8781532989073698357310) (lf 10671546503)) (node (lf 140750240579760) (lf 102258474139672) (lf 140750240579760) (lf 140750240579760)) (node (lf 1153045214564942040) (lf 8265069182209072152622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445872513900345131196) (lf 7231970431693979353102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 113262784528438) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458500) (lf 131948911853596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13282160193960214593576) (lf 8855337977568157040698) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408153) (lf 9445831925420820168724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 26941189333009) (lf 7526983229984559317008) (lf 26941189333009) (lf 26941189333009)) (node (lf 8855446076609906933904) (lf 86865042898974) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 70926084202601) (lf 950357388916310052) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6420178585566483398790) (lf 918841536031588368) (lf 8707718983484380266544) (lf 6420178585566483398790)) (node (lf 9224218816401005428890) (lf 131948911755288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 927851479636181032) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 8781388844198808289288) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093878293) (lf 900827138461597726) (lf 4093878293) (lf 4093878293)) (node (lf 8412670172896167502018) (lf 1144016568389681176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 900822184887795764) (lf 1990891) (lf 1990891)) (node (lf 140204578889967) (lf 7674584206371291693076) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1053944579064422562) (lf 1080966176089964602) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906611405) (lf 109955995041820) (lf 15906611405) (lf 15906611405)) (node (lf 15906726059) (lf 7600977402648716738632) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 7231889378995314442276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499205) (lf 3195235) (lf 7010555475006696325162) (lf 110510650499205)) (node (lf 133053390676130) (lf 6862972500923845558288) (lf 133053390676130) (lf 133053390676130)) (node (lf 134704470204565) (lf 9297996769550045495326) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991998988336) (lf 950356289807319082) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956873) (lf 107214866432024) (lf 9445579740334361378866) (lf 9731956873)) (node (lf 34638576148527) (lf 95660598951960) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1135023662652096552) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 7010555456314998652936) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509813785) (lf 123156241842216) (lf 6509813785) (lf 6509813785)) (node (lf 44535120437257) (lf 1008922871206674456) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1135020364117164084) (lf 6778560549) (lf 6778560549)) (node (lf 17249067249) (lf 9002776801278559600660) (lf 17249067249) (lf 17249067249))) (node (node (lf 1433647) (lf 1144026468625399884) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 139646432886812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 8855365009061525962828) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375413) (lf 9445525689442251440164) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 9002947946860493013028) (lf 1204359)) (node (lf 105015240155307) (lf 79168461275152) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843385361) (lf 1135019264605519900) (lf 62127843385361) (lf 62127843385361)) (node (lf 110620845065368920025317422) (lf 8855446078252865290324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112159850840196) (lf 3252619) (lf 7674701312056231444522) (lf 112159850840196)) (node (lf 11437512784544503578662) (lf 7822320286348798918672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 9298239963929923944478) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 1098994319367241776) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 13086654492) (lf 8707800054874742849596) (lf 83418980840616371454885892)) (node (lf 140200551866527) (lf 1135002771930857496) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 8264979110216524578862) (lf 1040479) (lf 1040479)) (node (lf 141304224768237) (lf 6493992582353198022670) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125355399856260) (lf 107214866432052) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 1080950779503951900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 1080977167783411766) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 9445579723841686962196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 6936768496512700645414) (lf 11074084997)) (node (lf 131404458746023) (lf 927820693310242832) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178579145) (lf 1144052852273938460) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407143362735) (lf 1044951121154342920) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113809185431691) (lf 3506559) (lf 9002812845468741419056) (lf 113809185431691)) (node (lf 103916399648923) (lf 9372080975723843518480) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 131948911951912) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 6567707497755597504520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972893705) (lf 131954482479132) (lf 9445669818923978719294) (lf 5972893705)) (node (lf 1663171) (lf 116553870131224) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 8265096203806836424750) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 8781496933888400261134) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727112241161) (lf 123158389325878) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 95661135872028) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 8265060181606887161914) (lf 16175145189) (lf 16175145189)) (node (lf 3375389) (lf 6936723459416915230756) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8781496947082539794470) (lf 13355835527)) (node (lf 7583703081) (lf 9371657637358869921808) (lf 7583703081) (lf 7583703081)) (node (lf 679955) (lf 1008893184392462366) (lf 679955) (lf 679955)) (node (lf 70926084202545) (lf 1004406082002976804) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7600842271574514024582) (lf 13086457880) (lf 7674728336952530599984) (lf 7600842271574514024582)) (node (lf 33539064504349) (lf 783713199668314136) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810635) (lf 1135017065582231592) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 6494001586253917896712) (lf 17248985321) (lf 17248985321))) (node (node (lf 4228112399) (lf 1008913529518686238) (lf 4228112399) (lf 4228112399)) (node (lf 8412670172895966150788) (lf 1135017065582231576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1135009369000722484) (lf 1990819) (lf 1990819)) (node (lf 9445881521099197104318) (lf 9002749779680795328532) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288686629) (lf 1144021520219095098) (lf 3288686629) (lf 3288686629)) (node (lf 61028197523471) (lf 123151745187868) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250155) (lf 8265069196502723313736) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 8781415881189735350308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109960357789828) (lf 3228009) (lf 8707655929791062081578) (lf 109960357789828)) (node (lf 33538661834789) (lf 8264925050528321617936) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 9371846796239801221150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 1004406082405629994) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 116559171977240) (lf 9445588747533616136242) (lf 11879456905)) (node (lf 69823216705583) (lf 109955994943512) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321693) (lf 1135039055815114792) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 6936777487219280986120) (lf 17114816755) (lf 17114816755))) (node (node (lf 6509797393) (lf 138551552344104) (lf 6509797393) (lf 6509797393)) (node (lf 99135754527527676485877828) (lf 1080987063388209176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1144030862041055284) (lf 15638241445) (lf 15638241445)) (node (lf 17249067249) (lf 7010555462912068419604) (lf 17249067249) (lf 17249067249))) (node (node (lf 61026184060971) (lf 1008922875703066708) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 954865381221548060) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 9371900864724097204300) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522869) (lf 7674647265562168016932) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 9445777891021384646692) (lf 1335435)) (node (lf 97318524477583) (lf 1008885487810838544) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298454544) (lf 1080977167783411740) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090831) (lf 9372026969911710318676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1171471) (lf 3375485) (lf 9445615764733333897258) (lf 1171471)) (node (lf 34638710399027) (lf 9371846788543219826704) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 95661135872040) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 1062952873400885308) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 107214866432028) (lf 8781695117560772362300) (lf 116558232961156)) (node (lf 17248542909) (lf 109955995041816) (lf 17248542909) (lf 17248542909)) (node (lf 2089183) (lf 9298059828740921819182) (lf 2089183) (lf 2089183)) (node (lf 141304224719085) (lf 6936723447322287325198) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811084653856798556166) (lf 123156241842228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 3489988636) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 1144030862041055286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 9002866873271107174420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3342673) (lf 8781442903887011250214) (lf 1613957)) (node (lf 8781505959783715651750) (lf 1134986279256293392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 900806791724859422) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 950356288330924052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96217938927759) (lf 107212047581200) (lf 7674692308155511570480) (lf 96217938927759)) (node (lf 105015911211163) (lf 3489890328) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777865) (lf 109955995058216) (lf 1777865) (lf 1777865)) (node (lf 139104664461525) (lf 6272631650169745866760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 139651063988252) (lf 9445795919713545322558) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 139646432886808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8855446057362144362542) (lf 1925349) (lf 1925349)) (node (lf 115457138711704186634747998) (lf 8781713106670514438158) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727649128457) (lf 139648916504630) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 927837185984806940) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110461640) (lf 8855364999165921312826) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522845) (lf 8707610890496253411364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3539291) (lf 9002866883166711824422) (lf 22541666230281)) (node (lf 11879702673) (lf 918813493921382416) (lf 11879702673) (lf 11879702673)) (node (lf 1728659) (lf 918821190502891550) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1062972118612672548) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 13086556184) (lf 9003074054247129382960) (lf 44531361898505)) (node (lf 68723570860061) (lf 900806791724777496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826971) (lf 1080976068271767592) (lf 1826971) (lf 1826971)) (node (lf 2007257) (lf 8560036922513145774088) (lf 2007257) (lf 2007257))) (node (node (lf 999903581552459926) (lf 1144021518340046878) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 1080976068271767576) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 1080973869248479284) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841393) (lf 9002758786880050085908) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 7315218469) (lf 1080973874818842696) (lf 7315218469) (lf 7315218469)) (node (lf 100949364644900102929432590) (lf 102258474139676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 9298113886230101524552) (lf 8389501035) (lf 8389501035)) (node (lf 3375405) (lf 6936768495413189017636) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171595) (lf 3195245) (lf 6936777505910978658346) (lf 1171595)) (node (lf 64324987412517) (lf 900799095143563280) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 9371864810638310735902) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 1044951123436044330) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 131952334995480) (lf 9445795913116475555890) (lf 3422724115)) (node (lf 69823216672799) (lf 131948911853592) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 837765192095268910) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 8560136001704948105224) (lf 16846250171) (lf 16846250171))) (node (node (lf 352291) (lf 878304193596047406) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1144046255204073496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1135039055815114804) (lf 16443547845) (lf 16443547845)) (node (lf 2105597) (lf 9002803822876323872788) (lf 2105597) (lf 2105597))) (node (node (lf 34637904994319) (lf 1080987066810892384) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 1144016568389681180) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416012) (lf 9372026965513663807564) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506487) (lf 7010609514903689986084) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 8781496945983028166692) (lf 77978150488493595035746308)) (node (lf 61027123585067) (lf 1144046259834699888) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750395977) (lf 1080973869248479260) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897103) (lf 9371900865823608832078) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13624270987) (lf 3342703) (lf 7231970447087142141994) (lf 13624270987)) (node (lf 64324987297813) (lf 1008885487811084304) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 8265096195010743402526) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 1153044111562899498) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013756563) (lf 89620801110044) (lf 9445588753031174275132) (lf 12013756563)) (node (lf 12819325087) (lf 837765192095219736) (lf 12819325087) (lf 12819325087)) (node (lf 16980386013) (lf 954858784151748654) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 7231979435594699227144) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 86865042718748) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1008916274136809526) (lf 7047274535) (lf 7047274535)) (node (lf 2105585) (lf 9002812830075578630164) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 9445831934216913190948) (lf 2483101701)) (node (lf 105015105904807) (lf 79167521783824) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085573321) (lf 1135023662652096540) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 9372081028500401651824) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789794827) (lf 3506557) (lf 9445795908718429044778) (lf 43432789794827)) (node (lf 94905178124558541550665770) (lf 9371873810140984098832) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288981) (lf 1080959575597105192) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 1153037515701092412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691192343) (lf 116559171977244) (lf 9445795918614033694780) (lf 3691192343)) (node (lf 2105533) (lf 131948911951896) (lf 2105533) (lf 2105533)) (node (lf 106390194929471084095537232) (lf 8855355985369596788782) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104664395965) (lf 6936768483318561112078) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 126455045701766) (lf 102265520603190) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 113254932480028) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 7600959380553625829434) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326223) (lf 8781713109969049321492) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 9002812839971183280166) (lf 2617319431)) (node (lf 3288719401) (lf 711647909585862672) (lf 3288719401) (lf 3288719401)) (node (lf 8855446076609906966728) (lf 1144001175226744862) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946281) (lf 950356289404665892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 89619861766160) (lf 9445579739234849751088) (lf 96217938911367)) (node (lf 9224227824150620029098) (lf 113254932381720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007699) (lf 1135009369000722472) (lf 1007699) (lf 1007699)) (node (lf 2089207) (lf 7674584199774221926408) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 89620801306654) (lf 9445804952201567518828) (lf 12550627475)) (node (lf 125908377215173) (lf 1008908577555300376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 9372080992216517935150) (lf 1990887) (lf 1990887)) (node (lf 141304358985967) (lf 6567779561946705330196) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 129205167055019) (lf 954870335869190202) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629957) (lf 1144009971319816220) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 8855446063959214129210) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 6567806592340562624548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 8781713119864653971494) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 1143993478645350416) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 7822257243650597011486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084153393) (lf 950362886608748582) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5435957257) (lf 10939187224) (lf 8707709977384637136946) (lf 5435957257)) (node (lf 16980091067) (lf 1080950779503951896) (lf 16980091067) (lf 16980091067)) (node (lf 1663131) (lf 1144027563506122792) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 7010528434717234380808) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080612369) (lf 102265520603176) (lf 2080612369) (lf 2080612369)) (node (lf 1646665) (lf 1080977167783411736) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1135019264605519924) (lf 7315693605) (lf 7315693605)) (node (lf 17249067261) (lf 7010528441314304147476) (lf 17249067261) (lf 17249067261))) (node (node (lf 7315365925) (lf 954875284275494988) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092566125297862) (lf 123151745204252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630988) (lf 9372026963314640552008) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178801) (lf 8707655926492527198244) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9445588739837034741796) (lf 1335429)) (node (lf 61027123585039) (lf 79167521751056) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843418129) (lf 954875276826345500) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438324303) (lf 9298239990318203011150) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758505093) (lf 3482023) (lf 8781496949281563050026) (lf 13758505093)) (node (lf 34638307680295) (lf 8264979093723850162192) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 8855446048566051340318) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 1044957720908464176) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46731190542357) (lf 95668450738204) (lf 8781532987974186729532) (lf 46731190542357)) (node (lf 17114325151) (lf 954858784151683096) (lf 17114325151) (lf 17114325151)) (node (lf 1135030266232471756) (lf 7379535394676855488558) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 114852675792889672121417788) (lf 7010429358823966933006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11074289796) (lf 1144021519413788718) (lf 11074289796) (lf 11074289796)) (node (lf 8560226109437932765320) (lf 927828389891653660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1008918473160097846) (lf 16577798375) (lf 16577798375)) (node (lf 3252619) (lf 8707709960891962720276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 7010528451209908797478) (lf 4630814725)) (node (lf 131404458746027) (lf 837748699420655632) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709085573265) (lf 1144037459110920220) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485231) (lf 950352988990685192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 8560090987698906873904) (lf 81605370723237347941498886)) (node (lf 105016045559987) (lf 9371954874934276915216) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 112155286732840) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101521842143284) (lf 1153055659991761012) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 86871553228934) (lf 123158389325852) (lf 8560226103384309628990) (lf 86871553228934)) (node (lf 565315) (lf 109955995058200) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 8855364992568851546158) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345000124) (lf 7674692289463813898254) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 116559171977270) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386436) (lf 138546786926620) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145191) (lf 9298059835337991585850) (lf 16175145191) (lf 16175145191)) (node (lf 3473689) (lf 6272640672762163413028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 7674692302657953431590) (lf 11208302727)) (node (lf 62125695688745) (lf 8264852992934283558928) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609772716176) (lf 837756396002246686) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 846766895469658148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 8781505959779352690736) (lf 7600842263877932630150)) (node (lf 9224227823600260169882) (lf 138546786828312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 954873077803057192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 9002749773083725561864) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478164998020038606868) (lf 918841536971112478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7822338331541218279556) (lf 954873077803057176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 918836583665713204) (lf 1925315) (lf 1925315)) (node (lf 140204578824383) (lf 8560027921910960783380) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1053937981793255562) (lf 1080971125435793466) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854109071898132676) (lf 112155286732828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 8265060189303468556360) (lf 16846282987) (lf 16846282987)) (node (lf 3211559) (lf 7674611236765148987428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79174032212100) (lf 3309923) (lf 7231916403891613597738) (lf 79174032212100)) (node (lf 133052920774802) (lf 7379481334988652527632) (lf 133052920774802) (lf 133052920774802)) (node (lf 9003002018649834406084) (lf 7822320294045380313118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1004399485335765034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456911) (lf 109964249595928) (lf 7674701316454277955634) (lf 11879456911)) (node (lf 34638576148511) (lf 3489988632) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1080987063388209192) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 8560081958509419560968) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509813777) (lf 123158389325864) (lf 6509813777) (lf 6509813777)) (node (lf 48933166948361) (lf 1080980466318344216) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 1144027563506122804) (lf 15906709733) (lf 15906709733)) (node (lf 17249067233) (lf 9445498659048394145812) (lf 17249067233) (lf 17249067233))) (node (node (lf 26941189349415) (lf 954876383787122766) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 900822184887795740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 8265096220299510841420) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391797) (lf 6936777502612443775012) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 9445669804630327558180) (lf 1335431)) (node (lf 97318524510351) (lf 837748699420622864) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 1144026463994478620) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332567638062) (lf 9298167936022699835476) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13691388042) (lf 3449251) (lf 8707718980185845383210) (lf 13691388042)) (node (lf 11437512784544503578646) (lf 8265042144118633463824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 9372026940224896368670) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 1153037515030003762) (lf 16577896691) (lf 16577896691))) (node (node (lf 10000416900) (lf 10939187228) (lf 8781587031169715273788) (lf 10000416900)) (node (lf 1144019321196232862) (lf 1144009971319816216) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 778271) (lf 9297996778346138517550) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 6936714440123032567822) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 125355399856260) (lf 109962102112308) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1134993975837704220) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1008922871206674486) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 8560145015501272629268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 7010555472807673069606) (lf 13221568645)) (node (lf 131403384938639) (lf 954842291477118992) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 783713199668396062) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773255855) (lf 1044957718224109576) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87420906365063) (lf 3539327) (lf 9445534703238575964208) (lf 87420906365063)) (node (lf 103916399583387) (lf 86863432089624) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777877) (lf 138546787024936) (lf 1777877) (lf 1777877)) (node (lf 16980549861) (lf 6936642379230459625480) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573011789929414664) (lf 138549404860444) (lf 9003056047545201262654) (lf 10330573011789929414664)) (node (lf 1613893) (lf 123151745204248) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 8855392014166615818286) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 9445579720543152078862) (lf 2089087) (lf 2089087))) (node (node (lf 26940786647049) (lf 131954482479158) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 837765192095219740) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388489) (lf 9298077849736501100602) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440925) (lf 7010510435711887654948) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 9002857875967457067046) (lf 11208417415)) (node (lf 7583703057) (lf 783705503087001616) (lf 7583703057) (lf 7583703057)) (node (lf 1745107) (lf 1080950779504132126) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1044951123033391140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 89620801110040) (lf 9445615768031868780592) (lf 1187857)) (node (lf 68723570860085) (lf 86864908501016) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056413) (lf 1144024264971190312) (lf 2056413) (lf 2056413)) (node (lf 2105589) (lf 6936723444023752441864) (lf 2105589) (lf 2105589))) (node (node (lf 86441664369572064459407374) (lf 1080971123556745246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 1144024264971190296) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 1144016568389681204) (lf 1597603) (lf 1597603)) (node (lf 9445881518900173848766) (lf 9445471637450629873684) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4094042155) (lf 918844288233209928) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929465414) (lf 131948911951900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 8855365006862502707272) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 9002776810074652622884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109960827576454) (lf 3260777) (lf 8781442906086034505770) (lf 109960827576454)) (node (lf 33538661834773) (lf 9297942718657935556624) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 7822338308443889827870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 950363986388828202) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940553) (lf 116561319460888) (lf 9002947954557074407474) (lf 14026940553)) (node (lf 69823216705567) (lf 113254932480024) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1144046255204073512) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 9002812823478508863496) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509764625) (lf 95668450787374) (lf 6509764625) (lf 6509764625)) (node (lf 99135164195684672269221896) (lf 1135030259721961496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 1080987063388209204) (lf 16443613413) (lf 16443613413)) (node (lf 17249067233) (lf 7674638249566820237332) (lf 17249067233) (lf 17249067233))) (node (node (lf 34637904994343) (lf 1008922877850550356) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1008908577555300380) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 8855446073854818779212) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359031) (lf 8707664933691781955620) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 8781713118765142343716) (lf 1597579)) (node (lf 131403519221927) (lf 1080943082922508304) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858317001) (lf 1135020364117164060) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090799) (lf 9372081013107238862932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43431850270727) (lf 3391869) (lf 9002947950159027896362) (lf 43431850270727)) (node (lf 34638710399019) (lf 9371864802941729341456) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 837765192095219752) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 1062965523153518652) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558232961156) (lf 109964249595932) (lf 9003056046445689634876) (lf 116558232961156)) (node (lf 1564849) (lf 112155286732824) (lf 1564849) (lf 1564849)) (node (lf 1826975) (lf 9371846805035894243374) (lf 1826975) (lf 1826975)) (node (lf 141304224653533) (lf 8707610878401625505806) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120685952352403462) (lf 123158389325876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 3624206364) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1080987063388209206) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 9445588731040941719572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 9445525690541763067942) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 1143993478645252112) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 918821190502776862) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762365821102) (lf 1004393987374891044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124972175) (lf 89619861569552) (lf 8560136023695180660784) (lf 113810124972175)) (node (lf 138001528610987) (lf 3624108056) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 123151745204264) (lf 761931) (lf 761931)) (node (lf 1135041812513980628) (lf 6493992579054663139336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959676955) (lf 783715955963707422) (lf 9445804926912800079934) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 900822184887795736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9298167915131978907694) (lf 1990885) (lf 1990885)) (node (lf 115457138711704186634616894) (lf 9445795893325266255886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1400875) (lf 139651063988278) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 954858784151683100) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 8265096210403906191418) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 8781397866791225835556) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 9445588740936546369574) (lf 40133852274697)) (node (lf 16174686383) (lf 954842291477217296) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 954849988058726430) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 1153037514090479652) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3288473615) (lf 95668450738200) (lf 9445795912016963928112) (lf 3288473615)) (node (lf 4094074909) (lf 918821190502694936) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1135019264605519912) (lf 1728715) (lf 1728715)) (node (lf 2105577) (lf 8781397851398063046664) (lf 2105577) (lf 2105577))) (node (node (lf 999903581552459918) (lf 95668450738216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503843527) (lf 1135019264605519896) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 1135017065582231604) (lf 7852597349) (lf 7852597349)) (node (lf 70927023841377) (lf 9445480644649884631060) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7315365931) (lf 1135017070347386952) (lf 7315365931) (lf 7315365931)) (node (lf 100949364644899552838074382) (lf 109955995058204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 9371900862525073948744) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440941) (lf 7010555471708161441828) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1269899) (lf 3309933) (lf 7010564482205951082538) (lf 1269899)) (node (lf 64324987412501) (lf 927820693310439440) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 7822347315643144585246) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 1062965521945559082) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 131954482479128) (lf 9445831941913494585394) (lf 10134659219)) (node (lf 69823216607263) (lf 138546786926616) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241755165) (lf 900815587817979950) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501134010) (lf 8707709954294892953608) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1351843) (lf 900827139535339566) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 1144052852273938456) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1144046255204073524) (lf 16443547813) (lf 16443547813)) (node (lf 141304224686305) (lf 9445525680646158417940) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 61026184060943) (lf 1135030262339436640) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523123217) (lf 918844280247222300) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598604) (lf 9372081008709192351820) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522871) (lf 7231970443788607258660) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1106053) (lf 3506491) (lf 9002857874867945439268) (lf 1106053)) (node (lf 61026049810447) (lf 1144052856904466556) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 1135017065582231580) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 8855446074954330406990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476885643) (lf 3375473) (lf 7674692304856976687146) (lf 11476885643)) (node (lf 11363464594523139899412) (lf 1080943082922754064) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827033) (lf 8855392005370522796062) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014928) (lf 950362887279837232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 107212987154460) (lf 7674728343549600366652) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 900815587817930776) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1008901980485500974) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419804) (lf 9445588724443871952904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3557105701) (lf 1080971124630487086) (lf 3557105701) (lf 3557105701)) (node (lf 128107668906121) (lf 837756396002066460) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 1080973869248479286) (lf 7449927751) (lf 7449927751)) (node (lf 2105569) (lf 9445534687845413175316) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 6494019617145101828134) (lf 4630585349)) (node (lf 96218744414351) (lf 783705503086903312) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595529) (lf 1144030862041055260) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735727) (lf 950349690455752712) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789794823) (lf 3539325) (lf 9445831937515448074282) (lf 43432789794823)) (node (lf 94905178124558541550665754) (lf 8265096187314162008080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 1135002771930857512) (lf 5973385289) (lf 5973385289)) (node (lf 64328208916533) (lf 1153044112770859068) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 3691241495) (lf 116553870237724) (lf 9445804925813288452156) (lf 3691241495)) (node (lf 17248526513) (lf 138546787024920) (lf 17248526513) (lf 17248526513)) (node (lf 9445746397716005191888) (lf 9298077843139431333934) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 139104127525053) (lf 6936777490517815869454) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1035923583015338118) (lf 109964249595958) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 116553870016540) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 7822320309438543102010) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293461) (lf 9445795896623801139220) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 9445534697741017825318) (lf 2617368583)) (node (lf 3288719377) (lf 6862900443329807499280) (lf 3288719377) (lf 3288719377)) (node (lf 8265082710607389065360) (lf 783713200071098398) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 70926084202605) (lf 792723700746420260) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 113810124955783) (lf 837759150552727568) (lf 7674701315354766327856) (lf 113810124955783)) (node (lf 9224227824150620029082) (lf 116553869918232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 1144016568389681192) (lf 1007691) (lf 1007691)) (node (lf 2023655) (lf 8560027915313891016712) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 107212987351070) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 1080966172666970136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 102258474139700) (lf 1892547) (lf 1892547)) (node (lf 141304358985919) (lf 6936714443421567451156) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 129205167022219) (lf 1008908582051905594) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832738501) (lf 3624304668) (lf 14832738501) (lf 14832738501)) (node (lf 16846266603) (lf 9298167921729048674362) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 6936741473815424745508) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 6567833617236861780010) (lf 79791760605864921497911300)) (node (lf 133603213598867) (lf 783705503489703952) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726246480931749908) (lf 8264979101420431556638) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1004406082137194534) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 13086670872) (lf 8781496953679609561138) (lf 44533509398537)) (node (lf 16912982202) (lf 1134993975837704216) (lf 16912982202) (lf 16912982202)) (node (lf 2056347) (lf 1008922871206674472) (lf 2056347) (lf 2056347)) (node (lf 8389615675) (lf 8707628889501600137224) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509813789) (lf 107214866432040) (lf 6509813789) (lf 6509813789)) (node (lf 40136939708425) (lf 1135020364117164056) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1008919572671742004) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002337) (lf 8707628896098669903892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351139265865973802) (lf 1080976073842098252) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8191291231262545068174) (lf 131948911968284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 9372081006510169096264) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 8781442902787499622436) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9445615761434799013924) (lf 1597573)) (node (lf 91277957943850287122169894) (lf 783705503086870544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 1008918473160097820) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 9372026966613175435342) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9664807044) (lf 3277173) (lf 9002857878166480322602) (lf 9664807044)) (node (lf 65425170161703) (lf 9297996761853464100880) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728711) (lf 9298167906335885885470) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 1062965522348212272) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46732801155093) (lf 107214061027356) (lf 9445615774628938547260) (lf 46732801155093)) (node (lf 105015911243935) (lf 1008901980485435416) (lf 105015911243935) (lf 105015911243935)) (node (lf 794719) (lf 7527109347266800336942) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 6125057700878335901710) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15302172834) (lf 10939187252) (lf 15302172834) (lf 15302172834)) (node (lf 8560262138234951729288) (lf 954849988058529820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1080976068271767606) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 8781496937186935144468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3539277) (lf 9445498668943998795814) (lf 1122437)) (node (lf 131403384971407) (lf 900799095143366672) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178595473) (lf 1135039055815114780) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 1004399483054063624) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 3441023) (lf 8707664940288851722288) (lf 87420906365067)) (node (lf 105016045559979) (lf 9298239956233342550032) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 116553870114856) (lf 5973286937) (lf 5973286937)) (node (lf 16980549875) (lf 6936615357632695353352) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910025) (lf 131948911812636) (lf 8707800055974254477374) (lf 1677910025)) (node (lf 1614019) (lf 112155286749208) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 9298086850338686091310) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445872513899808129212) (lf 8560136005003482988558) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786663433) (lf 116561319460918) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802504266) (lf 139646432772124) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404873) (lf 9371846811632964010042) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490073) (lf 6494001601647080685604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 8560136018197622521894) (lf 13355786375)) (node (lf 62125695688721) (lf 8855148803294062952464) (lf 62125695688721) (lf 62125695688721)) (node (lf 696403) (lf 918821190502875166) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 950362886474530852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842271574581174410) (lf 1008913528579162128) (lf 9002866888664269963312) (lf 7600842271574581174410)) (node (lf 1548349) (lf 139646432673816) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1008916274136809512) (lf 1827037) (lf 1827037)) (node (lf 2023669) (lf 9445471630853560107016) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1008916274136809496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1008908577555300404) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106334) (lf 8707601874500905631764) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1053944578863022218) (lf 1135009371618508858) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 113254932578332) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8855355999663247949896) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 8560054952304818077732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900799099506311300) (lf 3178857) (lf 7674638261661448142890) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 7527055287578597376016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 8855337962174994251806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 950357389318963242) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14026940559) (lf 112163272884248) (lf 8560145031993947045938) (lf 14026940559)) (node (lf 69823216705591) (lf 3624206360) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 1135030259721961512) (lf 6510321741) (lf 6510321741)) (node (lf 16980599019) (lf 8707655911099364409352) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946361873) (lf 131952334995496) (lf 1946361873) (lf 1946361873)) (node (lf 57729259970569) (lf 1135023662652096536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1008922871206674484) (lf 16443580645) (lf 16443580645)) (node (lf 2105599) (lf 6567833605142233874452) (lf 2105599) (lf 2105599))) (node (node (lf 34637904994347) (lf 1008919579315667022) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 918836583665713180) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 8855392030659290234956) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424565) (lf 7010564478907416199204) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 8707908128071660404772) (lf 1597575)) (node (lf 131403519221931) (lf 918813493921251344) (lf 131403519221931) (lf 131403519221931)) (node (lf 101553901283135817486237712) (lf 954876376337989660) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110621361578709332299202606) (lf 9371954912317672259668) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13691338884) (lf 3187075) (lf 8781505956480817807402) (lf 13691338884)) (node (lf 11437512784544503480342) (lf 8855337954478412857360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023647) (lf 9372080983420424912926) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 1153044112099770418) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 13086670876) (lf 9445669817824467091516) (lf 116558232961156)) (node (lf 1564861) (lf 3624304664) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 7822320302841473335342) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 8707601871202370748430) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368103) (lf 113260637044788) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1144001175226662940) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1080980466318344246) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 8707718968091217477652) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3457359) (lf 8560081975002093977638) (lf 1220741)) (node (lf 131404458745999) (lf 1008885487810871312) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 86864908582942) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 950352989393338382) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 96216999387271) (lf 3277185) (lf 7010609521500759752752) (lf 96216999387271)) (node (lf 138001394393259) (lf 2684583960) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272265) (lf 139646432870440) (lf 15101272265) (lf 15101272265)) (node (lf 16980549845) (lf 9002677715489687502856) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 138551552344092) (lf 9445777905315035807806) (lf 1269787)) (node (lf 46734412161093) (lf 131948911968280) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 9298113871936450363438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023792239) (lf 8707800029585975410702) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 57727649128485) (lf 138549404860470) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 900815587817930780) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 7822347331036307374138) (lf 15638241481) (lf 15638241481)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 9445579733737291612198) (lf 13356032135)) (node (lf 62125695639569) (lf 79168327188496) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728707) (lf 1134993975837884446) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 1044957720103157796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973577) (lf 107212987154456) (lf 9002947953457562779696) (lf 1140973577)) (node (lf 4094124061) (lf 86865042718744) (lf 4094124061) (lf 4094124061)) (node (lf 1810587) (lf 954875276826345512) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 7010510420318724866056) (lf 16443580633) (lf 16443580633))) (node (node (lf 105014031999119) (lf 1134996726899245086) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302198343) (lf 954875276826345496) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 927851479636181044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 6567788569145960087572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7315267627) (lf 927851487487967304) (lf 7315267627) (lf 7315267627)) (node (lf 100948774286038799349235726) (lf 138546787024924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 9371873840927309676616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 9445498667844487168036) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960827576452) (lf 3309929) (lf 9002803834970951778346) (lf 109960827576452)) (node (lf 64325524299827) (lf 9371729694952907980816) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 8855355976573503766558) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 950367284923760682) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 123156241842200) (lf 9445669812326908952626) (lf 14027202705)) (node (lf 34638307647519) (lf 116553870016536) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369941) (lf 1144052852273938472) (lf 8389369941) (lf 8389369941)) (node (lf 17114816699) (lf 7231970428395444469768) (lf 17114816699) (lf 17114816699))) (node (node (lf 303139) (lf 95668450803758) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 1144037459110920216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1135030259721961524) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 8707655917696434176020) (lf 17249050865) (lf 17249050865))) (node (node (lf 26941189316623) (lf 1135023667417153620) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 1080966172666970140) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399416036) (lf 9298167931624653324364) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408183) (lf 9002812838871671652388) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 9003074047650059616292) (lf 1335443)) (node (lf 105015240155279) (lf 1134986279256260624) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085573325) (lf 1144027563506122780) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 9298240000213807661152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603766799) (lf 3416479) (lf 9445669807928862441514) (lf 25840603766799)) (node (lf 33539064487979) (lf 8265069165716397735952) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 900815587817930792) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 1062952873400983612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14228299908) (lf 112163272884252) (lf 9445777904215524180028) (lf 14228299908)) (node (lf 2105535) (lf 113254932578328) (lf 2105535) (lf 2105535)) (node (lf 1843297) (lf 7600977388355065577518) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 6494019603950962294798) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95668720124038) (lf 131952334995508) (lf 95668720124038) (lf 95668720124038)) (node (lf 15772278987) (lf 102258474024988) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 1135030259721961526) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211535) (lf 9002893894868871446548) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 6936777503711955402790) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 711647908646338576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085524113) (lf 1008893184392364062) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762097385646) (lf 950352990869733412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198713999) (lf 107212047613968) (lf 8707709976285125509168) (lf 113811198713999)) (node (lf 102816351084699) (lf 102258473926680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 139646432886824) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 6567779555349635563528) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 878297595452440606) (lf 8781713136357328388164) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 918836583665713176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 9371954891426951331886) (lf 1876163) (lf 1876163)) (node (lf 115457138711704186097745982) (lf 6125057704176870785044) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3959808043) (lf 900822190994817082) (lf 3959808043) (lf 3959808043)) (node (lf 14027432133) (lf 1008901980485435420) (lf 14027432133) (lf 14027432133)) (node (lf 7449976939) (lf 8855392020763685584954) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 9002758795676143108132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 8560226090190170095654) (lf 40134926016521)) (node (lf 132503030849681) (lf 1008885487810969616) (lf 132503030849681) (lf 132503030849681)) (node (lf 64327135043605) (lf 1008893184392478750) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186161) (lf 1153044111160246308) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5435957263) (lf 107214061027352) (lf 9445831940813982957616) (lf 5435957263)) (node (lf 8389107765) (lf 927828389891653656) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1144026463994478632) (lf 2056403) (lf 2056403)) (node (lf 1908953) (lf 9445480638052814864392) (lf 1908953) (lf 1908953))) (node (node (lf 999903581552427150) (lf 10939170856) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893165191) (lf 1144026463994478616) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 1144024264971190324) (lf 7047258181) (lf 7047258181)) (node (lf 70927023743073) (lf 6494019607249497178132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 4094042149) (lf 1144024269602144328) (lf 4094042149) (lf 4094042149)) (node (lf 131405666967695) (lf 112155286749212) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 8855446071655795523656) (lf 8389533805) (lf 8389533805)) (node (lf 3457325) (lf 7231916400593078714404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1400971) (lf 3162479) (lf 8707664936990316838954) (lf 1400971)) (node (lf 33538661720085) (lf 1008885487811067920) (lf 33538661720085) (lf 33538661720085)) (node (lf 581655) (lf 8265069173412979130398) (lf 581655) (lf 581655)) (node (lf 141303419347121) (lf 1062972119015325738) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403094675) (lf 138551552344088) (lf 7674701321951836094524) (lf 10403094675)) (node (lf 11732696719070832541742) (lf 139646432772120) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 8389369885) (lf 954858784151732270) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8781496930589865377800) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 918841538044854318) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 86864103194652) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1144052852273938484) (lf 15369543845) (lf 15369543845)) (node (lf 17249050865) (lf 6936777493816350752788) (lf 17249050865) (lf 17249050865))) (node (node (lf 34637770743847) (lf 1135030264486920288) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192783) (lf 927851479636181020) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399366860) (lf 8265096221399022469198) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359035) (lf 7674692301558441803812) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1138821) (lf 3522875) (lf 9445579732637779984420) (lf 1138821)) (node (lf 61027123585063) (lf 79166716444688) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 1144024264971190300) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 9298167932724164952142) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624500363) (lf 3408241) (lf 8560136020396645777450) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 1134986279256506384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777863) (lf 9298113863140357341214) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 1004406082808283184) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 10939072540) (lf 8560172059089269456956) (lf 1220629)) (node (lf 12819226783) (lf 918829986595848216) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1135002771930923054) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658419772) (lf 8560226073697495678984) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3557072901) (lf 1135002774548742190) (lf 3557072901) (lf 3557072901)) (node (lf 8560262142083443769540) (lf 900806791724777500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1135017065582231606) (lf 7449927719) (lf 7449927719)) (node (lf 17248952545) (lf 7010609506107596963860) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 6567806593440074252326) (lf 2483200005)) (node (lf 131403384971431) (lf 79168327090192) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858284177) (lf 1080987063388209180) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191861423) (lf 1004392885984198664) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863667727) (lf 3359103) (lf 6936777509209513541680) (lf 43433863667727)) (node (lf 94905178124558541550600218) (lf 8855446040869469945872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1144009971319816232) (lf 5973385241) (lf 5973385241)) (node (lf 13724936101522781798452) (lf 1153051255569743955) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546515) (lf 116561319460892) (lf 9445831947411052724284) (lf 10671546515)) (node (lf 2105521) (lf 139646432870424) (lf 2105521) (lf 2105521)) (node (lf 1013431976714764496) (lf 9371864819434403758126) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9445872513900345131228) (lf 7010609502809062080526) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663461) (lf 112163272884278) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 123151745089564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960348811304) (lf 8265042167208377647162) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375385) (lf 9445804903823055896596) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 7010609516003201613862) (lf 9597689991)) (node (lf 7583703087) (lf 7379409277394614468624) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966672) (lf 8264925058224903012382) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1004399484933111844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113811198828687) (lf 900827137522073616) (lf 8560145030894435418160) (lf 113811198828687)) (node (lf 9224227824150619963546) (lf 123151744991256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 918844280247222312) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987))) (node (node (lf 837756402512576650) (lf 878304192522305566) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 1135009369000722456) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 123151745204276) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 7010501419716539875348) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 837765199679471754) (lf 1008913531397734458) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906480325) (lf 102258474123292) (lf 15906480325) (lf 15906480325)) (node (lf 15906726091) (lf 9371954898024021098554) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 7010528450110397169700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 6936768498711723900970) (lf 79791760605869319544422404)) (node (lf 102266595197074) (lf 783705503623921680) (lf 102266595197074) (lf 102266595197074)) (node (lf 134705007206549) (lf 8855274911780210950174) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926083956785) (lf 1044957720237375526) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5436219409) (lf 102265520603160) (lf 9002857882564526833714) (lf 5436219409)) (node (lf 1564735) (lf 1144001175226662936) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1080980466318344232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833403) (lf 6936768480020026228744) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579601) (lf 113262784528424) (lf 2080579601) (lf 2080579601)) (node (lf 57729796874309) (lf 1144027563506122776) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1080977167783411764) (lf 7852564517) (lf 7852564517)) (node (lf 17249067261) (lf 8781415872393642328084) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351139265865973796) (lf 1135019269370642508) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 8781650092566125297806) (lf 138546787041308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 8265069198701746569292) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309873) (lf 9002803831672416895012) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8560226089090658467876) (lf 1138823)) (node (lf 97318524510375) (lf 79168327057424) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750363153) (lf 1080976068271767580) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 9372081009808703979598) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112159850840196) (lf 3309941) (lf 9445579735936314867754) (lf 112159850840196)) (node (lf 11437260579116744491030) (lf 7600959357463881646096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 9371954882630858309662) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1062972119417978928) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 10939170844) (lf 8560226102284798001212) (lf 46732801187861)) (node (lf 140200551866543) (lf 1080959575597105176) (lf 140200551866543) (lf 140200551866543)) (node (lf 778319) (lf 7822257252446690033710) (lf 778319) (lf 778319)) (node (lf 114852675792886373586534460) (lf 6272631653468280750094) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125355399856260) (lf 102265520603188) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769480) (lf 1008893184392282140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1135019264605519926) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 6567833615037838524454) (lf 10000343173)) (node (lf 105015105872015) (lf 918813493921284112) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556937) (lf 1144046255204073500) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1004406080123928584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 3473791) (lf 8781451916583824146480) (lf 96216999387275)) (node (lf 103916399648939) (lf 9372026932528314974224) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 123151745187880) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 6051198663690790535176) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677893641) (lf 131952334995484) (lf 8781587032269226901566) (lf 1677893641)) (node (lf 1630403) (lf 113254932594712) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9371873826633658515502) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 8707709957593427836942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727649128487) (lf 123156241842230) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504260) (lf 95661001654300) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15638257865) (lf 7822338323837052616762) (lf 15638257865) (lf 15638257865)) (node (lf 3522841) (lf 6567788577942053109796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707709970787567370278) (lf 11208351879)) (node (lf 3288670225) (lf 9297870661063897497616) (lf 3288670225) (lf 3288670225)) (node (lf 942163) (lf 927828389891833886) (lf 942163) (lf 942163)) (node (lf 70926084202577) (lf 846766896274964516) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7600842271574581174406) (lf 10938974232) (lf 9445588746434104508464) (lf 7600842271574581174406)) (node (lf 4094124085) (lf 86864103194648) (lf 4094124085) (lf 4094124085)) (node (lf 1810643) (lf 1080973869248479272) (lf 1810643) (lf 1810643)) (node (lf 2023657) (lf 6272640657369000624136) (lf 2023657) (lf 2023657))) (node (node (lf 2080563215) (lf 1008895937332641822) (lf 2080563215) (lf 2080563215)) (node (lf 8412670170696942895236) (lf 1080973869248479256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1080966172666970164) (lf 1990851) (lf 1990851)) (node (lf 9445881521099733975230) (lf 8781388850795878055956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8633913991695749628042) (lf 1135014320964337722) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806735) (lf 116553870114844) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 9371864833728054919240) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 8707628904894762926116) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900799099506311300) (lf 3211625) (lf 8560081977201117233194) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 7600842263873569800208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 9298059819944828796958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 950362886877184042) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559503) (lf 113262784528408) (lf 8707718984583891894322) (lf 114910844559503)) (node (lf 34638576082975) (lf 102258474024984) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 1144037459110920232) (lf 8389402717) (lf 8389402717)) (node (lf 16980598971) (lf 9445525674049088651272) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509797401) (lf 131954482479144) (lf 6509797401) (lf 6509797401)) (node (lf 57729796874249) (lf 1144030862041055256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1080980466318344244) (lf 15638241477) (lf 15638241477)) (node (lf 141304358904033) (lf 6936768486617095995412) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 26941189349391) (lf 1135020368882270286) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 927843783054671900) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 9298113888429124780108) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506485) (lf 7231925407792333471780) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 8781695104366632828964) (lf 1204363)) (node (lf 105015240155303) (lf 954842291477086224) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298487312) (lf 1008919572671741980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735787) (lf 9298239993616737894484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13691388036) (lf 3219847) (lf 9445588743135569625130) (lf 13691388036)) (node (lf 1531963) (lf 9298059812248247402512) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 95661001654312) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 950373883201585212) (lf 16443662515) (lf 16443662515))) (node (node (lf 14228299922) (lf 102265520603164) (lf 8707908141265799938108) (lf 14228299922)) (node (lf 12819341489) (lf 102258474123288) (lf 12819341489) (lf 12819341489)) (node (lf 1827023) (lf 8855337970971087274030) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 6272640660667535507470) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30239724216359) (lf 113262784528436) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295691) (lf 95660598951964) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 1135023662652096566) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 8781505944386189901844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3244369) (lf 8707655927592038826022) (lf 1351813)) (node (lf 7010555477762724118670) (lf 1080943082922541072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 86865042800670) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 950352989795991572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113809185431687) (lf 89619861536784) (lf 7231970450385677025328) (lf 113809185431687)) (node (lf 105015911276715) (lf 95660598853656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843417) (lf 102258474139688) (lf 1843417) (lf 1843417)) (node (lf 16443547861) (lf 6125057697579801018376) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 139648916504604) (lf 8781713133058793504830) (lf 2080612379)) (node (lf 55530505183301) (lf 138546787041304) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 9371900848231422787630) (lf 1892581) (lf 1892581)) (node (lf 70927023726655) (lf 8781587005880947834894) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57727112224777) (lf 138551552344118) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980293) (lf 918829986595848220) (lf 13758980293) (lf 13758980293)) (node (lf 16175145161) (lf 8265069188806141919290) (lf 16175145161) (lf 16175145161)) (node (lf 3490077) (lf 8560036937906308562980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490139) (lf 8781505954281794551846) (lf 1122313)) (node (lf 11216124826914795094032) (lf 900799095143464976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1990867) (lf 1144001175226843166) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1062965521542905892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 10939072536) (lf 8707908134668730171440) (lf 26939175854089)) (node (lf 8389107771) (lf 837756396002066456) (lf 8389107771) (lf 8389107771)) (node (lf 2056415) (lf 1008918473160097832) (lf 2056415) (lf 2056415)) (node (lf 2007273) (lf 7674593206973476683784) (lf 2007273) (lf 2007273))) (node (node (lf 999886538786652302) (lf 1135014319085289502) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13893181639) (lf 1008918473160097816) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1008916274136809524) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473))) (node (node (lf 4093992997) (lf 954873085252239432) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644900102929465358) (lf 139646432870428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8855392028460266979400) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 6567833613938326896676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2885804043) (lf 3342697) (lf 9445525692740786323498) (lf 2885804043)) (node (lf 29140480991253) (lf 79168461504528) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 9298077834343338311710) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 950373881993625642) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248256136) (lf 123158389325848) (lf 9445777898717966041138) (lf 936845489248256136)) (node (lf 69823216672815) (lf 123151745089560) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820701) (lf 95661135921198) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 7674692286165279014920) (lf 16846315707) (lf 16846315707))) (node (node (lf 319523) (lf 107214061092910) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 1135039055815114776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 1144037459110920244) (lf 15906676901) (lf 15906676901)) (node (lf 17249050849) (lf 8781442893991406600212) (lf 17249050849) (lf 17249050849))) (node (node (lf 61026184060967) (lf 1144030866671910996) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 1135009369000722460) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 9371954907919625748556) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424567) (lf 9445534696641506197540) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 9445795905419894161444) (lf 1597587)) (node (lf 131404458762415) (lf 1143993478645219344) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178595533) (lf 1008922871206674460) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 9372026976508780085344) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43432789811215) (lf 3441021) (lf 8781713122063677227050) (lf 43432789811215)) (node (lf 34638576115755) (lf 8855364976076177129488) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 927837185984806952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 1062972120223285308) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 113262784528412) (lf 8781713131959281877052) (lf 1237015)) (node (lf 17248542897) (lf 116553870114840) (lf 17248542897) (lf 17248542897)) (node (lf 8657838173) (lf 7822338317239982850094) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527069) (lf 6936741461720796839950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 126455515504802) (lf 138549404860468) (lf 126455515504802) (lf 126455515504802)) (node (lf 13893197963) (lf 109955994943516) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 1144037459110920246) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244303) (lf 9002947938064399990804) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 7010564480006927826982) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 6420178585559972954128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178546321) (lf 1080950779504033822) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372022478413690945710) (lf 1004396186398179364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96217938911371) (lf 878288798419763216) (lf 8781496952580097933360) (lf 96217938911371)) (node (lf 138001260109995) (lf 109955994845208) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 1008908577555300392) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 6936714436824497684488) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 89620801290270) (lf 9445795929609149972560) (lf 10671579275)) (node (lf 117111747322053) (lf 927843783054671896) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 9298239972726016966702) (lf 1876131) (lf 1876131)) (node (lf 115457138711701987074490430) (lf 6272631656766815633428) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7181131819) (lf 900827140340645946) (lf 7181131819) (lf 7181131819)) (node (lf 14832771277) (lf 1080959575597105180) (lf 14832771277) (lf 14832771277)) (node (lf 7315742763) (lf 9298113878533520130106) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 9445480653445977653284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 9445669805729839185958) (lf 40134926082057)) (node (lf 16174686353) (lf 1080943082922639376) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 1134993975837900830) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 950352991003951142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 10939170840) (lf 7010609522600271380530) (lf 44533509398543)) (node (lf 68723570810909) (lf 954849988058529816) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728667) (lf 1008919572671741992) (lf 1728667) (lf 1728667)) (node (lf 1153056760913527000) (lf 6494019600652427411464) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8191210140077751713934) (lf 13086654504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 954876376337989656) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 1008918473160097844) (lf 7047258149) (lf 7047258149)) (node (lf 70926889525345) (lf 6567806583544469602324) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 7315267621) (lf 927853686511222860) (lf 7315267621) (lf 7315267621)) (node (lf 131405532717199) (lf 113254932594716) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194637) (lf 9298167929425630068808) (lf 7584194637) (lf 7584194637)) (node (lf 3506477) (lf 7674638258362913259556) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1663115) (lf 3244399) (lf 9002812842170206535722) (lf 1663115)) (node (lf 64325524299813) (lf 1080943082922737680) (lf 64325524299813) (lf 64325524299813)) (node (lf 974871) (lf 9298086841542593069086) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 1098994318964588586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 139648916504600) (lf 8707718990081450033212) (lf 12013707411)) (node (lf 11732696719070832476190) (lf 95661001654296) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 1008901980485484590) (lf 15101305045) (lf 15101305045)) (node (lf 70926889558125) (lf 9002857859474782650376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1400995) (lf 954870335063883822) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 783713199668314140) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1008908577555300406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050849) (lf 7010564470111323176980) (lf 17249050849) (lf 17249050849))) (node (node (lf 25841409253391) (lf 1144037463741677664) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 954873077803057180) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 8855392031758801862734) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8560136017098110894116) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11be229846e88d7114c23551d188a64742444c88b11114a3628485ef0e4d4a2e2738727247e17bc1d052898d8a16ac36f5059a07e416413c8fb2a50f127c36f85b706c14a162848726a50714643b186c30e9d11be35a846ea2ab146c8aa5281832e40ca93fc77523fd49f6284872ca4f7015c1c75279832e0a5293bc42522ed1f8644587e0a4eb0e6427352738d621552938c7b710ce228a937c2d30e1149b61ee80cca4d714543c39254a4d304ec933c29324cb0a94931c7f524c322743ff525f889a0cd422f525d8dc647da3f9c8a90fe518ae315925a908f22a44238480a4b71b1c3648554a4b3145421d84b50a49495e4578835911620d292ac4410a55494e83d832103d642a28acc26322b1494628d831122a9493e2818528a417144417d920aa49b12a42068522a49702ec8b3524988ae139a923c58f0b714916375872aa48710b41f452418b6248fc2aa522d85c648b291fc5e50dda1c9a0c6c571031948ee28d923aa47b125424e923b86064552237c50708dd48e605e9166a373114c8dc52378a0210dc293523589ca1caa919c27f1fed48c614987f791261fda917c6c50d821552916c6ef0e5548ae28c830b0e9e13940ac52298de61bc42aa5227806a044c912c0170129488e22b86f10d39488610290be8eab146437a83110ea9487e05d83e4a43b114c282846ea437114c237446b867e11aa90cc56b0be9485e229846a90cb219c43252158b8619ac8e5407581fe099a039c073000a01d28edc5b123b5468e2c4856b2345484e315862f0aa948462b686baa41f0bac13482d304c6437a906c6170c3a1552905c6070e79482609f80ad02ad1fee40687faa40f17240e552059152229a901c5b70d19480637791ff8a1217bc39651fd860647ee0a0851b22aa0b14093826aa3f31b4c19451f78a221afc17c873aa3d714548f551f58b6e1a2a8f5c4b309fe47aa8f9c2e921e1477e28a91dea3e30d5c1c7489b913a226a8f7c89f23ce118a41fc83f0e12224c44f51ed84c60a1a8f5c7850a510dde1bb883d907a47a644e881ca3cf224c41f51e59136478e44e88aa8f5320f444e87a8a3c31bd436185190eda0c143a751df896e47528eec5890e99476e36185190b56155437986170e99476622986b70b5215528ebc6ad0d6615523dec8670f79475628187770a51474e3718708a3a3141419f846ca3430e7c8b145fd80fa089c2fe45a18b9e18da2adc55b0b41165e0be85972341467e362919ea39f0f2404a51cd806a02523d6c8670f59472e2b585f6a38f05fc8e3460f8e6e192430751c981d602323e6c7cd0e6e224443f860ea38f01f40e651c58e4215cc2fd517d80fa45f204bc5730e55024e0498007012d470e10c858f2321470657b8171156946fe511816f14b946f652f8a5d0ebe29828ddc5890c6d46e627f846ea36b02048da43b789ce45341db8094a31306048c451b783021a6c135481790b6205a8dac21303951efe3e487bea36702548d8c3b90792139a76bc1ab1dad46be5c08ab9235b05a45e851ab81fe46a601a81128f4b01f43d251a78656117419d51a5807a11a408d51a38cd616e28d0c0550345467e2cb849ea2d700f48b54871912221c28cec5c30be9466e0a2814300414616284872aa303152431b5149844a013c8c2488f8aee17d23d7c5d109cd064e0bd81928f23460412b4351865a0f1c1a8478f8656159422e833c878705ec8a443b587860ed427346a98f221eba088c6a902221e3c447419182f615dc0c851998f061a32398c7790e531ca42698730a32f0cb41a851958b1216e28c9c32b067a1aa440ac815111b22044465191809e06828c7c19d033e003c2a081cea31b05ec0c647c9912a1f228c5c17b0af606328c4c69704d51e263c487c88f171e2c3e64051865e01441f0859306c1461e2e285c709cd46063e488950fc51f5e44b87d6831f05ec1079187031e14dc29c9180a30f00140039185834215040e5467d8cfa17d22bec32d007e15f41a647a58b9207323c7c78f0f491f5644a87d4a30717242fb51818342003c0e548139122204a136c69704d945fe01b818aa2fb08440e3418b82f6062a8bdc17b007e15f40c75179806e02327a5c5d3010e07323c4c78910da16822fec5cf039517e62fc85390bf9033e0bc804503fe0662066c0cd001e033a774cee91e960a047ff4ee984fe0a0c7c44ed58086160c0cc4ecf9daa3b3c76f81f31dc53b567748ed503da3b42774c1fd03d63ba2765c5550c3e17da410c88b10413b1628a84b5087a149a75ac1af034e3b12757ceaf1d6a09dc7654eaf84f609e475751778a2e45928bac07d011945ce1bf8379093d45c62e78638a2df17440e5516d8df21bdc2aa4391827e00821c5c391090e0e2a8b5c32d08d215e41a845a98b9a172c27345a7913a20f2297c5a90a5e169a3d9c83f11261eca8b4c3950751459e28b83570732106c1f2516586ae0fa28b1c3570a2a108c1f251618dea1d42217c515085e1404292515f8dde1cba8aec6f50d3609b231ec5cf039d18ee31e85410c75456e3de88671161456609c82d1054917062e984e685870acc04281cc85830b0c27282c0846716042e08610834b08cc0d251578bd217c42aa5155828205628a9c26305254546091810d0265453e3258647222d453603d807f09cd452e2a68539229300ec0c9514781fe09aa8a2c035011d) (ReplayFast.packedGroup 6 0x4d6610d8638a1a7434c22e8f7a8c5318b43148554a6af15d41a6535586c2127a9a9c10f1f214d4622f92e3075d4d3e279916925c6117a9a6c82b11614d2e3728850a6931a8c08782df1f1d4d1e092925d268b1afc42588aca6870a949a0c80711494cfe03c808ca67b0d5c1f1533ba2ae4a8c3935339898a0eb299bc39510a14cd6360869ca66717bc21c868c869700e41a5533186aa490242fc4eb0946100c19a885e817f02fc0618020834b013c0d2532f8ec61ba4996c6c30e994cae35f92de90c720d4431532986ae111a993d205105e1b8c302873908f60f62992c5c30bed4c8e41a88af0e7d0dde19a84f306ee1182990c12302654c7e01c834ca63b144409186bf109e22c439c531b87a6495c39c5319893a056298bc42525f94c5627a810d0d46118a989c5d70d0d4c46188930ca61f0044089530d8dea1d3a3ddc8350f754c2e95184e6a613181c39e5307879600e41a75305806a0232981c4c50e7122a625788a8a60305040af52ff802e044a41ec83d08bd16a623e837287bf16a41ef83a0a5fb0d5c1f252fba5124be6951872aa5ef0d541ea52f580660d2a979c5730be94bc61cd84e6a5df01e404a52ed896e1e063c0852ca5d712dc91b4777896e1ddc29252e980720252973d25707a54b9619a8461074e4b8e414884090bf11842d3885f0a454aae2798335255611828f4c37123d20e9a970c12700414b7e371873aa5bb176c33452db8af20d3296cc39907c54b5e1ca83d4a5ab20f41b952d3908e20ea968c5950341000e0018534a59f15bc1a652cd8c860f4a965c4fd0dca0b6438452c980fa0252949c5cf0399490e374874ca4830e541e9520f898a1c2a8edc39907c9476630382f70e7d464e30283d2a31f1b8c905489191221a2a8a8c357070d45260388ed5805e00cc2364ecb809a127a75ac345242d22d62b985750dbe12641c348a989fe149244ec3f30bb60e9c1e9882f1045225e2d59240912b1abc8ec4893852e483a448c5c31d95222e2b2919291071afc94948818ed2476a307c5810c1d21f6253915090f3145c921487782fe463a433c17f229120360d68eb4838306c476a41a582fa06920ccc1770331066e0bb819a82f305e40e0433986560ce219dc32b06750cf6195833c87ab143c1ea4463889a118a22fc44d08bd119622684648a471434291473b8a221cea0a9c51302a51cf6288873c8e73144439c47418a221d021edc50f07b50f6628783d887a7143c1e943d78a1e0f5a0c4c1750311201e40688068fe320343f8485390ce214a427c867109d1ede43387b68f2b22443ca4857912e215a408c89710211f0644b87c090d7225c43c4829911620a23eec88b0fb9212e449884a8fdb224c3f6484d913a2132412c89d10491fae44e87ea90a322a442847fd91521ff2405c80b1105216e40588769073202c41c4819901620623d0c85b0f411e5e42d879690d3220445a48099102202242cc89510f91e6e44a879a8a6b21ac29a485790d214d2265c8590995215642a84ca90a7215c265485190a2132a426c8530995120642684809097212c240484f909e1202424c84909014936286924ca58f1a5c080826a88d712c4282846a8e7f144439f51dd8a32477291bc515246d49563bd925480eb060403a51d58a2a47523c7c0290f1d46d60bf91b4a32305f48c845fd82fe17f2136c18104d945be0bf916ea2c314648b0515d8302457231ec17f0c790d261968348869f0cb41a7469d88ae1a72161c17f0585041622c8104834705f40d141c782fe071a295c5150a55149e28a85268a4b145429241a182fa06820cfc17d033d06760be819c88e7114c239446d88a611b2238c45308e10e8619883a086970cb41a5434d865a0d321f2c51707c914b628a852c86c30cbc1b041cf82fe073a0e4c17f039107360bf81cc839705fc0e543e78a2e0f9a1f1c51707c50fa628b83e887d7145c1f5474d8a321d323a8c5190ea13b0e8bf8ec284df0604137426b830209aa133c18104cd09a60c08268a28f06048a3415d8a3605720abc51b02ad056628d81588e9f14643a747538a321d4a941c6e92505488e36392228f4b05fc3d251c382fa470a7a5c17f1e9510be25a842e8a53145425a8528a58b145425b852882bf146c0af513f880e176c89f52c389721dd4960c5b70dbd4afe05c92bd82820c340adc51b02b54aee016806aa3bb1b248ee52b98a2e0d5c24f52098a36482295bc37b093d3a4622e8e90a3df1a8c8f752a98a2a12e43c092a8a56b228c415c867105547be22684fd05be47ba959c84311454ac61aa916906e647a68f48824a55f15c42dc51ef8e12043c8f752ad832e4152955c83d06e14aa621d852ca54f02b40598020a54b140420e83ca831b05ec0c652a38dda1bac2aa481f9126207a94fc5eb253d4a860d382848f7320343dc52958a064a5292ac50324a94a7e2f28554914f22a428888a70e75493e28a924ea53b098c85351e38dce144417686bf0e751ffe8f187fea5371b9c1769158a4ab145492a521f8a360d5c213921ea53320bc40d4edb8a363b6a8b2c08b00413b6e063916488c31134230478d8a2a14a21bac35506e911be259846e8007000c42d878c8f5720843d5484390ce210a764cf091d9206ac76d482f915220ba94bc02d0119481e0bf9206a52b1dec92c529385ee49e2948c05f1d9d4a3e36f922323b5)) (q (ReplayFast.packedGroup 6 0xa4608793cc851f0a4423f828ea97312e403854b7810208940e5405580aa013c1f254b58b9246d2a59c22d03954fa618393e8a963183439e544b86aa0fdc1ea49e38c120ff41eb49e193c62784010535b8a96510c9ad86349bd300b4074944a9b9b52c46e683f71bd137262038dc89b970fcc1fc8dca9b930ff42068dc8a9630fc42018dd2a95f170c2f9513f8ebe44faa56c4b30a0e1ad490b54ab8c3e0d6c1f154a98a0a0e6420f85ed068b0d141e5530b8a124c2a9a8c4a526a1529e2b585730dbd529625483f70a45528e25494a189de148a984c6e72611527e1fe8605293a1ce423b847b0a46218c1e9549d915e22c441a886507a611d429153238c0a464c35f9322a93712a420688a6870300cc2b78381069952662e485770bed525e01b8094a92b2e54a49c16f15cd52460b78ae2a8cf08540e5502f8a0e14248cb502782fe05f40c0902f20f6409c0f990649da315d42bc87289d6f3b440da81af03723ada768d467036e06ac7685467a8ce3aea837d06f210e3ffc0e890baa0df41bc0e981dd1f9941be7f081d720dd523e2e7936ea91b00bc0384c6798ce05845a2548b81d603d41f2548984be0ca2a43c1ab035e3f62a42c01b001a0252a41caf902d230faa40c3c1088d51fe8348fdb03ae42d2a3ed47d28fe40240f08ff8a8ff07740ef90fea8fb3f6c86481e3216950260188190a74329545cc8171195d29169d0940902e605a4522547b832e0ba40de902aa8f3002c04654778b9e471aa3ac165189151ce42287f105113f4e7e9901d03aa3f9a7d4c2791f5151c67a585cf0586139a84bd097219e07440ea900b284244e2a37cbe502de2cd2a36c5cf039151ae0b18c50a8d307547d5546783623eb287cd0b31fee077c87c4ff3a8ce51a485681d11fe551a60ea81d91fad519e83e906503be3f0a817d46703da07f48175467a15207ac81f5465976205bc5805463a29a50ac0465461806a046aa2fc4fb029506962ca81a4a8bb13fc257878ca8b705bc48a545982260084196846ca8af05c455c54558a0e17ac35c8726a8a705cc513545189da148aa27c30b254d031627684070a45030606280c10041513601c944b80f2023aa24c69f08d5511e34683dd0d0d511601d803f08d9510e2a2854b0c7151062ee85df1ac550fe0c0817f0582263aa1ec15d09c6126c1f5534d872a18141d6934d0e7150e690b943924351a66134869b0d321d3aa1dd21b242e03fca1cc03d022550de26984d5058d50d624d812907ca50ce1cf8020a3a312c48e8543189620e3aa17c1cb0b9e1724344542d85ee4b9aa15c035007211b2973c60d06aa0e549738740a54f50149535429a5c2055aa13cedf025e3d72953d2a7072350140ae815b02520e42a12c60d2275508e92d8752816b02bc05a8020a84300dc0c8541f80f2032a315d2290e9e18ac3a8541d8a7609a2a0dc3fd114d50661818328a82f02e4056863ca82b0c0c0a082c4a82705040ad541185ee33faa07c48b09360e3205bc35d016e0f92a06c1df1f8d502e0b78bc4a8132b5c0b58a12a80f05ac5035405827a049c0ac429384ea0a4aa01c1d1214d4e2e093923aa3db118c9c591eca8032cdc1318b46a7ff168c03293fd8f2e21d29fdc6f5247a1d3a9fcd29b0ffe478a9fbc3dd088d4fd603e93f3805a023a9f8c39507ad4fbe13582c4a7db05b40b78a82a7d705bc59852e5821e3e3a970c12925c1464e202839506aa464a966c405072a4b3497253e98172056a9ebc50127ad4f9e215852aa6331dcc98c53e5824604845c153e38c1234da9f0c3070172057298cd3190f1a48ae244848b24554c6626a84d306164c649efc30b0e9d2a8e288850f15454f760b08c86a71314049c453db896a10f42964481904212029ecca7f086e35829ebc4370a554f5637285db0e154f4e25a843b0a594f46063815aa5a70d5496953cf8a9217da3ddc7bb02a54f363518f98a6a313cc19a9350a79705cc52753c990a6228a9e3c46327160a1a9e2c5e10e154f0e9c59386a783122c3c653bf83a2077c0ee9088a77b075c0ec90bca77703ec09553b980764ede2bd8192a76b181c89d53b384561a1a9d8c0bd01ed4ebe27983952556195497253ad8b1a162c24f53ab89d6118a8f6c2cf23d90dde2028376a753128c25384a516994e7e5b8939f19154dde2b69376a74f098c54153a582d605a4507538d83ae077483b5233a71a4e9491990e8a74b09d413c9006a71b408c9c69126a74717bc04848a7914e148a9d0cc651686059c545539f82ce2a9a9ceca7d18a2059c590539b866a11829ccd2b323a54e5e0b48c54a72b1a5c8a35393858a45bc1605391913e1c329c7c4290a554e3613890fa91670c8c3c647fb8ff622ca9c5c8430fdd4e2621a852aa70f0b4c8f65385821a3e0a9c1d20523c548c68f182ed0246098c35f923111594e06091926384c60bb435f929b24c60a4a9bfc6250ea5229e453885c823b14242f783ca822f04740048116a6fb12e49bdc5b7070d0d061a085ed07954de625292e490cf020443353778ad61ca29bac30b25054dce37191ee911f172444747bb8f760f629b8c6e705e21cea9b7c07d03954db602592baa6d70cc427353698c460f8a9b3c6a324dd4d9618486330ea54d8e2c49228a6c312740af530985e24c229afc57326bb170c2aa535b86121d3a937c6e524dd14d629a88170671) (ReplayFast.packedGroup 6 0x3c567f193bd20e10a6e7978f1503ae3c8214cc299212643bc14e90fe85330a6c844829920f90a6e14f829b21c55406a8081ccaab30cbc22a849ea26743b41f88bfca1db0fbc2018c169f2743b47c9827b22653f4e7e990a1aab2077c0e890a0aab343640ec9074aaaf42dc860845d1edd5556023802d00dd554e45592610549554622684f31099553e4918927004120f648a891300410dc641e8370aa9b189c99e52578c0a1cfc92b93f0a69704ec9a5494592862514010495592aa255c01053c182b6057426a93c0aa97109c97e5549821a4aaaaa0c42b0a4e121c24583e52a77138c0ab539b89e64e6aa4fc54702fa05fc2a686350471525e3ae949ea7ab13e49ea4377894a0dda993c759264d4aae25292aa916b15ac45a4dcd9b9237326e5c3fd1b95476635f91d8a8cf049c0ab53fb86224fea9dec1d12779463e3ac918ea5bb13ac96e544b8b9e519aa19c07d292d4d6e018818aa62b129c98a517d82fe45f2187c4af061d1dde28187768d8f0fa41f3835d28650f7e36486c7245248343a843d387ee0d541e9408389ce020c1ef489d872a13e444e534d8282146c377850909cd4a960a081569f770e54a254f098956129c4f9483f8d4620fc2314eeb87e64d3276cc32d06624a92764c3310a960cbc2a2842b2a820f9275bc785096e1e34269852d001a152c2a2853d002a3edc77593db08563adc9ad86351db21814a9d80710b72068c0c98f091d9206c40db8fbaaa8f1e14aa2c4b70a021e329adc5450d861db49ad55438dce1b8c4e75541817a18dc1f1553f8c6e0faaa9ec4e50e594d6e9ad874caa7723640b08908a0c318344c250178c1218144c54f099e1241840d490169f6f3edc468816711793ede0b0816311713bae47d816112613b6649c816112013ade48f816111dd203675b8eeb101a3edc0d98ed8aa73477ca90d5212a6f05a4a9ac16511a154ce33c80f31d6e41baa98c00d0036023404a811d88720472a97c8f72a5b05b449542b98572139aa95d51d06515496377872ca807500c7f549df87da4df408e89d593be0fc420189d493bf277c1fb89d2823b0cb4198811ca6d310b481ac331065e4da2775ceb71dd63f840d49034a6fb0cb4197937ca1c34384a928554aa5312cc23655258ebe549449a816f11f95496a929283061654a4482816911a154a6941830b02ca549e0b788d4aa4b1d74a2cc939270b05bc48051fd821a042449350e18aaa266ca2c855523fa0c8400f826f138e0c6c00681930eae0cb400a81a312d626c4131952513fe4a0c36189fd270a1d3c16984b309a640f47f5921703561b5c870552584c60cb4006801f0eb20bb44fe90df1fda52b413e81191efd47f68f089ff0eb227f437782e323fa548e4a8952191ee547e0b0892aa8b31554006801f002a09ac4cd819312d6068c4d894591306065c12581851f5951664cd8757001a007c00d80152a3e27f43ac89ff0d86478418489c70e9e098c2699385096651629c2c9fd11ee266c006801f13e61aec08c86a32709547e47b899b065a003400f94ad13e6046408689dd04c6271c171950786020ca24eecf6d1e86069c7aa439f93d2277419a89f6816302c41cf83e4a9671da499654afa95e17cc2e2874ca59b0d5427d84ad066a042c23092ab107620bc96652dd8946148a387c40b25b90c3e27f846c85470c3c98642a18546132415045cb8b12172c2aa47078e0e12f43874e718102173ca594e6b9cd6541c73881dd1c7d541e0e995069cd73a1c72381d71cd5547603e920706021e92a8dc00f011938be7178e86aa330014a81c00f01213a3ea81951903ba078c74755199c8e078472c4351807215d41a855178c42186c2aa4e839d06075c7525515813e310aa40c5170a2a52024c3c98713121552a89ca0902e22acaa03c16502d2501aa88c07d240d543e34e85549d3f543c73881d91d3d543e0eb81e31cf907067238e8f03b239aa0bbc177038138b6078936c9c4f389c716550d8a82072aa85c0f3011954260bf81cd0a960082a83c1d11ca154160058094aa073a7c74381df1ca1540629c8192a9ff01f40e354fd8b1e067aa7dc5711cab00c40c94e338a8217da54fc3cf153d38be71781b31ca1389e7138e3303663952713c1b51c4d53e65f08bf105da3092a7bc16f15c953d60b28b72a9e716540d154f1991a53be0b08b729d17288451a8169140d38b67238e2d036e3a2aa76c58f034553ae0258047047553a62c7804b0345539e0b48ac89c4f06e471354e58c0a34b2705c60d1c1539862ca819e9c77013c0ce4e299c52398471681a91c8d38a671481a7035a389a714ce29036638eaa71cd410eb61d6469c4233879e08caa70cab702d22dfa732ce511d0e069c73254df80960682a6ec04b0339536e2c781a09ccf536ca6e8e3b036a399aa6ec1af034e3952a6dce471d1606ac73054d9986632840b48ae88f7f1efca6854d780865332a5fd4bf147953561e093f68c9b1934a69c5810b45534602282092999533e2c485170a32170c3358634a99b161c0cc54cb8a2e14642e785890c7d5326040863ca98f0ffc2098ce0a98b0664a61c5a3297b216c3e953cd8a2a52f423fd3cd08fe2e9aa5ec51b297a2df2a60d4bf187a2b3c0b98a3ca97f52fc0b4816b141552fe57b816714b94f360b093cca97b145428d8c3d297705bc56753cd82ca2bda23fc1691569))) (q (q (ReplayFast.packedGroup 6 0x9f413b90e6aceb003c003806aace703c4b38c02d22e959be1c28072acdb159c1418027031159aea268de907114f4618393d0acd31afc092813b059e1b9c1319266accf189c3445665808e507ab31c13d02ad59862ed839509fa464c4188825075955062159540a4af0fcc92b488b8d22222ab2fc1a9036640ea994d6552652112a9d3ca8b274e29f2b2ed65d2cbe3d4c1398ff6acbf09f41388f84acbb401c7c8827721d1596e780836d221959661ac838cacaf006400580908af315e498f5655897212dc225565381fa051a972c6a325c930ee6208c3f0bb630ea4a2c94502ca20f281ec31520795946498816512a5593e8bd81930ae20e3296ec081039d44d6451886525b93c16867905b035e06b40d391351e0a53ec805564d8ae2064ab25c081038d592622c84530235591e34b8268a4e7141ca2a92730e4d59162ac858306de195c2d156438aba05dcb20c3390f8320443e5433b8ad21f04408833b03114d860419360aafb0724abe81ccac7f17440e6561987fe5862b1ed53912a53a4eb048e9287b320bc90283d8ac771dcca2e435d87c60f9c1ae80c8ac7354a435d5637808a07d40cc56358dd2140c3b2872aac671afc14a51518ba2072220dc41b22a158c628386e90e4d5646ac88b5cac5f03f4089562d88a6115c35d43d987b20f5c23d9302aa8302ecaa084d109aa0f94b15c49b02ad57e631395f8ac531e1c9eb505785ee065c82b56278dea1d3219dc10d067558960e6854904dd588e1b68338ac430adc31e561f8a0e1ad4916561d88824bb2b0dc4b70ed61e322e9c5d30395576e2da85af24513ad635b84b31d6922d625c88b4a4ff0b8c93f53ab89464eaa9cdc4a5273555560749554a8cf04f4a335287a5124a1aa99c0f52a654a2e9b5928aa8c7114ca3153af87f24eba44bc775112d526e3ae949aa5cf0fbc973542d8d7e50b2a1ac12728694d1e2889346a5630fbc95851fbabb647ea966c3f325995866209840f1ba54dfe361876d26fd0eee34583bb0d0d585e35a846a94f71a8c53d56158b5e0d641c35605ac0a2deab09c5ed0d1958462ff95f8ac1f15ec35d4ccb85ba580252dca5b00b6332ab06c6e30e1549fe377927eac17077c803560988b2115c1354d7bac1235f43af8d7aac131d743ad8d78ac0f58145bc875f16f558163ae875b16ed580e8b38221267958062ee870aabff12cc90e5569884e55a29b5c45526d557f6277870aabf713bc8e955f9817a1084ae8c39907cd52ae37285dd2ba1492622985170732107ca559248a4eb145c93a55f7868e11b2aa6c3992a9957d60538aa0abe70f041dc83e2ab672044437470f849a1c3aa54c1bd048e41da99ec39908364cf282ec51729564172924d4a92b6541762aa916d2491403e1ab95d89e0f3c1c80781a920b9579eaf388aaabe30d6c24f55ef85b6517a8add15b02a557b601e8388ab1f13b4ac7481f9066207c1b955eb8016007408955e9a29a02521efc3df0e9d579e93082a6abcb008c2b18188abc7202c3e955e18076062a8dcc69f2371577e0d694d6abbb2f5c0868c24abb706040bf82c0abb302f43138878abaf134c3a7437386aa0fbc1b955d5809e068a93cc12505ea49e23d5c1330f560dd23ddc3f906aa029c3dd51db8842476a6dcc5410be9368e6d1840d07ee36e26d1cda307fa36a2161c5c90585574e2a685f48f770bbc30487ba8e0f0b7438355d185ae1c2a41fc4f5107d573e0908125166d57360118188a2c713448b155cb9a5a027c539485390a62012383c5dd0e0d4e3e5ff83ef18294ce602780c8a6634e3c311842909a2134c1f184990e9922963da87b91052229499c40a387de4cc2001c0a30005572619f838a8a4f107429355c7a336139aae2c7ed050d570e21f868cab8320345d455bf8bb6309aadec575069121368788f9b04ee402a1c9c393109956ee25a84230a4956e616395b78ba60e82adac3f522d156ce8b684e6ab6314dc31c51b9895e46e296dc4af28564b6aad7c5750ad60e1aad6c40b0bbe0eb29c7c76f271d49663b79258907f043441f55ab83a2401aaaec42722ed21461f980a72ab911e61ca882f10a211e492055a9a68649baad3d19f034554fe2a2832f0a960cc4a9f55a5800a0242ad1cd9f05ea34f29bfc30926fd2bd657a805d142d56861ca835510962152acfc03b0321567607f826eab3714fc2a685f6a79f06740cf8053233d436689090d903ba407296dc4af23724b6c1874f3b82a23cea25dc53b279d0ebe2e481cc87570eac25d83aeab33566417982eb1b3d56666e382f91afd4b3e1be92ceab2f03fc162559580be3c0234ac6950df5564e023806aab232dbc19a8b52a6971214273512d8ae615d42394f359e6a054489645138a264d2aac7c39507e21834ac6d49d0e7d562e2e481c8ab130fc4a28558780fa0242ac2c5370325560e847907703ba3f52ac0c167155155fe31380bd07cd55f6040823eaaf70c1419455798a7609ba989c59b262555de1829160aaeb05cc520557386b21662a1bc4d30ee20c143a894370c4a523aab8c25b065155be182930caadb17841d6554d884a5532994c38d26520e2aab5c6e3114d55a61ab80b0aacf012c037556587ce0fac1ab844aaac7297c02d8cceaac30c24941555f837a0a9aaaec60927e1556e002800701914ce6790870aa0fb22144439205104a1cec790c4bd2671) (ReplayFast.packedGroup 6 0x2ed455b970b172d214e0b78b03160e2bfc58486e702724a6c1ca8852ae2f0c0c1838d051a225c56586971399fe5c469c08bbcae1f0c1cb8793d72e215c3e803830706165c3cb88d711200e1d7418d8fd904a23282b88cbbf1a7205bc587570faa8218ec80191df0bf240043228d230bc234fab86cebf035a3ec2b85c36300be3afc0168095001e01c2b84c4a3114d5c1e0978f00a7274e4c0e5854904d55c1628d80b9257e4fa49f08259208a137c09f848b093a014c2a08595039a08f2822c0b9257e4fa412c8237047e04fc949502d82fe05f405c830704b208da14ec19705d24114816905b053a0c5482a570382721b9c1689552ae0312ac45356ff8c0a5802b7ec30328254cc635f933123c55bee17b958eadf34754245923aadef001c0c953318ff6454a3b7c76f2661454e0919152adeb1814b79d60111315bc637184f90bb6102c1ca86052c02208c1d653c9a7924f52912c035244a0452b77c78527b51e062148780a5ab13dc25692d51b095bb637192e78d7e0bdc97355b18b8656c49924371894a0cd41f7835506e1112e1c1844a8fff1afc373929b0ffe1d022e0c5c105954d7e346935f0d15588e0918882a30b1bac8c284baac270094b1145b38b66584aaacc015003e04acaac53c38d464f0a9b1c6c314b64d8c3a756eb89a6586a339c6732d295ba68188f2303fe419a958c33525615b9e28c8e61279e5b9626e932cadb7065cb6d56e384623982b46c31b250549262829248a5f752b435a85071da24bea162c6ef0606050417182c7058a48eca098329258e5a3281fd40504ce40fab70c2e32a0d4996932828e8d93067c73086c924855b7e0ae815b093a13949ef56dd833e38ec0ce8545000a0e42b6dc2e9207d541e12d9506adb3006c00f814726d55b5e0b68a16adab058c50b56d3a8425b468c58728ad9f047c9f056cd954a17eab65c2e506511ea63d48132a4d3098c93453c3821a4f0c98a56c98d5e4832b63c10d251d5b16a5385faad8715ac33585f4ad8301041b6806527fa14bab5fc1ff008a033c05487a10fa15aee2e1867125e553162e186710bed4b3e1de92cea98703d41de8092876f00e41db52d18ade4c7a962c21b25a147262c191c8a39716042d1886d0f9208040bb51c98b4652f406747c383621f0a446c02d01e24cfa3e3d33d01211f0e2c1836d004a1584b2181770bbe530a353c04900d516960d58583008a53122b3c079239114ce2b3836d036e4b143e187c7111a216c35385330b490cee33d91ca80cf21bc43a833b0f2e019ab5cc5830f1100ce0199356aadb1b7c360826aa8df152435d4691ab6614ba088c5490bf503e622e802901f21a4413d8110a8771a7ca1d53c5a2f611c2981c69f0966486a258c4b100e54a3eb5f939a9b4305b45904d9b8bc20eaa6cac3952ad93646361928e9b1b13f417093c487a75294306885d105e481498183d29b0b042c23043b58a0e114c23786b5295a1c9c01e83b526ad2f96542946f23be366a59ac2f12abd2a1659a8be52d7245cc2808d8d17ca2cd4b5d8d950216368427e8a850f0a4f6cb4a8d8507da10ac6c883950bc24de2b5fc83b105e028a986c6c326195aee8f596baad7b50ac95352b5a56a1c2ab5dcbe5166a5ae60b78d9aad6f05042735503805a540c0364a8597ca2cd40b68a84ad6b12dc3c2852cad670fec97b55b589f656d2b58c50709cd49c6938814a82870b04163814323115abe17888ab24c2557ab56c6392d5714dc2c486bb0dbd52c627683f129615aa6045962f23a15a9e178860d0dce1d021c7c4b9071d51361de944cad4b0f7431d56a394be298c3ac875d14c2477c52e55d78d86575cb0d56a194a632840b88b96ad3f2eb45cb82f717355a763ae875919d9588e2ae9622ad37050437a8311058d5a662498487093612349d6837b0b713ed6843904d03fe3cb20c1c1831f6a06c47834183830606dc78347898f120662b4bc505067e0f2ab4ac4b70a595a4e892908f04024152ae6c75b1475032e00980190195431e86390cb0c8643226dcc5371b714b162b395cca2e71e14962458b8b164eb48b984b3069d453eb49914f221e190c8885693a226446432b911ea77b5a4c9df93bd20cd5a4e7ec900103aa3f12b48c7591a755a3e623816116195a36a5a83270e515a2e1829282ad1307dc3085601905e4814920847b0e71149e2808526946713f41709600942f28cc50b56878bc23e2a519ca332d0b12dc3c2878d0a02024ab41d1e527a955c61839570954b1e1c9c44a33954a05bc519555384c6554c8f1555f82720b54aaf56818dca0b5caaf567f8dca0b6409c82a4a19f0c541918321219d59f618d9102a96318341ca949d296159ee9788554acf3220437894b2a6871b949a18708ab531b9413182d32b51087610e82350d1559de8919007234f0764847512d8bda15527fac6e30eb21ce229ac32b0a692bd60e5830103992a4632a855a94b71b0c3a94473a25a11cc90d83c709624c7a355c5650d55205640a8a5b00be0164548481595ea2d2a1bec3a506d20ce21a4c37d06911efe1e391828d5711748d388150d55105632383cf082909f624580538b2e068c029849e83131efc0c4427384e609f4873827f04e23e0a13aca2717a205ac5c0427384ea09cc802827b1fd509ce13982811fe909d67a18f4504ea3d42873c27d1efa09e47c7427d8506)) (q (ReplayFast.packedGroup 6 0x6c12f825912de073ca3d898491930cb4006801f003600544a694ad12a9231e0b28930900f201c49584fd09ee265a45fc2d927a92156006801f003600544a2480789de259a265c4b70232003400f801b002a4b4c3c2891f1192201c265894d2a9e5ad498c91d507da4a844fb9173135a13540b68a1727b64fa44eb942d12fd132e46484f3089a04649698807072a1e1425b850f001a007c00d801523aa5a54265890512aa04e408586e510aa479c0b6939b117e10f44a444cb82324b4c3c2969507da12dc8ea88c9100e003400f832d0036005498c92a1099620f449c82ed118e58744f788bd00da246c19a805b285a2a1478148c7927224d41d181190a96151429e86350be624c42ed87590c0a450a265c4b723aa4c6495084f3089a0e54287813902165544265885511561ee48f3939b118e26a45008a05136e181417686bf0e8126a608584f302720b640a548c7ac3a27bc0b688c6900f0e5448f84b70a1e23cc46888d5089a13cc09c931923aa4a8448088e509960bb4403915911c12326464954711d9232608c92d3123e26a4aa3891d02da23224d4c785096e143c006801f003600548ea92372c3a4f6c4f3894b13c227944e99319089a129c1aa89a713d21d644d452d39d6e3eda44ec60511394b36b0e8a16a5431b9c3728a04a3230fb41fe937d11f5259e27884eb12cd207e19a84a7251e028c097881e93bf04641fb83ed13be4df44ed513584c63df24f7c43b26f927b602c8f0093d710fc9be49a982464d148f14997865a27f4a5689f292cf0cb4006801f00360054aa794ad1269247e196800d003e044c18748ef8dde1aa628d814126d504664d48997226a27ac006854f003e151429e801511de046408684a7123e27bc35d86a3262a211435489670346064c9908f5903523d4248fc8ef23be247c4f64eb7ac3a3ada89ad1eb13da23bc48fc16f123d393e26e84d7093d18562e494b68c271354a9e45318c2614c430a4d2f8a0e48fc90b832d0aa9346628392168a4b14042924d1585c617e2687c219232134368c392189a1712dc3b586de913b0d5419a889c9a0313bc89a9366950b147c5424a6d82e6285a28fc51f2d0929a65368303060e326c581851f06060c1c5368a69150a1e1c9e98d0b00ba517468793891a1a34040918d150f5312943d4939a9a2b042c5d94a6d950a29b4689c4292d6929b65428a6d09aa45ca536ca850f0e4f4c28f8307062a51749c4830b1a32055c245811f23aa045c5364aa3a76e1b7a536caa300e629b45808b13156e498c57f4a6d9a2a129c5368d131a3a0b4c693c10d1d6534967738d2381b63ab268ecbaf02da2bfa68dc3ed2d69346654287870a3e0c1c9c48a6e9a2f14dc2a085fa95472c1440a8a0d094e29b2537c0792b4a507a240c35509020dca536ca6714ea28945068a1714d629b45518a6f02461b9c35f8139089a13dcad04d159a0634646928bba960b2c14574805b1939344e5e0816d16212c1602c805d160933ee68297151a792a165428cfb060e2adc183851f19f605cc5124d098d464f1a683ce4f065a52b267dc51f060e05bc0b88a0c950b0c1c5868303060e34446828cff06165c4469e451f86060c1c185851f1a2a2a146828d112e2634f2542cd070dfa3454183830b2a8233ec54281232c3a350469585110d7e47ac3c28d33177e4f6c9eb844d094e042c68b8d2325a64e6a542d61d150933ee6838d1506060c1c1858cfb1a023424373875923d6340c5d88cf7094e47ba67dd5411a0e3454181830706160b9c6898cfb0eae1d649eb8d2f1a32346c9668d2699f7347468d932b1156169c3c28cfb262a2c1a67dc78527b633ea68dd6ef1a35347609184ad2542042c68e8d2f259a1e149eb8d269a3b113428886bf265622ac45685a710964e6c1aa92eb1a394a8668c91eb1a1e34969c08cfc9a3347ac69b4d1397862ecc3ac9331175d341e68a851f060e0c2c6838d3d1a8655048ea92550efe34bc25a84af1a824f5c68d8d371a4e4b345e14d079a2a147c18183071a0e3414b898d1090930fbc1aa844d09e60cd4424882522d1341e68987570a223454183954128ba4f6c9eb91df1a0e34b469a8d191a4a048c35f844d094e13cc1aa83351092169c6c28bc09a27147c1818307254234448ef8d12a543345428f830705ce4a84aa091eb0f0a58748ef8d3517824f6c9eb8d2d1a7e34649668d24a54334149988cfe9a2b147c1838b0d1a2a477c5884d1586160c1c58983031606147c5868b0105ce4a8468a8afea5431d64b0e8b0e9a2b5c0c55b451f86060c1c18582e71a2a147c9508ab706160c1c1818d1505ce147c9508bc306160c1c1818d1505ce147c9508baf1a2a147c3ad82e706160c1c18192fb254305bc5818b1315fe1d6cb81451f9a2a0c0c183830b05ce147c5818b1316222bfc131941d25360b44b8188010eae1d743f687f7161e0c5412f8aff11b62374727811716162ba4147810f25423dbaa0ec307156e147e183816f175e0c2c183816f17860c1c1818d150a3e05bc17392fba6622eca28fc16f0a3d393e25992fa8a3f0c54181830706162ebc5e08bc31766147c5cb4e4b8dae1a1a28fc7572da60b3c0c2851e9a2b0c1ca324b07a8ba4f6c68a44639002479c2314853a83a064a28fd70f2c3a5c5c18394652e1e401c2908ffd087210fc216851f06060c1c7278e4b10a6) (q (ReplayFast.packedGroup 6 0xc0c2ed913681a3181483040a581a223f4052814f061a0fdc0a08119072a14742a5854f0aa6151429e847b0952280c870830327d2056c480898b013212ac4f18863018912a695f89e088f7275ca2c43f7826a003400a89d111d20c2c3b68a5b2dbe505c05c81a512ca25e4a2189eb04be26fc0389290861b034447e80a5029e0c3408c813508f61ccc1f8832d001a152c00f8545095227dcaa194ad0ef2270c4c883f7137e27ac48c811b0c6a261a254c51b08aa15142ff86050c1a272c4bc8a6904be02e49f0823f04fb127413e447b8a3a143c196854b0a9e154c2a2853d21c21d6c4e589cf13d652b44df89c3132212a41fb860d0e6a25e4b67884887ef4a3c0878918861b1ccc06888fd014a053c08c830d0eae0fdc23d82c513750fde3ad8757028218349f483f688f71d6c2a585450eae1ccc00a92bf0c7e06841fb8303058a415c4b843f7858a2622186c3f109da0e5442a88c70d7e563435f885508f60fc4276850f0c0a0c3425581230a46229c42e84c3108e0d5495f83f6861b215423d88c909520d541f884ed0a1e148c453885d10c2130c4178fbb1096026408f9301061a2372464c8fb13d623aa463c47b257e25da42ac2e708f60fc427692bf2826237404c84ab0a46217441783d91f7618141fbc3f712f511ee1f8860d08f6563c17382f7282602641ec885d2b1212ac472447b87e213b423b847b0a46218c920414f826a04644e08855257e269c4f0897d13d2183417b86bf118e053c39f88b110ca148c25588ec918f1d5c3ad82c513cd215608c83fd13aa27ac4f2414f8a3a13a425e84ef11de26a2052c0d1029e2154052816512390296068814f10aa04d44638f088007029400148c781a2053c8f08855118e215446481651271232608c89112a72059449a48558a3a04d408c832d001a152c2a7801f0aa6151429e894b128e254c87091e10c6a2564488860512ae2324a56877911aa241408a810b1f4d053e4ef8119026a034447e89eb13aa3cdc0b2891902ca280449c89eb02ca246c48e84a906aa0594287953913fa3f2c42e882f1f76053c42a92050d7e47dc26188469f9712a4a2894a313cd3cde4f58135023217fc79b95371296252427680a3105e2174a5287570a9615148f0863f12b25b843ad89569e6f251c784c1651231280636187692c4d27de2768395293a580439c885d08ee148a4b3c94b0bb6255a47ec8fd12cd244627683950dc6525a068c8fd01a2259a47ec173122123468708930900f181435f873881a304d40688919026a03440b788e887ef27ac4c243758b3a0dd2068d1e101a2147408c800d003e006c00a880711fa27dc1fb8939107a0be435f8a010dc62342500d539126927de0b288fd91fa277ea938904930f043c7d342a3865a003400f8113023b1414a9440d18eae034408e86c3054504762a785530a7a14742a5854521c223f4b28811d13fa4e143ad816512ad034647e91e10a9e154c29e851d0a961514870863f01a2280c4ac811d02ca27f2068c54f0aa614f428e854b0a8a43843ad80d1023a58f2068c01b002a034408c854b0a9e151429e8957130e2804053860d0872277c79b48fd82320cc42a584550a8a4d3495f89e10c7e27dc4fe816f11fa1d6c48049fd926a1d6c49c49bb936e1d6c4dd49f7a57e0cc422a934d13ee27f40b788e493fb0cc422a934d257e27dc9c289fd1e0705bc46e49fd8d7e147440382f70c1a0f4c0b788eb06064644219912e93ef1474403800d003e006c00a893507ee24e441e890d0d7e1b8c17b88d1ae0223424f0c6c313ae510c3aa49d78d861da498844cb8a324dd426549d382e2285a4d6c00d0036023a4d4c9fd13ce52c45024997a11641cc0ee8fd092ff421483681dd1f952556372850f072a4f221cfd3d728ba0e7a48fc00d003602323ddd08f2186075489144cb8dd25b620e7c13b0f7504d626581352a5e04d40e7891182e223420e7c173026b132c09a81cf120227fc0b78938839f073c48f8910925705a448248d9801a007c08988d8923f073c47084cb039e05bc4cd41cf899625fc4038297001a153c00f826f022623640e791fd1e12247c4d889f31256098c16893c71efa0c54351928313f9073e00f82970a9e09bc006811311b21db42a585530036151429e801511ca23cc4688263021e3e1487088fb26fe097c0e781a111ba3db47af81eb1ea9247e00f800d02262364265897f23fa05bc00f82970a9e09bc3b6800d0a96154c00d85450a7a005441e826302d23e1448290e10616068c4848193123e277246cc6c30eda146419684b308da134c9ef955887ef0fdc1fe891b13d624c209ac135135a516c4cb4135932e26b44d488d912aa0bb435f812309561b9c26581190a96153c2a985450a7a201c4e989d70f0605bc482890d27d255c409a82cd24ce098c48849d782de24c24e9d0e1283526b64cb84cb125626c49c0899a932f236445c88dd132e4f8408f88d111ca498c47049a9899654824afd53511a9236639981190a9615140f4863f12be18340f482970a9e007c2a2801504de23940d088d91352410246cc19711b126a613188e0932f132ca9088d492bf0464265895f0246516c4d8495f801a007c00d801512be26c40b7883c92bf0bc435f96a7115a1fdc8a9888312bd25fe4668967917225560b788bc928b1db452d491f8a8a00540d182970a96) (ReplayFast.packedGroup 6 0x2c5c0b78d4c8f1301142c181f50f11394e65d8263197d35466a8904c9c7b04345634e3789fa04e493892ca9c6b007c006832d022654a2718c16f168138ae0d290549c4b45ec2bd96389b4307fc10290509b2b3c9496e90789b0b3b9c0d890ba9aa306dc7d84d1b883a0e649834d0b822e4d4a683c2252c950d262b78348995b1b5c3954a6994d206d40d98e3094d338940dc8e52940b06bc4ff4a038b8615cc38c85f4845f08bc71d4a018b2a08c40d0438dab66168a138c2711c7a462c73f838d04e2578471e438d84e238f41c6818d1cf10e3671b82711c7a45ec73a845d091a120c500859b071a38ac73a836d08a604bc5a54a0184e24d6c71e49ff8b0658da4fac55f0356160c2d149ef81aa054452649e58ad619e42dc49e183ee577a22ac58908a91c062908e1c84ff0db44f0427184e21a7c4fa84df09ba136c24784cf06360c9c1908e730e9e0b1c48e8e810e5639bc380827f18aa35f41798d5084e339fc4f285732c5a477c4fa89e513de39fc36b8e7908a6115c3698e81127a39bc1a88e7513fe1164135894104e239b24ffc0d301ea03ac0788e771c6a38ac33081b72d8127964f28e6f064227d24fecbd3021635ba4face6913ea27f473f893d03be39ea4fece6903be39ec4fe81b5034e06cc73c8e5f29d238aa4fec9fd08a60d4473a8453195a279c22e8e3693fb0a0c4f38e3693eb0774737445588ae11542b5935c93df114c01583511ce927ae33885c30c7127a602080d700c9279e01a9648927b1c8449e49e583c6075c73d498389064d2a20ac0d9074a10524bec58729a2578c308493d8ae658b2486c5370a7218da00dc0150036032241bc4a524bd0ae615d82b8882b0df41b48813106e105246ed5cb013a57d2460c0a511ba24344608983085a2792460c8c1121a260c0528331065e0f9405d893c921b029468988dd814a279c46e890d12fa107428087730a5524361d188dd13ce0294006801b0ed65a54215808e91bb279c4dd88c1918223740b6890c927b24f40b2890c93cf260c781890c93cb23040b8890c93c735cc0c28cea8d5700a435549e1804a590a4d2c2eb2cd123561aa89a48eeb13e446a45658eea341a265d68b099503e62b280f886e313cc1b847ff85da1ffa4efc30b2dbd276e3be96e093b3129c6c2437d8ac20df24bdc56912f527563618d0a93a3170cb6149cf8ed6575a4e5c0ed2899270e115962093831de4b0f49bfaa7e02924ddcec9014926de01893b6810f021cadb45d3810e174a4d9c5051d6926c681a80a4935b4da405249a99db202924d3c0a5250d1eae25687aa88f3143c23c49a5894a4eba4c8c51d2265262e279937893131d6cafd498789ea4d9a4c2c4ff25b525ee015833c92f315040d0497788621e0c9014971805a4cfa4b5cb2702162f5a4b3c02d00fa542a4b2d18b2789256602592c492af00e41a883c728624d5a4a3c94702e605b46144953942e2b140b88b68929b25345538b7102da309a4a6c8eb143605c456448eb82e623aa4a5cc2d16ee05bc70e4949978234ec0b78b10928f2aa40b78a389283250449cca7d1272283a4a0c9411b422f424a0d457127305cc0b78a26923309dc13d9022864b1414afb41c7a1a64372061c325064223ec18a80c3005a203447e81c7208a024c0bf81cd0a7215042a4800d0646246c48c49358172592a061c17f280a23f4a8481c7002a030c1c8491d8a36139c248815892371424172491985ca1b5c99d491588de0b92482c53928dd23f60bf8007003602041c848fba31a062c29c8007039923beb2581c7027e056a476cb2d15822cf49fc8b5c91d72a9c0b78a36864b0c948ef82e491ab0fd46ca4325864a592c05c88c8864b0c5428d815b09aa137c272813f28e2071c11f8259064a4f04464c8c9119b47040b68173174d23268df8a0a918f231c83181fb1e35231e0fb81f51e71229e7d68fe504123c42431ca6314ba1d6c530486182de2baa42acbd517a21d6c5eb4849845a53223aac31528091aa6191901e89872e640cb8bc489530c0c05d941288f7128c8f743f783d2067cb6d43a986020e7e12c8328861b140c295414f8912490a08cc755093a4942068d37926264aaa052c32d001a153c00f853d01a202940a7890502322a944f7894b1292477c4ab91eb129a0cd44a0811b0d761a8c0878f9c826b028c418882509f60e5419a83a88233053c06880a5026a251c8f089590232152c2a289530c6a1814aa3895323c225643c2854b0a7a477c4ab85f312ce0c320a7cfb71d6e0296052952301a303440a791730a0226b20a7c0d1014a23dca9688cc81a3029409a81190a96151400a80d1138e050418191e127d227fc4d889830c7e0684306905712d5034625b923701a2053c8ef853d0a9612dc91b961d0be604d408c832d0a8a4c643c289d10c6a280c50293db073e4afc80b85db2279053e98c89e881a312dc91b91df2c3a04d408c854b0a8a1ccc31a80d113ca279c4e089a706061e143028759257e44ec17b897c81a3477c29e854b096e48dcb0e85f301a24afc4e589cf0c0a0fda068d61d1a36477c29e854b096e48dc2f980d108f6053c4e583f7139d11ee4c2898907ef1e142ed830d8eb2450a0a7d1df0a7a152c25b92372c3a17ccb77814f136626dc48a96611349053e19682f7029e50b437086e30d5213fc18189f5066a44a20a7c9d913b6))))) (q (q (q (ReplayFast.packedGroup 6 0x106c14e86f50a461d2c6e1816f16891d2e20d86f50a460a7498c8c668a47134cb0d8523053a1bd45a1816118ca39bc3a4434189660d023a4c16d1515006e19780a5135a006c31183ea8a470a7437a817102ca05bc2918e6f1425148e37a8ad688370a7437a841b0a46312c98c8e5e8a47134cb0d829d0dea106c0b28d4c8837134cb0d841b053a0594291474382123e42291c41b053a1bd40b08b42883704d414e82df0d86190437886f30dd21bd427284d30836586c4e289c718ca1db44ef830b245625145a18d7f034a05b4545944f27d202ec6888639197e14dc2c481970dbe1aec76a9445101a0c840c28fb086830d0435b86de883704d414e82df026a1d7c14e86f502e205bc56b876d0dea0c2c4ef894514262ca405c81a516062bbc125819720aa0c8481d43f79896058458b429d8dea0a7455e86f50de209a409a841b05a65bac14e88cf158e2aec13186c30eda0fdc564875f21d2148c3a588bb156e4d94561834307fa34045624523862a25121fbc29d08365bac56381351576098c37a86f104d20b4c379937f156e0fdc4a2830b1566501c12f874887ef0a7455d841b26fe2adc13186f50de209a43a5861d07ee2ad220dcab9053b39a409a86f10dea1fc414e8e7b05a609a420d874b0de61bd4269831b062a586c5de8be304c61d0a20dc6f50de209a473487f1053a39ec3b684d314b6586c5de8be304c63984b6d8ba6853b1fc43b681350dea139414e8bb302e605a45158b8517b20c2c737815b14b62fd40d280bb0ebe2fbc5ce83fd032e092c82f80ef20750a7614e8e69026a0b4c3f8876d0de21bcc37a84e504d2106c1858a5b0a46098c0b9815b034a4b7441e8bbf1cde289241ec2e921be494c81f452397ca39bc0b98a288837106c9e181691705106e73a82d30eda1bc426e85191ce62364259816917222dfc5c18d9104c61adc90693cf16fa25140cb903c853b1fc43b68e69026a1d7c0b4829d0026060400c800b003a242c481883d061622ea14ece690eda1fc409a875f0dc20b4c255883f02d223ac25988d90c8213bc37886f50b1609a434f86b70e12228c432924d0a4603141fe829d170e2e2c5c495db067e106a14ec76d0de21bcc37a84e50616056c52d81a525ba18a45dc8bdf053a2e8a475c6f10dea2eec5c6830b04d22f8445dc26323e5162e3b686c309ba134c28c88d90966486c90b86df287200f4aed834101f6162c2dc47f189ca1fc49f48e7711d605cc45d48eb9cee13943f893e90dea23ac73fc173145523ae3b686c326ca0c2452d83431cee13943f893e926324dfc73481350dc20b4c53684ab107e1d7c4754e778fe24c643b686c326ca0c2452d937f1cd204d437a86e112522fcc613834305a6307c27a86a3262a479c44f85dd0e191fc63b686c326ca0c2452d84d31cee1fc473f83432c36307a73fce7709a6586c49447f19cd204d498a88450fe204343518e771cf6134cb0d938717c539ee37a84d32c362fca73bc6f51cee05a45c24e77a6fe39dc73cc169172139de734813505a612ac3b686c326ca0c2452d86e10ebe20fc73983431ceb05a44814343896618bc05286c30de213942698519242622541a1921a9ce705a45c64e69add62f443b681351cd22e041858a5b1cea39dc5e9875f1ce62ebc73084c320b539de7348b812dd62f44a298e6f8dea1db418586e91cdd39d637a8bc71ce62ebc1748bc49ce75bac7348b8109ca39b69f489409cd35bac8d64d9582ce28d2696c439079523760b48b92826b2374374813515961bd473486f104d21ba437a8bf717ce098c5d5876d14b61ba45f386f517ee1394269961b1852251c0b48b9313be4fa40d296db17812d965c9816714712376374813515960c2c5c981692dd630a23a4c3150e87439485381f103f636522b7c171149d0d062b7856d242d04d61a0816f026a0d0437496eb02c2323209ac1350e850d0609a86e906822b943a1c30b12890d0637496eb29e90a3e0b28ae4826b39a437483410dea2d1c09a8b7309ca1b8459b8afb02ca2b9414782e916224fa421bc17114390a3e5a38b3728020594572915910021fdc1478171032e28749f48b10826b134c37485ff0e860d0498c8ae502c614aca2e8529143a0fb421b842b16da2d445ad813516c90d0637486f502de0d046e2931902c231a21a0c16f0e861d2c73486f10dd21bd427283412dd6251c0b08c8d27d2277c69d82691b3a21240d2826305d241ec81f90eb03d603bc85443438a6e13742699439242e004407d834326a90fd60b68161149d0d061fa83cd014a0d041f68e6905a205bc08487490e861bcc37484e109a614ac70e89fb07f20fcc6ef8df511ba384c27b84a72bb612e46ce86df04c61a7c9e348ddad2e4bcc23543f582de1d0c37483f51c0e1ba44a38161191a02ec4ef43f587da134c295434187da05bc73481090e861d2c37484d30c4a188c1a08e071a5a4c6493588a918fe033446e811705de3c2a1a0c3ed02de1d0c269834107f60fbc29589b10e861bc437484e109a627ec5548df5241a097c2f6868d0ade0f2a1a0c3ed02de1d0c3a586e90dea39b41a083f5155239be12f96ca9cdb4c640b08e6c868326c437886e909c2134c4fd8df50682377a736c6e909a6323492c926b18de0fec527434186824832734c6e917aa39a462a9319164a05bc6ba4e698dd22f540b08b249cbf) (ReplayFast.packedGroup 6 0xd0c08b96eb0552006c14e813508361db416c86f10dea134c134858b054a098c7c28f7f1efa0bac7818ae10ebe2b8a152c6e109a62f947c18b31054a2cca2c5c109021e0d666a88ade8553134cb0d829d03da13947368b06850f0a1c46f82a905390a1e0f6829d09ca0a1c0b7816511a64fa40b888b6850f134c143961b11e90a1e09a841b2bd60a7400d835909a612cc90d869f0eda1b8436b878d0212060416c89af13f2098c14383211ef90d66269961b135e23d49e189f0854b1d7c23d41ed83da0a7415288df05530d7c46f93191ced0a960f695eb02fe14fc0c0801b053a04d420d82d90de21ba415282a908b61a8c08786bb0fe20c5473a42a985b20aa43ab835911ea58ec4784359830204241ac858b135651744d7458b84c60ba47848f7c86b326040b0931912750aa60c0813909fa134c15481090b16098c1ac8f850ee626022c5c17b030226ac4d78773095e22ccb2e435984c60ba47c287451efd0aa646d88e311ea23c417491b92b510a9609c84fd0dc2134c0b782a511f2236c47188f10ebe0ba498195a883db006c20d829d026a1bc437a86e118960d640f6816504d205bc1528adf27d62dac585830b0ebe1db445d42a582de1a8c087847b27561d7c41d8b0f17ca1ff461b41ed86b2312c20d829d026a134c0f68161054a586c5b442a589a60a948b98b32854b043c35186e1054907b61ac811718961d0c00d829d026a106c2c596eb03da320c9e18c5c83db042437a86f104d20b6409c86f30dd21394370830b03da098c6c984a7107e4fb43ab815b24561b0c4a280bb2d5907b67bf8f6d112a364c682931503da20ec3fe82a8912b0ba49e18d308b171bd437882692dd62b845868b3316d20c2c13182e9021e3dfa1acc89506b223ac2c5963b15c1162e47583590036162cb1d8b708b171bd4378826911d60d64625874300360a7409a841b05b204e427e890304c60bac092967f100a1ff4b1d87bd113223dc58681530b16029c5b0869f0d861bc437084d326861d5c38683410cba191431490ae920758ec59948eb86b22254625801b053a04d420d82d9027213f42c5869f02ca2b545718ad104c61d7c174934286b30a740b7829d1896225400d813508361b84269858b0d3e586c08482d9027223ac13182a506b123ae0b08c5c912b312c3a1801b053a04d420d82d902721bc437486f50dc2134c1859319112a09a40b78903128a38d42c584b30d3e1b5c4758e61050e32ec0b6880d1c4a2a0a143c10905b213f413182870fda227c965870d0cba195485549039a722f94131890319d522563b6931918960a7409a841b05b204e444a8b0d26321b847928b32912b312c00d829d026a106c16c81390dc222543af8b0f17ca39ee131890315f1225637a86f10836006c62582690e861ba426988951602098c859858b0dae23ac57490f7036a3fda44ac30b00360a7420d86f10dd21bd427284d30a3209a445d88e5128a162c25988950dae23ac0b8859515da28444068e259daa513a625c743053a106c78d830b2632312c3b689451cc239ec0b78aff162a38945754e7b99fe351c6578e2585d23c12625cf1b263225043ab8f1b26320c2c3a1801b026a1bc437986e909ca134c0ac815b2456127405d96e7128a029431c92a70b125aac76a9445101a32c43af8cae960f312c73d8ad28e870c8418d87429127389457047438dea1bcc0e4801b04c23ad414e813508360b644498743160e2b4c5718ad1159e17740de8185211250847e24b078dea1bcc0e482d91d022c3c57f8ae90bba0614583829920024574004818a960f2ba457f8b0f0dd2139426e84d30a32508468690051ffe0594351859d161a1dcc5834e81837a0bbc84047438dea1bcc0e4829d02c2006c14e813508360b6437886f509a61d0c74081090b16045c764826922693a06629875f1d011d0e16c86f10dea1db48478bdf037a56743a18c4491275bac374801b0de64bcc37a81c91d6a106c14e81350de209a414c85dd17ca224c785c16f02c2322a449cae311262c8a75ac30b003613940ad8e6f81d609825efd10317be43a26c8c17d02fe08e261bc2e922b1250e37886f3241a508a00dc01b06162514311937f09ca39bc0ad8881a67e0014a0f435f82de266200dc29d09a63ad49bf829d026a106c16c81390dc2006c79b8ad515a23adc567401b89a63c2c9bf829d026a106c16c81390dc2058400d82632c3605bc1accc47120630f200dc4b309a61b0c3b8834109c24dfc00d86f50de209a43748943110248349148d91128a0c6c61b88eb2dce1664406835906be4522785cf0b0dea1bc4134829d026a106c16c84d3022e3c6c79c81091efa098c7c1c1611d913ce616c8f3915be2b5408791349e730b6479bd37f02721b8426981652c362ccc5868f259d6e2bda78dc29d09a63ad675a8ad302ca586c5904eb5853a05842698eb49e171ba437a82e49e130c547bf4f039d9205bc9e18c831db312dc4594ec982de586c62e4eb784c6240a75ac16f1d03586c6284e7b82de314273bc161127d39d67cc8f69053e3e0a739c005261d39a60b08e2582ca058c50c4d5182ca2da2633c16102c6283a625c16102ca2c825efc29f211d271e0b68a4092070ba40cb9264854b0b6409c826305d60a94ae2880091d74ee471248cf9aa23b4a3f8c1170d763e3a3a5d45d022d148e00392fe8837)) (q (ReplayFast.packedGroup 6 0xca436b93b2899f097ca7f8cfd0efa0c5489e947700fa1a1c0e686d70dba1b3c2d5923f099a133c02980ed047d33f689482e30f492b3e03e87a52c7e1cb24eed59918ba31941768c8e8ddb0b3c16d8bf281a31df472582e30dda0344283923f039a148c23740d18efa392c1719477022e1bb471280d11a5e147412f8315229253fcb82807d075e073426686870a8248fc36e86cf099e014c0b2902b20be2b5456b8acf021e098c4ee46eda2ba392a2cdc77d0e52097c3448e770d190d2631085ad0d150346697915b04be1df456091910dda17942e791810d0e10fc216859b157e2b0c06887290e5a1a7c28383711589034669791910bca46043be825f0b9e1a1c8ad8ac109da034428386b5247d03461718abd157633f41318e2522b62b042168ac3072a10fc55f83550b360fb412f877d158a0d240688371066a0a0c8a48feea32301f40e589db039946068ad825f0efa1a2473880f720f701f483d515b84be1df493f84390bde44f273bc5cf02fe54c473b4d2f9a5e392e894877d0e52097c194807d15ea173c72551298efa097ca954d2f85c61e948ad831502de33f41718e2502fe097c3be913d087210fc21680a522ba53fc2d886dd0b561b3cb8292a3068a4f94697851d02d244a48208b89170e017c08687a8a2bb1b5c8adc2e304be1df48ad872128ee1a1a8adc25f0efa0c541718f4b28ee1a1c2f287250e2e0ebcabe800f03464a241618982a2930b8c47d513da8ee1a2289bc2e32a4944d603e8af4a2671a1c2fe880ca25305bc0b48b7c906f13cc41b50f782c2320a877d58b22a21cb2875c6890b121a32872c5070dd61ac43954fab9f563eb40e98fb0a1bf409481481d1206140960ee81d7204943761978fb70149434e9138472a19f058459050af8c4e0294a8b50ab80325412448c42d1121425600b800901293c267848f40a0f700b404a507383ea40a2836c97f0a4241da834caeb195e05a461a5063974e2bdc830c1611879417e58391ae99ef045caf58cf6a0b750840c6918d0d0e511c29b85390c7d415e22996b0a08b3f0414f8fd6a0832b145c68169183d40fe815903d990640d60b08b68a05705bc0b28ade9e0709e413d8f028927124c1c35017a0ee077c8514f99a92a05947cc4fcb9faa3cdc7f44fa78e421c5c7d34fbbad1e2ef27dbc42d07c9046e005801d02353e9e34e929e99ef4a8c93944c3898633dc67e4f7f8c0e425267ec4c319fa3e9c5e94cfd99fa09445cc4cfd99fa3dfc2618b8105e63eec5e98fb7219d3eee2618fa79f7649547d34fbb898646ba7dbc75d23be2f427d3cb81144e059c55c4cfd9dc633f45eb4f9d82c22dd27ccc16915993e3e0b68aaa9efb05bc56b4f63821e04245a04e81817e0e4271ace351d013ce6202833507553b8e18a928299fb130c67bd1df160d29de5d7816f19fd25e60b78bae89870c8417184c310c3030c18a8cf68987130c3aa8f7f05c60c5408b91df26ea33f44308f7d14ee3d8c7718941025e5c145758243195121869ba886119f9130e8ef937505c625e42618cfd97ae35dc0b78b2692f3030c0258cf7060e25e40e44cf79a0e146c47e815b02ba073426f854104f9130e3aa91df1efe0b8c18a84c310c306f44308cf705da2c54a058d4699ef045c67b8f7090c306f408b81d114ee218467bcca92e0a2502430cf391e8d130e08b8f7d14ee3d8c4a0970529ba40ac6548243098621846574ca999fa2ebc0858afe94ef0bb467b8ca92e0a093c53b4f7da0d23df44a04f838dce06f417895e726e13dfe17191df1a9a2f1c0b78b169efb5c1467b47558a0e1ad4259875528713d96087810916dd3ce67b881d528423e5279bc1d103aa407a67cc5c30cd646ea67bcd4519f20bb467b4d4585e20bdc6a24e819d023f6a792c5ef01253c6e0858b168207002408191b29e1334040ea8f4c9e073d047a6947703aa3cfa764c1df1f493ad600b800901193a0686481d920d1394e72990a89cef16ac8eb4e6d8eba2ef2729cfed03be074487787a520f538d671a900903a2424a71ac1d5281938ce0de82471eb9389613482670a92005c0e644cd899a135c3934d5183b23dd2680cf651eba077c79f4cc5830a30f20a7c14f249d32f60a082c6996f1d7cb024c9b82d6328264cc75f1a01312ea2e811a986f2ea45d58759175929662a19180947b0b048db82c68813102452f840714b11026209840919b1282e52a8b9902c630d24d5cc3515d605845cc49038d861d3a47cc8f91932326c1768ca691f323e417882e9197923e665b82f7198923aeab18af891c71b0c00d874e91772334b5148b38ebe33d244ac89511662b3a44ac8951166282a44ac167112922ce459816702c2288a459ca3d02da2df244ac163156920f629b854128451fc628284b3242d1e368f182d92d051d1665d8cbf19421b8441e447f88fe30f4a5d8b7c869b0d34238474387c60f942ff809922b61d02293c4b70a4d1bc6a22818a8dc3394c657462b862e4a0a0a2c1cb0ba607240a284e68b1745348e644e5891e4d8220dc4b90d861da49604061825e01821c4c5371c650d16356869c868703aca0f42a982fe270ca8742a582c22eba14ec4b907110a1e05286390c5618d20f6c4c709924ad41d6413589c2134c1a2401b83da0c24272801b02b607b4184876d128a1bd437482212d95006e0f68309050e1db43619365128a) (ReplayFast.packedGroup 6 0xc540d29283245e3e9c34e85ab25122244242848b229a0254945802d028e5c140ae96dd01da203437088f9212e148484841a59f8641fc1418f5e825b45fc03182e301a2097c3be812d1fe609a4b23813184ce1bac00b8009251a0252096c06322fe034412f953109860b8c3be812d0262340413b8fc1062a4a0c7e386d70d5a1acc999868d0d0e3f3485580f32a2e3ae40dc88f88263018c39187152a62097c3be8117244e11a4a2a8439079643ac1cd8cf6825b54c42668fd304f209ec79f8035022e58bc91395eb2c2e12cc94483b513664a8a031c77d2da6018a08ac191015f4edc394406384be1df4057933301a241bc35e8761043a018c34581151e2203a40d2880c822b097c06886bd0ec23f643be80af266641bc10e80631a5e1a2c7e08cfd1c9639ac04c88731e2a03dc92a85210efa0ca4542802d1fb2390c2f586fd215602547dd800f002e18844ed951700e24a8c37690e506c645341a881150e3e3f747a086ab1fcd018e12f8e451c8203447e08cfd0bd61df4725864101a6110421f842d0cde03b40799533263e3f941948f111d7606547ee82e700ee08142ae836d004a018cab086c880c716040318de1169a360c6e88735025a04c41e8884f0ff20a52031c59f008221b443a879b0f2e02a40b48062843b034412f86bd0ec23f043be80af19fa17ac2eb906f266619045008ebb043a0fb4220843f085a19bc076931f06523c447ee82e70aba0db48e484ec843b1d8435e80af043921ce0f481ff1cc23eaa10ec25f01a23f64697877d266641bc67e85eb14023aec4398fc11c96495419480f7043a14846508af7199a06f4097838b197e3d0401c902f22d648b2500c0d104be3f047ec906f0efa392c06980f301d24954194868b1a5e3c4429096e300ee2bdc7d585832d7e05845d347618d7a02bc12f80d10efa41bc32080d30ec2280407980e906521a2c78796e31f562bc60d789ff83ea27fa500c76104be03443be80af266641bc35e8e4b0c82034c75c81b914022bc40fa8f0f00f249540768eb912fe148457b812f239a3cfa578c1b920d52806057825f01a21df483787610d7a3ae40dc933319fa17ac5008fab0b2e2bc434589572dc639841c592832e0a30e47e34af18bae097c3be83ed088210fc216866f06520b9c276476184be03443be80af266641bc67e85eb0d7a280432080d303a63f2475f81b921a23eac65c8441087e03b45788ccd065240943b04cb98b2e097c3be868b2dc639844ab92832e0a3fe41c58c3999a630e465c50d1837207ac835c79102ed3f2612f906f0c82034c07980e906521a2c8128f132dc63eaca4389ff8f2227fa500c363263e28040e98ffb06ce0db47fe80f31d7d28067e4836706da25fc0798eb88d7b034412f877d015e33f42f5906f26661af40ee81d114020d8c98f908306ce0db44bf80f31dc128063be80af0d7a07440ee825f01a241bc3208a01087e1a2c83590df20db5b8c194506b836a157c06989f510da1f244ff8f1f01d23b84663c02310d12806057825f01a21df483786bd036a07440ee855f19fa17ac999864101a64c7c5789083005628043458cc721be21a44fa8ee110da03a43e489ff1e3d331e65c96e31cc24a0cb82908119a630e617c8c389403097c220866f01da33347e783290ec32a140b48c388d7b02bc12f80d10efa41bc2af8cfd0bd6175c999864101a628043b08edf004641b41f68441087e10b4337931f06520b9c35e836d10d213b235ed0b703ae41aa276cccd19922bc46638cb9072a13b409183ad10461fcc14a96330d7a490c669506d84be03443be80af0ec23b7c011906f1402157c67e85eb26661904069868b10e621a486f85950346418e002800f012921ce1b1836f06da4c7c86848698086160c9ff47618efa034412f906f1402157c67e85eb1c964ccc32086fd01e603a4194868b2dc6437c2c1906312fe148483685a310e621a43b0506d86c60d9c98f906aa0c7157c0eb8f230b3647241b18367263e42da500c25f035606dc86f8a011dbf3b9c0eb8ede940303cc025832914021a2a812cf131fb207bc7e24fef9ede07447b04fcfa11607ec78f4f1586624372057c18d015d39de85782389a5f25fc0e98fde8b3742140e890b8815f097c068877d1c9634bc33585ef0b3639dc92a83291e2a3f3c7ec8fb11f8a3ff429081eb150a3eec11d80af01d2473475f8fef1e893f3e7e781d1132e25fc814852103ee069c54290629f9f419c85c90bf206214841008a851f7608ec05780e9239a3b9c7b781a91f9d39de2cd8d2f0bde19ac73b825f01a21df4725925506523c547d590251f823f7c7f2852104022a147dd823b015e03a48e68ebb1e8205240978ac6a04b3eac0e98fd112fe07dc2908a851f7608ec05780e9239a3ae479f8fef835a3f3e0978af69cef097c068877d03ae07744cb925506523c547e7906d204a0b1473b90629f9f075c4cb81dd065241b478a90251cee2e9c16a8cbe9e2b163ca7495d501ed39de0ca81a91dbe37a411d8f1d04122a147dd4e4bab06392cad590c29c974e340e98fe887c70cbc19883e3014934be068825f19fb4ef467e8d2f03a607847e74d2f9fc6076c7e04cfda77a4efc0f18f148b371df433c84cf8dae1ca2068d25519fa034412f877d099e0b8c16287290b36418cb6986d712ce44ca267ccfd04be1df4a7f84cf0e52))) (q (q (ReplayFast.packedGroup 6 0x308c3919375184a17ae3ae85eb1841250e40086e1183e2fc4562875f184234bc82048018dc22fc44008c230e464dd46128d83179d20063708c1f158a12ac5f886c90bca1c8c5f08d2f1842031468f885d27063092391d0410dc31b8471886e10e4620044a1902b26ea249c500494394d2347c81548018dc240ac68f89da8e4705bc370cb691b761b84722903c8e0b1344270872a8dc336ec5b48d930dc21d5c0b08c831ada4e043828e148dc3364c7098b690dc238440b08c831a5a1e0c38246e18d9217943c68de11c291b26aa383a30dc21b2460f8b6902c2320cb6b830313e627c439146c987461b845b48c1f1b5e39046d783a30dc2307c6dd8b690d921d5c3728e5319061c1470a96d712860bc4aaf88010fee37c46c94e5387461b8481a8c1e9b5f0e8c3708b69183e38446d78e1321ee36ec722d3751b2638549c08d6c9b5f0e8c3708c1f0d921d5c3ac8daf1c2939067098deb80c65b5a681cdff1c021d64701474382761b9c179874298e705b45b546c9aa8e1b224ebd1e11c291b261d186e1183e37ac6dd8b690d92340c93f8e1313ae38543718d930d7e31cc69882f70e7637f645687f71be3588c6724c73860631ca364c3a30dc22da460f8deb1b7638446f883031b26045c6b681091bfa47843648e151c260b7c7c382f71c8137f66c98d6d02820b8c70984fd23c238543718ccb113248148ec88071a624f446fe4e4182da34c495f8a169be30e8c3708d0298e731ccb6b49439a622a1463943df92860f7a3a2c745142d37be643816116d91d163a2816d15bd37aeaa38dea9bdb1d1450b4b55827213f45aa4deb87461b845b48c1f1a5a37863b68daf82c21c146414d2d9a5a35b26c4d6af2611360e562923117c134b65b48e152462364a681cb6921ee307a3a2c16702c62b120e7c125039d1c566cc93091a051b863a286e10a3a410438a8d1f861623ca38acac5184a1c54610875d1a5a2f8238acac51a3e308c38a8d2f8f061c145f08c250eb634b69188bce9a3f17ac5624cf78d7e3e0a66ad2a323fd32e618488f298e7096c21c95f9014a40b495380b9076930e6183832898171b9c3728e1a92a72dac3af8b6c924f018c4a946e18e8a1b844934b55a9564d04b40492798162d543b689269817276c5aacb5502de2dac3af8b6d26ea40aa5aac16f14011af635e875d0eb6385a500cb6f0eba2daa4edc9db140129b6174955e8dc31d1437089d294d32db43ad8b6e940305bc5b746e18f061b84493c92713b705bc4bfcb3127f22c7a370c6e10f06249e0b7902b0e0a2dba370c0630eb61b82491c01b296523ce3b688e291e31d748ec48d78bce44b244bc1d921b52246a888e4a90e70fac05243d987fa0f622d9c4310b651d8604491648e8b17943b0887317e2248c493851d208205cc3a24879a3c23092439c16f0ec317945628b4111e623c481581710e8b0c0c50b872381164a9a38ac51d20811b2617183030dde14243bc86c924591c1618588e28dc305bc5b646c98d5a47ea35ece190ebe386a355cc6302c22d0230ccb6f2d162d022f2c5e516a917ae0318a6c8bcb302c2f2816f1bd517963c285e489cb1bd427245e5ad6a17946398b550c32347c54293c1017217aa30cc6191bda477c6f785e518e64c646f8875916aa1af4b7e86ab1b5d1af630c8ded0bca31cc98c8df10c0e07a48ef8def0eb25a9435e8daf0606362417b913a8d7b179463986191bda477c6f793191be21d645aa86aba61222b43fb8d892c4633522f5c5eb142d186630c92cc8bcb17945aa461996aa17ae0b68c0a8bcb058460544e58282146c188931109ca45822eac16d02c2285caa08c888b37058464442938dc61afc09282f923ee22ac456889b0fee1c14149870a89db4c6c260931c86eb12b402f8374899b121470786091a85121630394e4890746342b8918b0dbd0c3e18783bd11510f4628d826b04ce582434d96b6873709ac139435f9e02401c0db911c82af02ec216815704be0ed21a7d1d70e51055e05d815709363edc27084e307360e6426884910c32146c1a74157885a02ec78a835f0026055c271921f04be01c407b43b5805a03da1d0c0b70732418a1cdc0bb085a0f9c43c84e32c550d7e05d8021286a54ec05b434f89ce0e84216825f01ee00b4af442c986be237a14ac16f11ad0a06377922d09aa0b2210ecf4105023f9a0d2c97f034a075c2cd41a59a5e3ff209ac07d239904c683194ec825b29a472140d1850642c2031c06322fe0b8c068825f0efa04b439087150e46069418a92831c6a1b5c35686b326661a3434390ab01e6545c730880d11f104b612f877d025a045c283923f2a62489c21c85ef251a43ac09a8cf6825b097c3be821d266604b403184c322fe495417182cd01a219040699531026242ac84a831525060a542f585e50e4a1c5c91783450dbe224424184850916453404a928b005a051cb82815d2dba03b440688f90e8a425c82c8f931ca63abc868852121890a567e98ff31e061a1a10ec063098645fc17180d104be1df4a9881310d9e4b0c23785b10b56087426984e10e2e4a8c00590ab069e34b210ec5ab0b621b3ca98928d068a42ac44b85551f4e13447e98ff31e061752098c13104d106960528f150a2e02ecb6c412d80c604b438b87250bca17bc8e285eb01a209c4261917f24aa0b8c12f877d2a62489c855909504ce) (ReplayFast.packedGroup 6 0x179418380c5278230549c78099072a4bdc41987f717c253e45e786bf22a500a605180830052477c61140298146308404180032632309436485e50eb200a4b7e809917c21afc0e78bbb0c0e476417b88af24ae222460a9541023d073e051808300064c64612802917c21afc0a08c210d9217942ed86e30eb213e49e88eeb182900a6051808300064c646128c210eb21b242f28bf100522eec98488ab11364f541698bce823f1c3c50b40298146020c0019319184a30843ac802901061e1436485e50146308450b808300064c646128759018a5bc460a40298146020c0019319184a1b242f2954127d2305426a8be129f23b149918bfe8007020c8ef80a3171a000c0e78dec8007028c5c68ded0146000c5f88b8d0106047c12c8bbb2dde028c5d2808318422b1436485e517fe00a4202885125320dd208fc0a31846028c610808323c2309436485e5023e2eec8c788af106a2144014411f8d9217940518c210106478461287590bb61e1461086c90752345486d82511749000e0518b8d1bda020cb0e808301462e34b7780a318422ffc6118083000600a628f8c1480070d5436485e5072a10140518ac5095a176c09d86e509f204844928921174a017c1ba859d10361eac8f4882f0a2611e4014833725ee113c22886010c06000a051c0830d921794051811f0f0e166c2ea814106065be4b7e815925522db404c848b169614b41f684410852285c5af86ab872a4bdc41888250ee917562cd8083023e1bd456f459badae047c0e7d61d0105047e2cd8a1718e61b242f2859b142e020c051811f2df2050498c84fb081617545b681cf16de2cc42ed86e30d7e3bac5af93d11616093430382f720fa19a22ead6d70b37028c041811f090b1e14181915509165bf4076852c823f020c8ef80a301061b242428adf2daa2b7c08f859b1615073e5b691e1039d166e5b585e516da47845b7918f115e20d44288b5f0a3f10acb5a411fa3c22dbc1808b6d15be2dac2f285f9023e5bbc5a5411f8bb6101408f8b5f085602f479a44e5884614b2242d6d7090a020c0b096ef18d5121604187850106028c36485e523c205846438c851912047c63d835988565a5208fc3f32cc1031618380c72781028e05191df0105028e0418485018a028c5b68dbf2632302c3ab86c90bca45cc26a96d71b2e4c6470d954127b64fa47008dd925ce34d2051c083018a121436485e50146047c2728b40823f020c95493190d921794372835916de2d2c8b98d1309aa2d7c59892e70a3e056408f9263163d0d66272808281474c640e780a31b7a1d646e041cf96de1d645b540a3adae1b9498c917309aa1d5caa093db27d2340c0e78e191b32376c69b82e90c12028c418926122b235c20e7c7590e2903166f78485010603140e787590baa2daa062c083018a073eb0e8a1709ca0d62062c6ab018a12140e7874486b3058c56f41cf8eae020c9ed969508560d6456f8b6f16d62d2c5af89cf06122cc40e78b0a86b31d5cb4a842b0dca1b242f283590b360e543ab969507da45cc26984fb265a17fc23c88230d7a176c2ea46bd8eae5a541f684fb075917560b08c84890b020c24285d52c3a1af4041961d2dae25fa35ed6d71681175604186bd090a4c642728b6e890b020c35e93190d9217942428b4116da2dbc5b5878d1661121604186bd26321b242f2878522e613542ea8dbf1c2e365c70d91e3115e20d4b6b93191c3655049ed93e9090a38040518dd88bab45cc26a96b507da17942ea96d70dc645cc26a96b507da1e1498c954127b64fa438a86e11b6a59846d2471597ca37fc6eb92e71a651b8616c878d27aa479438a45d5a63213ec70c8dc102720b6437285d527aa05b47018899142e11e49f493e28d7b020c35e8b4116da2b7c3708b6b0deb58746f646e18dca0b6436485e527aa22643fe8b3105d6456458f46bd810613949ee96d7010612dc3c280c50d92179427d9695085605846318c8518b631ec16c85db0f1a25546448ea70c331b0c2f5d4a7295d1396b0e96d686b3058463d40c5826e04e463140838dc2020c60f8ac5018a5a2c61285eb01061b84062968b184a2b1460f84e506b103160418c1f0dc2308c062875b10f1031604186c90a162b1460f86e1018a0d644008c2509cb2f8435f830302821b242f281732826285c9f480bb17765bec60a40c58106308c5628c1f09561b242f286e11842031442e920506b205045f091e1184a24448ec8c1527a22eea1acd04101071b84041835916d2139449391e114d113964a9968b14010d661ac8deb02de1b2428580830eae1b8487b84e52dae1b84181814106b2020c3ab93e904be504c69881171ada364c6728e3b0212416c0cb81851e790d6604187570dc20d6416286f486b30d648f086bc86b3384c708875913ad020e04186e1052e274c30c8b690d9217941ac894316610d664e9835893e31afcb7d49dbaaca111a4e9c6e101061bd4391c77905891bd681590f681071b242f286e10a1640fc3918b6916da2cc404189db16d5020e4e983030282146c2f2941302b212a42488b5f12222dbc37a80830231276e4008b6f12871afc4a18b0b2df62d7c0b884a9142d250e0a093e913a51c8e0b7872290031dc427247238dc22da47098d930e4634c48f08e1505ee1afc6fe92de8e471b8481f8b6902824fa4b6b46e18dc2307c56288011286)) (q (ReplayFast.packedGroup 6 0x221e371883e8eeb019c250877505c6141c25986b528720c54a028161017f02fc64747758eea12cc229806709420c8c1908965110e39cc9dd8161187a06147f48e5d04a2569c6458fbf035e06b480c8ecd0b6e5232443c1091ea6210e0b08cc4905705845b6477585ca0c0c259806709420424191938b28261dd495f83211c7625948d487ab9f363dec7a98f5b030a2d023bac0670212128419184b312ca05b452e8185098e3d4a39dc1ad1f7d1bc63028d28898f148c98244a1821212dc3c291df05ca47ac08b84772d0a587491b81610bf23e9461d818522fe3d4a23bd6b52dfa551c232c0ed01250a4e26182e480cf019c6058b20817f31749fc8c6480cf019c605888680cf02fc605806708ca2ccc23b800314da13dc3c1877916e22dcc2ee829288ef12cc4e08b7309fa0a4c2ee85e116e22d5c57b87830a0a0614378900688cb02fc605806716660b8c5b984fd0526175c2ee85e116e22d5c12f878312ee119400193a926e5119657b818511ea23dc2598965062a402c04582f9254e2b82149c6e30e160a4c44c8ae1240a4afc23241118a76044223ac08d00fa01ec1634333827233da05fcc0b1432058c6058b210666302c57080bf16ae28640338b730dc6363444c88a3240a20ac3ba8b61110e05049e88b3308cb2c341eac2f7265502fe6058a1902c6302c5908a1915c202fc5b983338ef201d41718886817f302c590806709fa1b8c05f8003021e4dcc56286a3094211d423b93a91132228c71b882f240a1edc4218b430e72052c23283032476504c2ff84c70666126c5998099267a2d8440383d516e20fb49bd40bf9816019c443850509661b8c27e88f511ee0c0c9c5941328722ccc04c869f0d7e261c44c88a3105e48143db873b0e720bdc2ff8b0d15be02fc5b083251daa201c0838b7102961eac26396b31699302e03391df18161e1460a8b250dc6551c58d85e11b1a228c633882b23d658749ed800316463ce458c4c158f0a551c04991eb2c3a000c08b85f917c2043c7d24c0ba3be47ac00181170f0a551c5ff85f92d6a2f848918fa505ca043c569809301da5bf25f0cbe116ee17845ac4bffaa8e2fc6b0e809297c317742ef8b5a979f2b4c9b98ae4977703fca3041ed8bc24d42033cb2716ea47ac001810f096e019c8ea8b7a80cf13f4b5a954707da2d742f0806703da517a355c6ab15552e9635f91d90ff649e203aca6d138201d423743718b3a1a8c1b84b6d82da292a03ad4ad0d6a01d401e8ed1032648ca5b4c6b5022d2d7e28d8a85060e0c749e790c320aa07d40f581f71e66423c4249124969733ec6884b4183e63282442c45311092cc6001811702163e42276c3f9095a1afc2764b1f818e504a276c60506aa13b2585cdc71aee2bbe37291ee95bf0c1c9e880c728792b16351898789fa474a387d373130e11dc3878898910f2dd45998887168529b6685800294d344947158f3294073b9c85c8369216d280685982771fd126fe05280bb1e2a26fa4fbc01928f127ce049850528c526163718a3287b318141ec477b89ee13ec2f2430d8ef610d418644ff91ae0f2a02ec05b00ba2bf2257c4af09fe50ac04785231309276602d805d15dd275e1f889f693a7161cb4449538dce254a363c3e30d8d1056012841492cb57844b249cf860e5c12119c64b046509f6248827c8ecb06c4b22414f8eca053a4b8c0e912e119b63368a0292ff13dc4ec437d804a0df24b5c039259d2296175926880cf13e44524027804e019a4aac1b12395254e1769552928705f4b6e45a58abe1692493d1850e5108ce10282328307015c0c1483f894e20fa492c3cf041225f23c6c0b90f1a5af23b1c32f066221ca1a6d5ff06990d168b685c10aa90d068cd887882af2dc40ab8e1e855752b4196846f0d6a141c25986c325064cbc37487632c620d0436f872b0b86477415583452bd61552155c2ab00e9244636187691246106c48896c89243029421683e2922312cc35b85b10dbd22be9c08be49113382c69f4887a7f22c82442d19f10f3114c4d9850522da59ea3d5c4310f552146362922f22da4bc241ad2750df245b491795f082af2f946b993811b8502c60588156903707249de480197ca34e40cb8cea8fbf0f9405247ab8b6e57223c6c17d02fe08da3a2c4332c291c568c385f48e1f481496f40b5814a02d2287c50f266d1bd6b3181568dc3367c67781971a791b268878ffd0356412a24ec48b093a1b7a35ec3b30125113e22d844e8d5729f454193f9151519a6284933a8c07043c0858b228c03059450445d5821e3c6a2cdc5011a3514b68b195ba8a3f043c4b54377992631e4621837718e1144e1aa83ef105e4b5a1bbc59d06ed11e61aa83ef25551146b7b81ca889f043c65443d79e46488483343a987660efc2734375821e235219bd22926590b4e6d18dc31b46369c6d183f91b6d079625c86de839f02ec8ed411f8cd22214443882f1136483c1eb40c5834e3ff2051c07901ed020e216957e80530b542ef81bd048e07943ec87df0ffa20ac7908a6c80071b242f280830146000c014878725522ffc06296f92dfa48ec6118099091614b41f684410852285c3558c14818b028c0418029018a344c60a40c58d9217940518083000600a49548bff263230945f886e7018a2eec9738be0818b028c5f88083000600a49548bff0f0e4c646128ac50d92) (q (ReplayFast.packedGroup 6 0x14ac4948c0d012630045bf80f301d200b488a90ed07e64d5c8868367223a19ac2c8d0950d8d0fce88a91230d1a0e941f944438aea4c7a202c36f06d244741f9d2d122190bbe1ce852b01260bbc20283f3088644521f9d0c3084e03b42c883f31e65110e2958c27073a430c32f86650ca6448c88e91250ad64c92202c52b184e0e748618c0d01260bbc6008405222a03b42218f3316be0fce95e8b8f02a20c04881439d8a56024c078839d174e0fcc33d8b0a87e714ac04980f5222a303417791230bc20e94614910d0dde1cb401c8ed10a0e465a1cec09301ea445407880eb0a5630347518ea5184e10141f98c01182e552c26884e109c60e74397833b076e0e2a397c52b22461cb43974591982e309c5de8a330c12449447a956f211e16448b84b5f977a07bc0fd908f16be44925bfc52b1e0230045d3805f158d14ae049852b08825a52421c3cf183114ae29582ef1d463a9442185030dde1cacaf4872d0ae600dc5b6c5f70b92392a295c0931086140c07a852a96c307bc8474b5f87ba3ccc0fa81f920aa440c2ca83050b412d5e780900706be06a42b5924720a92d365118ab500b62e7a5a0c1ab22392c7eb3a808e91271b3c02942ef91262fc41774ac586165222272c059158912d625a84e4938f271c302860717710bbe1778093163e0e7e183839e963f2ef45f98be305d22d02535cdcb1ba210146f34a33946618ec89286f194d6181c3784a6b9c12182469e4a339c0a387c31d91250c1a34e24f6cdc71b3e0ba469e476f94d6017c52942ef91260bbc58f961d2552344c4f6825b21861dbc5194b1f98562fcc5c7813b17c6254c5e84a33912a01cc5169595140d1dbe06d80e11e66555478042ef91264dfc177876f2c3a27b658f8a3285df224c9bf89ed17e62ef41778b41a2062f8c5de8ba7032e4154b718e3b10ee44947998205211d2c2ea10835e958b016c66649ed91264dfc6238c5d15c227b412f90c311ea30f48478197161527b69bf8a4b187a2b144f64b319446059c55a4b1f819a3ccc58f8a31014e289258fc09d013e2ee2586c309065128ce5bf8b8b144203345194b0b90ee4152562cc3d18ba311ca6e92ac94d32e245c38335171928ce0508f329127210c8ef8892938f30bc5e186091839266e6098335180d224e4498ac7126b30ac5f98be324622f42449c84323be224a47ac1eb03de07c453448939086309cab08bbd25060c6c861824b174d17ae36196550bd5222e27c960c908717e4891882b9056303c2f08c2c905717742ef8c108f57059c5c8477594722e4c0b38aca8e972b045c48167145d1cbe61495bf18191c562ac96b88d6f20ac44944fd8bba17846fc44a18a7615242fa430f8ba21bea0c5c8fd075d01d67848d0103a23542033c0bf00761bf41878ea51d4601d40c58067022e39ccaf5845b0a0e51744cd9227006a0e8c3b081152c5e03fc80390e908ce0f1c8d8910d0e2600ac445912688cf44dc8918acf234d019e0c58075061e00ec05f80671f222cc4a2e80631ae6119c35b90c288cf03c4b83418b80ea0c3c05f8067098e2cc40c5809323a2119a03ac30f007602fc03a4319a2be1cbcb1f8cfc861f1de401dc0bf00ce0c6401d8b31061e47ac25090c309fa35cc35bc251195d13f618c80bf0076019c598830f23d612cc27e8b06894335d46bb825904be33fc6b986070bba4494891890d23390c3e187809308ce131c8e8446794fa355c02d80731e010c3e263818b861e024a01dc0bf0632019c0848f910e9600ec08b8ea31d4a00d4089962f031603fc8039233030a278c35b846719da177438a91228077128403380bf063204247c8874b022e097c25984fd0076210c803403b8a46045c8bd93b92b3e00ec8a592170f76044cb178af509a6565ca8044fd84be3a8ca0c8b5f0651128603380bf063204242638f9086331e1418c8d751aee1b8c3c18d73146622649028941160e1e0c6b989cf19fe47646a3431980ce1e1418c8003094e058425080bf00ce1e140848319022e000c3c183271ede13f44a5825119d913f603384a7017e4b949b991f906062c2a18cc775244e019c0b087750f060c6405f8785054626cc3d58c8d1916323c27e86e3199622649028c5d23b21afc4038c471fea584463e47ab87861414af58e7308a6146c19380350ec258bca33938b0e2a24d467e47758f06019c08480bf0f0a1dd42fc8f8b08ef11dc4a585df1be91dd636995fe88ef17742f08df28633019c3c2878302da20ac4a3894d155613f43718ccb1132481418c8ff50d7e4fb218cc5ff0c0e18145388adf153902fe05f84c30eea000c033810b017e0c6423b8d77022e0b946a38941160e0c0c0a093e928223e6a23bc00309ee0b9423b81612a8e5ad44e38c4918aa315c626961d08561afc37185e118a63bac627431985ca02fc18c87851aee35d437187831ae628cc44c92051a8e1b8c8ec925d100e33fc6288b1f1ac91dd617280bf0eea47ac5834775a71648ec24591eb1aee35d46a389410dc61afc25492bf1aca33fc30687391156226c4c38d8d0d3e357c355c505287112866479373191902fe033810909421dd408b87ab05c60c8c0b686ab02c202fc18a8321139e3e6c7bd8b4b048623e23d5c2e500ce1dd408b8003094204241918315064205b40b088f50f5632344438c8e8f57504c95f8e3b22fe1eaa47ac9471556) (ReplayFast.packedGroup 6 0x443440b864b06ce21d44fa43818abe0e8c1e083c7222a44340158380808f4494492911d0b02401c2af841507d200cc1d1897b211e0f041e39115221a192c01583670672203c40b885910ea08cc2d18f33008e0d7a4bdc41507d2083ca884925a00e105489283e900660e8c33d892520aa25ecb4983c1078e4454886897d13231964780497d8ad200ac0d4804306d25904a66497b87d2105433d85c9243200cc28483e9082a52d479991251d463a941e083b90f4a4454ae8934d05720f3c8818151171524962b5867b224a0e8c8e192471e660d8c0cc908f040a01dc1e083c7222a44341e7802b0ad20ce4407879b111a53a4780488d80820364055485b805a03c4421d675011919660788261111a0c6c120441587d2448c20a9673211e07649ad900689ff01142b185bd074653343e58659221a13fc1de864722291966408858702ea0cac015897b10ae062422d86a10d1e48448934415a2fe3c0489291230b7a0fa401983a3200e158c32c90550352105488e86430b2213fe1de8843222a24947994415a24a161c0d4912303b2423c01185630b7a00cc27f8f3304120624a6887cb082a44341de91150c8e25f220ac8112246158c0ba85bd07460cac20a897b10ae445422d86a10d1e0efc8938467242113fe0bf83e9006603ac109964b236a174c2a085490a96210c130868109fe0c6ca1b969f2205210e01c85668cb3448c80381d9211e158c89283e900660e8c32c911d06be190c42d8f330b220ef488a95d10d0a210a2c8cf010b22443242dc07d041e072c2a08d0e8cb3448c0ec8659211d011e10c804706864cf4aaa472f870601ca32cc3e90333083ca7e40018b0619942ae83670b4621b443787c91022281419c8f33000239c40cc43e987d2216c32c43e987d21cbc88a8659218600cc8038991223a199472585fd1ce20f1ca8890551e6644340f483670b49264632c83e90b861cbc0198ea31d4a15ac2c4866b1c96274473883b907921e940bf82b90dde0a1c39583e5065e475a1f4c72f222a19641f480332812449486183a31d463a948038e4b078e44340158569132244740da8367067256cc326499187920ee43d282b92a2253a44b8823e90b715dc72a83e88e5f196432fc3c1006519664c8911522461cbc88e8559218619645bf83e90cbe2d8482a81af0b061eec7388f33140a1f4c42d85a306ce2fc25b0c59529be089c3dd465fa2462644397868d2186447432c83e916fe197c07480312b2526461f4876592ce1eea397cb7f29f60fa2363c595044e068232fd125222a00cc79985adaba2210a1f4c5ad28420fa20ccc19903d6423a0fcc1f92dc6440a2d6d12307d23c0486187bb0cbe44542d6948f0bfa07a482a818d223a05dca5e87648b5b44948bd85ac8cbf3c0401983a3077a44342d69125291e17f40f4905504fe063488e45ada21a158478080330746063488e81b90b23596c202d6132b660e721f4cf0100662dfc86190070366008c1d183c1078e445488680e50ad20da419c8e4b10321e644f480651e66010c30a905485df077c861403380660bbc202437b89a2138404b85f685df03c40494033880a2e34a0490c30cbe4454803840505de00b41bd911d036a00cc04980952ad21cba019d0c3222a447433284051bd23ccc5c682ef006644341b38bfb1806264434586272a222d845da437b880a37a432f9115200e430c5c680930b220dec2d692151e66445489283e90ca6210a2d6cf33171a0bbc752866b0b5a49dc89281fb079e2ee45d18ac3034e05a482a8b8b04fa4f822c8c40505de2e3432f91150ad637a401686c71b9a42ac99285908d8f10146f48f33005a197c88a8b8d05de19ac89283cf2156425436389911811197e5b68405971a508460a91151e02401c011865f171a024c06980eb1e6601042028363183a44741af838b00ca00e42ba8793012a531442c807d224a08cc8474c1d9e6644545c682ef0cf648548929177079e30242038c18880b2e3432f8c15222a3c04177840517f6101c601867b06be2e7a60ac65f11eb03d4049465f8cbe50845c6465f9e02024c47a865f182a0e2c01c92c91c95305632f91152186401c0d98b8d05de15ac72595110b9217dc807872f97420fc45d1465f86c62e3486190070366008c0768f3313d21e4c3cc87c910b6197c88e855f140a19343978e4a91eb3c0447a91152186401c0d98b9f03660bbc2018ba091eb2e34049844301da3ccc32f88f52239302e10c8e3a97e345ec8864b8da2462e3404980f501d603c488a8f331e022fc40c6911d06de45ec886838b074a2fea5f8cf01200e0764847807d289602548928039082a44325c6cb7f28661eea5bfd0c32c16448a5b6c02d01e6561c725444b8cf2112a4bec3cf12f92d7e780910d2cb6274a519c66f2649274e012855d13d24ff432648f5a00e157c78090c30366008cb2d89e90f261e6472587c910b62814326872fa0aa17f4892465f8ad619e45b6452b93c2578c4e943f383d2072a1cec64329a50e061b3833886f3162495742ef812614ac606839d21860bbc1f98379174e0e04a109007036a069c88e94e920a90e0621f91152246570c1d2838122190de61ce90c30a563c041bc8ba706ff50840d9900686f33c04177809307e610fc88a839d218614ac60691232b860e945d3910d036600e41bf83792c9e401a1f9c2ef073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc1c283b30d0e2ea49db8729185a0a361e6828d0372446a1e6c28d0dfe06e488b43b3831a009a1d2c39d1df206bc769439d837206b48264397890e1b7a1c0ceb3051a3bfc77a845d19d10df602d8cd0867b0ae4272805b05ff1d6c66942b995ee1d6c57e428d9df61bfc77f422981c2348a0f8c75b19e507362c786dd112506566198c9b14a506267e781f103de3cc2013c033004e065485e90bf0c8a08a40c481cd051a40c4a4390bb2cde1cbc34490b90a4a28dc613840f07fe300c99e8c18839b06241148195217a00cc85f864501e61a240e690b8851b4db411441898452065485e8033217e19140c4868921720a3460783a50a4242dc61388a927b64bd2146c28d0451062611493bd00fa0622114c1951dce06549de8fd9004e06a481881b7045242ea0cac02700660e1417f82b9067a01540d3837d01e61a240ca8ffc86fb00b41b5d17527790cf6019802705fe0ae43e68385277a219cb3880f329d21a24ae8833d18323c4c1e78ffc867b06d4195c1df222d0bfe9de8027042a08a40d9c1b31d7e06e47ff41b3836a06cc77c42fda77a08a60308328842b5c340d981a71da5009e0198027045242f485f8ee70c8a0ae417e8689217225c410a42fd92ce4ef215cc02d25924ef2146d3f5277908a601983850702009c9de822912ce3afa114d3bd03be259c77d402b8ad200ac19c95b313e9062601680f3011d05d60fb81fb1e31018611194fc804f00cc01380610d12062485c90bd217e191c0e68174842b16b479141cd806606569eb8521184d05d67ec90bd217e42e43238175032a4cfc4408039267a42dc1b48c02832b42f42de93bd044a14c48184175a17a42fc85c86471e4603640ba4189806601843448385175105d610a95d1153d018601383a3077a06547ec90bd217e42dc2b1806121760db42024061832a00cc01383b3077e42fc1d18fd9217a16f432280611e460ef485b832b0ac6008c0ba81cd2062161ca6881890f9621ac40888570bc60cf434786a10dfa116c90890c0839b009c0ca90bd217e00cc322822900664ef401383b3077e06547438e8507463f6485e90bf0572163c03081cd077a42dc03e8eb5260a3dbc14687c5102e1e3c860856d0a560bf215cc223057253fa17ed47d0ea21cdc5d6428dabca59b413b90c12312429a0e6c32f10e5018685e86450b7a3a1474393bd00fa03b403090310a6245bca7f84e7057211d40a0955a832b00cc1c28027077e0ecc1de83a3032a0a340e68f12851b08540e6c1cd045310e45d441cd81ae288a0cac7cd1d1e0e141f693bd00fa03b40ca8e4d200201842de8fb10a620fa41e68880832b1f347478385277a01f401181df1d363a7474c91090ad2018482789e107d21f2c1e6881106720d941b5888113c21f3c40481f7013201f4114853128fa16ec1cb860b039a4bdc14b883305fe0bf4092828d1095018668394b7118e05043d7402780664ef40ca8027229e018485c8fd9217a42fc85d836f0046158c1ce886f10ea20443cb837d216e00e4ac380d310d2019402a804110ce3c8a030d14f0f9a01848008fff1ffa16f42ac858106de193443687c910b2278402a88671e2607ec1e7861080c3008c0ef9111222e03941b7855f0c9a21a443a80550f2e27a44338214804f4ef403e80271fb242f485f90bb0046158c04980ed1e460104232806110e911962c0839d15220d8c1b688192181009e9de807d070a1f340138fff08ca3c4c4ac92e91ff5009e9de81df222e157c2c080271e5e035c0fd89592212095c3f288710c9a156c1b18579224125661b689d2804f157c0ef80ed2b0e00d401c8f8b22120db432680270086219c02a48c7844a4ce240cc579216d1f069689108832b065434493bd00fa1f0485c90bd217e191c04a8c0f00720e9485b47d381ca035c79547c180660e140ca83818d122ea20cad3bd00fa0e0402181951fb242fc01187c0808f0a0c0234195870200cc1c2846503291f3688f81df20051f06232865f9e4653443e880618f2e024c8e680d300c23dba298c58703d208a4a6b87cd28f914ae0bf916d2c7d06560ca852b1e5e231c88f80d70f225342295c1df20063c4c4f081f701ae1e421f4d3bd07d2447c4f081f70a561f4c2dd880b039614c4114873728f90fa60ef90030b7a14aa02ac0551f610e1632e8651223d0e069de83811fb2400c7d888671e2607ec1c28b9687034ef402a8381070b088c19443818b1e418c0d042159e46015e0ef8f2e80ab40c40ef904e808f1b5c860403392f6508402383e912f619c40198ea31d4a401c02a80571e02256482a81ab223a15acb4c91a3070a1b3c24f802d01e21a9a02bd0070b8619c402b81a906be2d5c82a85892386459c9ac405592f6011c1f4803300aa3c0432f8215211e256482a9007077203c44b88f33103244742c183810f82033a40cc5c30ce215ac2c489d12d320984ab083e50c691e66389923280ab401c4bd803300aa415432f91150086008c1d183c7221a15a41b4833910321e640718064842b25ec02383e9042a544202ac04712f60fa4019821b0b2a27ac1cc865f00aa068232fc65f12f7011c1f49123124b24948bf9006924b469c2d1c215291d157610d8e60882b160478083a307820f1c88a910d2cb6192c2ae838d871a584a023c415284210548928033200e249488e804720aa0f041e38381222a) (ReplayFast.packedGroup 6 0x8048234425adca14643a98489279d081eaaa84252cc9080e103820320511076b1f87508837400c1048f1287f7412c76980d91e310ece1d990512052081478c43b3876636841008f308767422c1048f1e82bf3fec0ec908281f342140ec8ffc806f444c1048f2a80673ec40ec9028804f03e430b93d7006600dc85e802704aa10d407c85030e5a185c4d4864d2176195420d86e9083a184c7428e8709c21ca40af857b261618c460c842f180628dc1fd90b9077a0ecc85b415f886a03e4281872d0dde106c0198027006e42f412a86171352193485d865517ea1ba4617841d0c264ef403e822d045611040af90b48c2f10d4394918b0066009c01b80f9086a106c281872d0dd21bbc30990bd04aa4ef4146807d045a08ac85a86170c9a42ec32a8c2f17ea11040afc2f302be2e42326c6eb26ee172a30bc00d1376023a21ac0f92a8a10d2220c005005a1b1cae04435806e106c41590bc883703e420d868d086a1104049441b81f219cc01340f9806e42f401980f90c9a42ec32a841b006600dc85e864d2176195430b80f9185a1bfc8f090c117ea2f4cb23929d17c9193630b8381031a185c01391e1051918fe7b785bb88e2187a20dc7290d6a000c5e98ac9022e04347b740f9806e42f401980270c2e189436191e1051a16ec85d801b22f639849ef90b7206211fc0d88ee7006226dc20d807110a6430473990a70dfe03e47b745bb8b76185e8bf86168c3f11740014617804e119401386170e52462c3e94617806e009c01987c50f9e3984818819717ce2fa43ad8be28b77009c12a8623014a16c49b1818d04aa187431180a50b6248a43618617277a01f436b82a88a5b1624124824c807f00fc212863e8a4f3c8c81896e9008a5ae2257d4872d7111160d48ee686b3195485d40db81b23c8a01bc03723be00cc1ac8611006e1ca401380db12622ea412682490b2a462c2cd40db806e093403180370e52095435980270d5a42bc06d83590d1a09242ca861f088a00fc2cd88cd14451116222850924022b3a1acc4cf006d09560bd817f27790936b6993bc849305fc2e7834e81b7242445e8249118100de12a838101b600cc1ac8611185a095412691e117ea2b2401b8c2723d62f9400193c317a500de8f08ac9004e0a34498892f006e513c73c435984aa0e04013842304ab036c019825506b218446168c2f0dc630e45c8832917ca0c0435f8bd30a4a2fd21acc255049a036c0138033186e11942b8919527b609441f44255849a036c01380330c760954308835907d1095606d80270b1216840c693bc849b093412a83818612238a12ac24d01b6009c0198c3704aa18443268a3684ab063401385890066036c12a824d277a173c116807d0c6a149c29686d70f964b440479503169a12bc01a838084ab156c3e7825507d1093606d8033049a184451b85bb177d0936013824d084747840c6828da77a173c40d424d81b6009c019863b049a12dc293828d0846184451b85bb84922ea2211c90d0c764654296842306ae59aa146cbbf17821d645e1424d8ab61f1412683e881b7009c06d917f08c9036e06d80270066587440485bb0f9a1a34471830b08fe03cc8c5878f051a25223e6c18d101116ee01980db2c3a1f1412187ce8877173c2c485b10b6e01c400a86d70d9e0aa21d2c0ed03dd036e01385ff0066036c31383a5154a30e42dd88190d1a10ec41984af0f9a000c60d8c1117aa2b2cb638c0490672cc45be481981b606342ddc465004d0e9601380db0c4a00cc2ad87cf074a063432643a5a77a1f2c11389770b75036e01380db074a185c8f0881b085306348c589d4874b036c5528027101239840c6868d085210ec03983a517562e5c5d68ba1173e2e8cb768b9a9013009c3e9d48f2779036e01380330fa6185c8f0862310363984471830b019a11fc0c680db1d151f4e2ad87c504921f3e5d58ba70eb62eb23e6d18b2a060a323e5d3bd044e01f49f982148f8b2f045e1875b17791ebe01b948f011e01e40f7478f8c4a523c73081ef01da0634346468fa77a173c312868e8b37166c0d381af1ffd166e7d881b520991076217863b121a1074454859a8e5f4ef42e7868faaf6206a326c329046a08c406d46118cba198c88b45bb80e608522c3ca7514e61d6c538441ba76e106a01fc4b90b0e00fc2dd460b943e28743ad8a188b7712e4b2c80310b0d16b6116926c8b0f4edc944415fa5c2057a2b1c5630f11119623293bc8b030cac7ff4579801e072a06dc0db1e5a06bc78c41ef83de3c7c0f58f188adb08d419441ef83de41ca232c22b0651037e3e98ef701be3ab21d9c36d0ad9009e23283b3217a00cc85f8645004e15e461686ff231643022bcd6d1004d15b64db8ee68ad31d6c0b98b7688cb009c0c686868767009c0198385076615a4b688c2d08ca551c61345698766009c0bd80330d121a1c21a841f087215c405285ab2cf233542ad86d70dba0f0c90e885529f6101400180e11a4d156e51a95cd147114c65578aad0eb62a9a292c125114913961848a5a88eb538c69f44658eb630bc00d932c83e333c40f88cea880b2b1c565875b159905d60ba905103ea3cc21f4cc2f184e1d6c61643cda0a6412422e8f56876700cc1c28027006e0ecc1e6868707d203a4a198189177e53ac11d958503450fa61d98027006e2c7a1e6c3b329f6009a1d9c027006e)) (q (ReplayFast.packedGroup 6 0xce60198339079511166c281af035a3be20fac645217d01ae019806b08ce1114233803303ea53ec02a4467806607d41e5d0311da608540c6839c83eb01ac0198339088a0ce4a7d803300d60ce41e581a72002166c07980e90d123ff478a8f130a4207d436b852d200a1bfc2328d3a87970f2c222c0f30d190f36739948c879753ec85e93bd1fb200b407980e9078601f43448f150b6e1b5c29690c10dfe0ca46ba8071138639cc87343c381e6148485c433980660f2c13f406b80660ce422283c31da600c40c9807300d616cca8c43c3806611148188339073a15c41e186d70dba45ec1e684710005111619c8033079600c422281af136e45ecb26807300d6441c88d84b91ce616ec7c44445879600c44db90c122f601cc03590b7097239cc31f43cb879606bc0d6818d1df10f2e77381b1031a42ea19cc033277a01f419c9031011e085219cc033277a01f413f808f805a023c4bb807284ff08542228fd884bb39cc0354241a1c225ba10fc0310d86281455141ff8d860c6c3a740a9929a25ec4a387590ebe3e3c61540459cda2f0a01bc7371a8100ce02280330b4600dc8919055224a02a407580f504b23ccc88a85d304120f3c32383e71a5502a689185a3224a415403e917504c2024c8bc8039005a07a410983a3043e401c8868f011e6609fc0d484ff223900de019807d0b46011420e80a901d603d407882590b4a4dbc2e9853907ce46340ff8ca302f233ac670803702a20fc466c41ff902e0c6c2908d3913c61f32054c03300fa10740228093015205e40a8c509226e2b3a054c03322ea00b403e91790b4601140a84033815203ac07a80f10066448c82a908f1e66445478081d9200e06348bd911d0ab206c432b965b239100ce05480f101ea03ac022825922fe00cc30b885310ea14841208ceb03fe3282120c5e30352215c69c40a9808a02a4130809303d259dc1d19055224606348bd911d221a09fc4928990843f1ca4284918b08ce401a0f8c31b11c505e645981f0815345fc1c6825d2986057c01980930746011413081e910ea09fc45e80a900f24c14435811d0006117436b908d2242076480241518d8e2532054c87504ba530c0af8093074601141308eb50152054410f88cd11c65a8a0a8c2610482203c18496a28153185c0f4803310ea09fc45e8025008606a442c831b20023f1412088330ac201dc2df815101521e7c3ce88130fae0ce40bc8363052e0a7c8ca95791fd50976022825d071b00b4421425d90a621d4071826104ba297452f875f0eba2984ab08a6284bb178c436404584be011403e85a3012645e4046802d04ba1a1421a841f04b653fc440831b2826530212ec04500fa024c04680391d6a1a0412d936f29fe174c8b783cb09aa1524050419b994232943ad8ca681430c6c9f74045a2fe59dc33986770cea190402280eb01e2097421a88531152148465040458ce619dc33a864101260e8c45e8853071a185c0cd8033008a22f446086410b3e0d8c050438d81260e8c4b8933f086a21d401c838c8ce7097c049825b0ede1a0420f867311020eca3b7c25f04b61a142db807310ea1dbc539c31b040519ce04986410d0a10c41de815f00e619ca459d69d116633ba52bc21b042e296a502c4b900e51d36361874c93eb05cc5bc441d8b4655dc8be841c93a7286c0b58ae292f732dc5b9875916e925664ac897a93533a7c728497ba22e191488c441daaee10724acc6490caa447a467c31b0849231e078802d2acd21ee650875f1949178e40b865b0bc517362c4863b0c6e24342e692fd232921b62908aa690d73d847a281d91f15216606a8874902f256477b480f81aa185a3ead04b210a080488941ff8cb607fc84446c78bb219142f1d001209e06a477d45d9a0a2400c0d48efc8b4b1694889864522211696327865b223d167eb5c80730869066e30b803310ae06ac46340a1917a00cc2c188c10b3e21bc435886d0faa1f24022831b0d8e16940cd88331f8a178c14585bf00ee1bfc7f58179200a0a5cb23404f917a230412d83a30c821a1420f83bd009e057c30b961306da203c40b885910f602840db831b2002400c3e68ff90bc6176430740a1993a33240508a568bc740047e285bf0bc50bfe66682ff19a10d9e1b388ce88833b842208efc871b22f4019815f1182160c1b6838c92b33ff40d4904a92ab400c0ec908a926314dc0d04037806e412a3b7cb050ede2832027c04f068519ce45e8033126219cc1b68efa92631f0c439c8731d7d057e0af910892130d9c88388cf86de3bd21b3c36706d23be2463c0dd0a422972460c5590abe400245ec72d222d22a601986171f6a215c0ff855f1dc203641b78cc6914b443c7fe81b71ded224e774911a90eb3afc77d887383b23b8242bcfc51f6207fc789485381f2444241ed119210e08147964833a1023fe40ec90fe90331e5443f4809833e067429b800503251f368018f1304163fe221ac435119d106e20d81ab2232082479647cb833a067c007950c8e9b1d34b1391508f1f085c41e81a2806700cc827472d9ffe076484346c7a22e40042d2904e886b10d40d581b11d7d19ce88f91172002422477d904f0abe2552326ca970eb62a4a15cc2b915f5185e79786139e26076478f457b9dc23bf41028eac8883080476944359ffe3be40d4904c840710d4101905103fa422a21ad0812202) (ReplayFast.packedGroup 6 0x6ac8014001804e015c000818f00fa463429c808e804f009c803912305de000402b85fd0002015c10780272246449410f806102be447432181f5194633cc3068ce1041e036c43385d301ea0f9a0fac25f01b5057e000819900ad01860008057041e009ca7e94dd06bd015e8bf80272ced013e7308188804f45fc0af804f00024ef401381f5042e089c3974027809e4ef403e8001004e0e048f0863d0451009e000815f009e4ef410b802700ae0934111820700c24ef2126c04f06510926184875084531b0c9de8a5b265a589c11186f31035087e2fe957710ed085e2ca82270b4106260c483d6840f53740d9c1b31fb23b9c0db90ba82bf00040af804f20d907ce118832882bf013c343818d009e1a1c17e800080d7037c0358ee6806f082c01b40f98a6e14e42bc81a0809f0004027820f0f95013e07c9089009e034c07880eb01ea3bec79791110a42057c2ae800082bf010403b9111223e169410283cf01561e8c41c880b0832105c119836306d20e8c3e09116809f0004027815f043609820afc00102fa07bc027826104321d8c3c780f9223e085c87f873702be256411489f51c3d057e00081ef29d9013e0f78001258a03e40af80930002096c12686850862231c0278efa82bf07cc00040f980021574000821f049225640af80f101d603d48bf86130e5a255443980f906de0f3c2908e052aba37720afd17f0002087c124815f1c5a21d20afc72d12b209844aa85bd01260e8c0f48217043220cc103860f298621fc0af88132c25092612f825b01260934124859503de0682126d179231a003c49842498d0a10c4463825f009e21ca116c5211149087e000855d1c5a063400091c30c2621d44aa864503e6087c07a825901f2536c1e785210742381210fc1f3031a255432289a92386184c2c78261042e087c4194229928a2aba10fc261042e09f40ae89ee840f255430980f92ba2036454f41f384be096ca6d81ef800a546a0f5c509226d036e2ac948f012645d489283a3007200b42c840af8f222782047caf50651015602a8d2480d7036c85c405584520354791403386da1a44b0940258f361e4a000c033004a415402a911d00d6430c0d78b7f00621eec8bd8193221a14e43b2897100fa50cc88a81cb15ea0e8c000823e80d73c045bf91230f7645ec886918d00fa1f0c29c83f280ab00cc01290c300aa448a024c0491d9501560ef803f831a401a012c03300d600fc012805480af33ac1b587290d6a4cbc34f8cb1000633cc08793ab10761ff40b28c3f058a330494d8be4804b00fc012806b00660e142c4824902f20e048f094fb051900fe012803300ae1a34079803300ae1a1c012803f043e1a3a01fc03300ae1a1c346802500d607ac0478031015e066c0f785cf007e01ca0f7c20702a1023e9de807d011d07ae12a80270c4e186c31080a5069e0cf202bc033004a015ca7d81eb277a0a34016807d06520aec21d41eba9f611920a8c1ef2dd1015e01280330d1203cc023c5b700e50096019806b008e009402ac05519d6009c0b78af880ab18441ac90bc804b0f0c023806b00661904346815100ae034cae1843900aa00940f5817511c507ae0cd948f0749009681880250afa1f4a02ac04700661a3402b84392b86034c03583c30c8207a412682570fca21c40f58ed3209a0154297857d06da41220f5c1e904ae1f943c5822d02ee45fc2c04057806601ac02383c30d1a1904013805707024784146917b0672108c0f58ed3209a41241b6852f10de2044b0983a30f5d07ae0f581f3291e133c8404423994205bc57443398c8213fc1264057806601ac02383c302a21a344318057033613fc2118ed3209a035c78c94471396507c824951906da25dc19c442381c207ac34684231dc113fea4796e9288e220202bc03300d6011c1e1815110c619048bf8056845b3bec77c85590f123ab411681d51dc1093685e90311dce42ec021871480af07a49de822d049a015c76980d71e31015e27f80d700ae3c4a27fcefb1d7e3be42b18eac849b42f48188ee72176010c2ac84ae82a309340318150804b42f477390bb216e15641b6802510d1133e185926d291e07ba211c229065216b418188488787011c0358033004e1a1c4ac8ceb06d64cbc6588cf302ca30fca0c8cc1115e2be2023c0470066063402a404780d600cc02383850b1209240bc83810845092612a87290d5a1acc12685cf048209221c2c4cf06d705e423f830b14b5011e0198047031a16c42d586d70dba1b3c19493bd0b9e01f411594cb051a506415d9559055105d6185847e808f0634019868900d6011c1b580ed02ea0ca4542847e86d700cc0358027099e248c19ec2b902da218a19cc33d19a1011e9de807d0d123b9c7ec90bf0086008c023843901da197a0fac38503ea42f2023cfd906d600d47b78047274105460a8809280d700cc03583390786413c818865d0a5a166c4db84fe8a5b00cc1e19031209e197403586d709ff1ca427f905287870ce40358033078614b40d786110b36445c4db872909fe446a296d0bd21761954a4389b70e52430427fc6ff12950f0e19c94fb07850f2e36586d507950f0e19c806b0066399401683c3034e4004726865d0dae119c394900501e61bfc3808ffc878700b474290bd0dae1ca486086ff08ce03cc1e190b90cb63872233c6cf0dba1a9c1e5d2b700e5))) (q (q (ReplayFast.packedGroup 6 0x406294d50002085c675896d044601446678957081e443c77b836d2209088e2e184b9116a0e3c2c9812a842315b467c40618002508411d802b04460844030804d000203cc10b83292a3a05445428240847700ac111821102f21bf4030804d004e000411d853b0aea15cc48689cf00020ca4a8e830120de09a412086631fb23b9c86090b7214e09e4299424d8d6a0d42120d48319d508ee0158061009a009c0009325078203da10bc2170cce198485d42238422013400080db0aee025a10bd0b90cc6443a10acdc914d50846030802b0002009c2e1856b19f216248d186352472552c12685f280c30004a108061009a00ac06d88ba8257088c36f86ad0482475a030c04d0056000401385c30ad633e4a678589234618d425c835722ce17cc0308211011e1b3c0bd94992c9a115411b800500124ae4183812a8423000401385c3009a533c2c4802b0c6a468c1ab91670ad617cc030814580aa0312030c56b089601141f284d109b61384030872b00161a9c1e5404d828a03ac02641458056000401385c3009a096431d863706b6476c1c4404d805600040a294211176013421a4201842a0802026d675005a02441e383c1009905160158001004e170c2b58cf90b12468c31a96032989025e06d8e5503e900ae000802b2812000401385c30ce219ac337802b01b6025c0a283c7009a03a415c83290f9e54740a88a8502de4182026c073257612e40268386828b17ec2b9853b031e02a206fc5ef0143018c049402b8452025c01380010cd619c40fa866f01420f1c1c5814500020f1c1d180270cd619c40fa866f0c8200ac07b88628057037c1fd8fd92176280c01590b68143009c000866b0ce207d404b866f0b8617ec2ba88b501420516738906f034a0d9c17f40a18002009c338866f01ee0282054ccb3196a1d6c65740a1804e0004335867103ea025c2e185fb0aae19bc3208863042e037c293906e812f018c792800080df12cc35786de808f157c2574045865e0cc43ef4027847601140138a5b04221d3201bc5c9028a562a013c23b04aa01bc0228001296a011c01b888f04b205e4013815e806f011c022800104aa0964903958b002e021437780790141009e013841b0636413478c90470c9200da023c2550152011400094b50ec60954037817f008e526403c918b012d011e0228001296a1d8c12a806f0b9205fc03c828d00e6011c2f89157245e55ca023c5f7008e22d2146c435117501be000942100dd09fe3ac8d7680df0004022952b00de59cc02242558002085c022424d89a21384656406f80de08ee022952b000101be000856b008a17240bf867b296a0cec2fa87630a1201e42aa85af0b1a01bc1d883eb0892096487786d7245901be00080450b9217d4037825926dd01bea5a95d104c201bc1088057018a3a5c8898f2b21fa1cdc3d283b919c64d34a8a41458dde051210bc7a52a0e5442101c203042d08a6a10800084471b04120922e808b0004a10804483eb11140fa9030842f42fc32490ba84071944331911883eb11141ce8ed2831f489c84a839a82bf11d40af875d2d21057e69e875f1a8502ce330864f2231025e2f485f122ae48bc1cb8598808f276c02384d109c2025a03cc6ad124d011e2fb85c713b50116022804700f202cc0c780ef02a2057c07681f50fa9063e0598079008e011411d8239017203b41848301031d07d63338154831f06940c78667187e33cc5f28cc1134a32c20c7c18f217d05562908cea816701e40238045124207d40598a5b061653640a880ed0d161f54b3c852112d102ce03c8045008e018c0fa819b05720544101815f01da088c34587d50dae1b743678521174e4f348308155017602cc4d341f5847602e423f4079808e0114000821703ea03bc0a8820302be01e4114932f265a0c2c27080cd06ba09161e085ea8453091406242239cc607dc75040c594be031452e41958616065210bc045008e07d410b8a5b0616530210bc0012d42057c1228f2510c507d60228047047207a454294c0808f0114023825f04b203bc07583b2831f14843278cea81df3284651887b0eba4cbc6534047808e0984022804709ca22ea02bc05719d62974200840b0822337c66b96031999015e02b8413018b1d7453140578812297ca63840f2c06333a023c045008e096c016805707665554b3280790f8d011e02280010cfe011c02bc25b2d41011e3ea84410a42038c52e4045808e0114047805701e603a406281510476085c29090bf0cce34e202bc045011e00b406d8e65031e119c73181a71c9901160fa804704b229cc078831b128a176410b805701de01145a594131f75011610f875d008a05bc589421f961e05bc5df42178c9e148469c4215842a25ec3af875d02e62ac210ac5310ad227d2100caab154e1d64554406f8bb201bc40b41f5808e196400085d900de205c0d5c3c111e901be3278521154e278c0718ebe808f0004037808f01b619e4062804701d2054411d8329150a14847dd404780de036c023808e80df000433d867f04b6097c21a80270d920c6c1018521130229c406e802d00de34f439b95931e4d01be01683e307be1d4c2f6848909325464ad7806e831f036c0478e651d0a119a0afd03120ce080485f40c5a172031482540db8b3640c4a4390ba811f09fc10a903080c3475c97c405781e2205a013d0512232) (ReplayFast.packedGroup 6 0x1948b394c480cb16242e189eb0c6a55844e8403f801206a401f40578012000403280232842401a02ac00900025084a958e4a80a71054049404783fa59f200ac0e503ee0052019ce710057508472540158ca602ba004c0090056302c00a402b80120054013c22f065100560048033001200040138053016600ac00a8055119e19ec33f8641008e015ca88942100d6066c2bd80e92a32345c0d0406b914a038c06e8eac808f218c2c3867b0f9615ec41e81b7284206d2013c0b30ec6015400a802b001205f4000802700d61094b3c80472a2206240ca406b818a01aca8886790312011c0cd40c590c6161c0c4819329fa06ca059c01503c9015e7968ef901b2443a02ac02b00023c94029c01500560984013c001001200ac00a94fd004e50840d98055042e297a013c3c129024ca4b2a835108a64f3a00ac027002a38b40044015804e096c004821b002a00ac00080530bf20ee41e083e70002096c2fc83c1078e0e2ca1080090436295c0628179114a02ccb0c80cc80a70004013942104b6002410d80150056015c02983c1114a02cc4a64057aac2009c12d800904360054015800100ae03bc1e383c107163bdc88780db11d503be0298000818b508406280530782229411680b3154d014e1c495190345009e00480270067012c01592ba804f00540008033004e1a2c1e0802b0125011ea1081b280670054015800900021654013866f0c4a01ac004800103460014007819103664e8c4314027800200540159421036600cc0138144806700ac0008179237a091403540158066000400a866b0ec619e433d80090b1e00ac0be967929da53a4002800f00d6218ca108e2f0122235c22b81cc806700540008009005617bc0194015801253a400080150bf200242c7856b0b72011c1e38174808f000400a83c10bf1005600480150436163c000802b02fa1d8c03c915700675464a764015800200242c7856b0b7200ac0be859729da53a4002801500660cdc023806b053a080481792a3049a1caa023c009000200aca7683c12a3100cea7680150b1e15ac2dc84b902fa170c22a94cf245e014a015c02b04be0004004802b008e157407a80f129fa5444a108597033e0e3c4ab8389074600cc452822d016603364848ddc806703bc41e857b019a036c019404784b200ae0009421008e00ac0f99511031204c434580f30366063c031819a83e704c40009421008e00ac34580f303660e7c23f4131808e0004004867929d203da015c047000200242ca866f0056537c07b40478002508400480472a2204c402381e59cc20022098c18901de53f41034047826213940238008804f009c997413180025084004813102f217e404583c1078e07940d9804b2972165c0f8c38700e107962c7856b0b7253a40bac5970539055e7858c2682630004a958009026200ac1018be5139e0004a10823d060207940d980f302ea14840ab8c2683cb33cc6608c3f1962055635f86e70a4904c6000817d0b1e01e40aa876322ae04c20aac58f0b8618d428b859502fa09f40aa41b5a0063c4c1028fc4832717242bb845082eb42e47fe81b5221d05568d184550d9e1b7495c40e987460f1c01980cc81b702cc3249112819b442c79482052105032e5938b250eb62c8204dcebf1d6609dc77840478462238a015c1f30011009e004823125050026000802700560024312862301d2011c04d85ed14dd026e01580270012188c3128047000219bc07480cd019626c430e85c32452496c9ef4047804e0004004866b0ce205d406d802b0c4a544407486230cde19040a88a531942327c1ff8f2b221e3ff4825809b008d03a6015802700121894000866b0ce20554a10951101d2036c0a8818f93be53620bac155281200020aac02b004e002400086710cd607d40ba8328828f03a4b32412b9b9a37746f983ef1c09023e2438499294d002600481f1005501462e18589234618e41f0829c8013023c0048051004e0004114951113a2069410b80db02a9023e04780090056000437493750a121caca1086d7042e036c12041019d6a051a04bcca9089e043455b408f805647840048001004e023c90a821701b62be466080970c3233c42598ce719624f0c5f24097a6ea0902047c577264901868418f6108ba4232004c05100560004013806100120f0436185190002170c22385eb2caa4fdc31693750dbe529caac80970202475a004c02b00c2014400080270b86002421086390a6e238c04b81748013014400080272b6200ac0308001004e170c1ee8427001217cc2bb80db13be11fa004c027005618b48f080510002002406d808f0a7615cca368151031e325a047c02b00a2036c08093750002009c2e1812b09661b64ade82410006045caab8663112626aa004c62d0b8615dc0044061805647840288001004e170c2b585890c720f7403089e50706459c2f993750012023c02a94be820305fc0a8895a801305ec0c98009001a099c31491d72445018601380010b8601442c48639084e468a028c02b0002009c2e19561061218cc317805100c208844e885f50202096400088b513be01cc21a94c0820300acab0800100c2009cb5d89d104b218cc22486c303c90186586802a80a3170c0bd8577050d0136080826680570004a108061009a00ac01380010422036c4b8805101da085c19482350c7602ec120405182f2)) (q (ReplayFast.packedGroup 6 0x2cc0b6816315b500ce011817701660c8c166805500665a54a2e91df000603e402b80ab0326027a055c3ed145a3014601842b0dc61d6401396f517f9015e19180b302ee008c02a803301f25174001844d2d2a0fb428882cd094e03a40b38057024203bc215819101ae043498a8759107630641aa80ab251d06465e9889d179903be51b80ef144d059e0748323016605dc0118055006603e4a2e80032d2a477c51c8c2d0856306c302928f021a2f52074c323004600cca2e800323be0b340748c0481f35174001844d2d2a477c5fd8b89181e304451784a50eb210ac6048355268e2f72019c0552c3a281c02a81772c3a28840598a2f004628b42888323059a12b4090945d23be344c0018a39146211341aa8a270066035c41d881f01571cd4423405580460c8c166945d00060154055816701f206420c9cab901de2b220c8c055013d059e02a80b3158102ae02a832328ba000cb4a83ed0166344c560809f01560cd42528ac303222ae2055c02300aa2afa04fd1df15950156191945d00065a541f6802302ee0b3402a809f0156059c02b40e998062f243ac888680af2e445c38b810eb2015a055d1df01a605dc3ba409f81a6064a02ac167064602cc0bb802328ba000c2538d1300aa477c5c98b87171629a402d8373103a169c98a80e880ab034c3a540238a3a0b3402a8023013e02ac0ca832325524f6c50d40ab8646477c011805527b6287204fc02300aa0c8c9ed8a06804714741668023013e0654011805502c64aa40bb8ae2813f008c0b1817723be0154572402380aa0c8c16680ab0dc6008cb4a84b507da027c013875911325bfc561409fa5522b22011c0ab255205dc0598323059a2e24607945d0eb2000c0119695096a0fb4604809f264e22648e986a3179502ae02a92a902ee02cc1918ac12d2a45cc8ef84b507da13a45c98c2d18360e5404f860527e220c441295ac80ab14741668055033202ac0cac75900cd02ae0ca80aa83330c8c8ef805527b605dc1fa419582da0152055c17725520c8c9ed8a4d02c201560ca92a906464f6c166969523be12d41f680ab146228e451b86050dc60152055c3232d2a0fb425a91df032a4f6c0bb82cd16ca1b8c0cc8759004e2264b7f80aa833305dc95487aa832b02cc0bb832327b606540b681611491065619193db032705dc059874a83231a8c9a74177896e47540bb82e4831f30446c78d63270236ca0bbc48501c905d65ad81458eb22d62098c6a303d903e65648ab9157e03be3ac80d681d3129c288844d17922f145e683350246016c35f848081cb02cc04940558eb20152013c759004d035e27c80d681bb0fbc287882322d1036e19a810b12fe1ecca2f40d98e1a4acc98a40d7866a1294351939908bd033e954816318e1033641085a8818b132438640b38a023b62057cc6f0eb231c2055c1671715008e27a8022806f2d7427c959116de0e9c971803680af176c086805680ef17742f08c7480d71cf439f86e30dce1afc6c040658dce0a9a02bc4f92736262c8f384c5113e1c2a02ad6f3004d014e02f87a880a34794b0640479ce2504a021d4051d0101063738d88806700cc513403f8d46098c9e340378d464c5441b8b5280674c5450b40278bb6222a012c4f32561008e27c85e4802b0174669400180120004011801504be19c433d9125223a00cc02940158046005401282191cdd009601180091e0200047998027001200047518ea5002a008c01b908f004a00ce004800100662c2a01bc5c9041e03e48c185f50a1200da012c0091e0200540118f33007e4494012911d0082010c88a836f0466206402b4043815e008a012c041001200042b5924706c606648478077040a02bc88a83cf00ae0094446403f8046157400a402781b206ac88a402380123c0400090c306fe002400a8023004e3cca011c03f0c82002486180151e02000406b8047224a07ec12b87e50f2a014488e8b5f077645ec8038023008627a2028c041001200042b58679222a015c1b18369221a0f1c98f404781ae01043208009000219bc3359115223a0dbc02b87970fce07e412b404386c6110a01fc015004e00248618f01006644740dc801500023ccc021912516be15d401f84152306000201fc009007d010e00485fd007f08a47254033801200547528ea3039900560048f010002415401f801504b6097c338867f0cf6449488a911d036200cc79994b52d26011a019c20901b2294a00ac03f0c82002482a8f01218606b400a912503ee27843e487e301c2095a00ac00920aa3c0401f90c3002a44740d68641000219bc88a80e513fe00cc7994015835a0024000866b0cf2449400a9114807f002482a8f010002015401f911d0362014489280431e6603ac02940438362010c00494d1015e1f4488a879701b20dbc02b405180a20884737405180123c040d885830086000479980af222a03641b780570f261f240bb80cf03d25444847403f80aa00247809055000201aca5a803f224a5a4c0579115008f002400080eb2842159c049900700720e8c4be910c807f002400094b5211e15ac780822100ca33e401f83dd00a20cb402382210636256c9b1406b800215ac02a800920aa3c04799806b224a02bc88a803f079e0364104804300120004a6b87d10f2e1e8402b80ab06d201dc88687bf211d02be0d5800080d700042b580552346) (q (ReplayFast.packedGroup 6 0x147411880ef09e204fc12a86bf27f207dc4788b4711561b8c16f889b08f6526c013870900060934a248b3c84ab03bc594817704a903be0778b00827f147411884f1162a2bfc12b813e813f05bc04f427d96f62d24593890104f90a36278828727f22d1c47486e301ae11ec00142878d7e40b418380b904060fb44708b1701ae0bb4373970900050a0681683070172080c1f68b3716522f944728b1504fb326406b800284af2c5c16c8b2484ab13c459b8b2917ca2ce458a93090e1e22ac45880031136219445f92cb249a2cb434f846b1655087e5bd82df164d07de17b82e9169107d65918b7927f22d12077caff16264fe4581409f83ea03ba028c2470bba014404f8b66827f2c9c09f8b2482eb14744a48b1316121774b0683d9113104fe2ee805080af2cdc5f28b3916022cbc2ee82470c0e015a077c9cf137e03bcaf5831d006a4a9a077c13f000605d410f82e50eae07dc077831d0da6501447795ff04ce17e45f0829882eb273c0ba413f827e07d60a08303257e4e2ca0980ad064607969c98a3c827f1b4c09f41758a3a0794594413f88b6045c28e89cf027e07d40ba821f85b60b5458b41758a3a04fc172875704aa3e2c0fb85dd01de2c949fc817483ef07dc10f4255894236e4a108269033e09cc7ab8aeb032e2bfa0fac757012e147c301810f1a8a07d209fc13f1651093658c8b5316564fe459d415189aa48d2023c311008d014602888f0809f013c0a84245832e0bdc819423d9cc253f4343423b85aa07b211acb01165e2cb430689d681af0c1c9f080d727d108ce3b88ac482330b840f640478232011cb4d42318c8225ea04bc45b012d040603d8100842b1b9c59a412b842a04aa117c759130908b60118c38845312e43a24223874207ba037c6c100dd088624b827c84370f1c2214219804658d210bc5171069084624788508207173c1544017802e040a104c6f90b81081e86f8faa840b0b8c1404203808a0ed495341fb9c760674094930083f32de417b8b0e8013002486141f7968a0ccc5bc41f582de03bc5aa804102e907ce26688891c4503be5a380ef169107b63ab800883cb05bc09fcbe512f62ce40208b00827b0e6421080b724ea04fc09e916480cb0bc403240e58fba1ed2014c407005102ce05980e4839b189c56f41b58e922d0a0d8c3c5076d06a65c28169157904c6098819b82e205bc50941998b2a1a2a0cac4390d121a2c2d588d68327064c0b781731475064e5668171143d05de17682f1160105d6618816f16f5059e51280c7146105760b28f7c826339fc55e40ef8d7e1b8c277898502e22264451920510ca201c4788739249a05bc59f85ff1676284c21380ee823f03e4a738b9081f30594a4840ef967e2c0c76d8b3a81d32a5c02f8a6081cb2e4c0b58a3881bb090c94040d789aa122c3c640cfaa2605cc0b78a208187033c0b480c281ab059456440c5818a0a3c56540cf957a059456b40c582de2372061c16f170902ce0b2856e815f02ec0e7849b02b9027e304805787fa047a02ad0db1e6e428a01bc07d083900ce43380c28047008c012c323062a238a011c0b306461474166817723be008c012969528ba0fb4001877b006602fc01b805502c2015cb0e842b013e02ac6b58e0d021e1a8c2ed939b1316479c26293908157147c46a8b78813f35f471183751c1d015e0128023013e015619180b302ee477c0118025006600dca2e80032d2a0fb464a813118ad00de63c816116b900ce191945d2d2a0fb4012802323be05dc059851d059a02fc01980d327b6587421580571b9e37946f18d5d1baa176c1ca8161006d00ce0598025064651743bd80032d2a008c8ef8177059a00cc02a809f82c6058450f405587da294464a8c7118ae033c25a810f0d46324c64085db072a0eb441688290f722284062814a806731e40b18a9a804b0c8ca2e80030046477c6188bd70d4602cc6098025180e20dc420882913365a541f68d9a804b0c8c9ed80e480470c8c28e82cd0066015405f969528ba0fb4001809f026e008c05586e30eb20094b0e842b066a113427d81ed01ba1a8c6b3402580660b3428e80bf01561d6402a832328ba000c04f802302c25a541f68025096e02bc3c08a1a815f1b8c09b8335089a13ec0f680dd14f502ae019805506465174001809f00460584b4a83ed004a477c50e961d08560cd45bb85df0756208c413882f23ce464c9cd810f1ad1008e019809f026e0c8ca2e8003089a5a54166851d017e015427d80250046477c057961d0856035437187591ab2374c08780aa81ab477c0118033013e05845a840af889a13ec53c8a97021e1b8c3ac8a951a262a3c055c50f0f62052a04fc32328ba000cb4a83ed00660b3428e80bf00aa009401191df02ee015c04f961d085602ac3ac813118a502ae6488c5506ea31fa04fc17723be008c0128033059a147405f805706465174001969507da01545208131149d015e52380af2c3a31b202ac03323be02cc28e82cd00ae015405f816102e9015602b803323be05dc059851d059a01540334057804a00cc0bb80b32c3a29240b08a14804b00cc0b18033004a477c0bb851d059a05b405f8ae50eb22b8a02acc770eb231d2012c03302c600cc02a805706465174001816d1a2605dc56e8335094a0094ada80d50a26208a02bc03302c6008c0bb803302da2b6202ac03302ee) (ReplayFast.packedGroup 6 0x33c35b8b8e809f064c06e876d11c6013c28e813d05b2049c0b286e501ae1db447182e7004e2364065816f15aa234c56991591222201443280ac81971b94013851d019605bc5838ad515b645649a088be824f0c540f640dd827a05940ba816501ba1d6c0139492815b2b6c0568ad8809f05940ba804f05ca147408c404f827e009c0ae816501ae14140ba82d90272035c479876d00364cb4259802709e214740b78b0715aa0c5402740d782e201ae0b2812702ca01ac06b91e103ee018c01381f9039e32520fcc1f700c601ac3ad819283ef01ac06b81f702ca5a2c01394930eba03e20fbc0d723c201ac01381650297052c64a875d192106ee8f08d7a80d705940dd81f70ef2035c171806a8377009c0dd41f781ae478400184a3004e05bc5e78f9883eb1d747cc414b8ebe1d6c64940d781ae04f2077c0271ef9035e0b280d70006009c0a580ef11e60b9c37284a3004e13c428e816f160e2b5408786a308c645620a5c14b039e009c077c19300c603ba0e7c0270eb63e620a5c1270296018c0ba4177a7f2290a06bc13d022e05dc06b8003004e047c3af819302ca23cc184801b0eae4cb4013851d02de2c1c568810f05a207b4315946d1c65064e01380c482ef04f406b8027023e0594479830900361db49968003004e052c0ba817703260b440ddc16f15a5064e013816f14da2b4a0bbc0270c5605bca3694a915a105d601394f68297128c013816f15de2b4a06bc13f01ae03e601380f881af1d7406b413f81ba04f6013815c824f009c077c16f141103760b280d7004e14740b78b0727f22b5206bc0271f31032e01394908163009c0b7816515b902b620194a2813f4eb440640698db62032021c3070085009e0b7802680cb354c3ae8d4e80af0a4c11d4051959e392a013c057060623cc032817100ae0b8c028851d03da009c16d8a0e80cb0144013806480a3015c18188f300ae01a417189c10ef20144035c2db14d901a60348027086d01a60b88051004e287c371847b000612cc50888b711720b7c02b83030a364e2c03482f7141a010c03584d313e501ae259942a80d31b8c99588ab1136261c6c6869f0d56285202bcd1f00d2015c0358b4911ce1d743ad8b45168e1d542b2406b80ae01a4028851d05a207b4013875500c901a6013813100a2000c01382d10272043c27881710326284494d88050f6e052a032c51d02e2182a02bc02702620144013817103264fe45084051804e14744a0404f84c60b9c3a395a9287643a2013cd1f004d010616d81ec805316dcae1402782de01040148757004e097c031851b0a3a013c18192bf247648f42458491279e0ae40c2805116722c4c0cb824309063eb2028c75b166e2c4417b80dc809f009c03180290082013c052825f09e214740288b7b16922ce410f826300ae035c0018f650946342202bc063043e04e45bd86e516722c4c75b82b880a3018c28e875b168e0b4417281ec808300a401380630a3a05bc065402982de009c02780a504be00a40208307017240b495f80d70406000c21f8439021e093442f88ec808300a4013804f137e01040288b39162648ec248848b04be146c3c18afd279e065c121903a80a348ec248848b0606504c027825f00c6146c3c193cf00a2015c032860d05ee44ec738909680cb48ec245830311b62c4457492a70dc611ec0c2800312ca3fa47df81ad005a3b3202bcb01166e2bb4371847b0486061400189651fd101465848b2f15e60bdc782404180c603bc0208b7b169204fc59c404f885a013c24d81270161013e05d92090de901063c180ef04be018c278804f0082239c5948b470d7e27c4371847b07a62cf4001824d087216dc235833f00de08a49af404181de013c30684f102ee1b9c3ff806b046a2cdc45588b108f6226c432800324de529434f8040809f2cbc9fc8b3e8053009c12f84f1164e00a495f8287162900a646f8b2711c22bfc58a8029060612a49538b1d13e2022c58d404188d60932014cb2709e2009c57f8b1500c62c9417b932b1156498458b8257027201940dd889b2c1a175c46f825f00522c7405d842d04060c540274029964e2c5435f84f113e20f4c58d89770499009e0b789cf004e1c8c0148b2316f22f945878b4505a204e43738e7a8053009c39189bf00821d745898b4916722c9c47f82e904c60b4401481bd16ba0a8428488030fc2014405d8421039e5744246835b121a4a8c09e405196262d240de824716720ba45b38609041a065c57e4041804e1de4013804100a22d2459382d11672098c07782e900ae296413490f1062a43a202bc0bb05a2098c17484f12aba0934926885d0ffa06f4150405196922c9c1688b3901de0ba431d8b670c121de489d83152249010602880bb01de26fc278804111ce2ca447888b110ca493412684270972487cab4955d0b9a47c4271806928510146013863b01de1de4020860709e22cfc59483fd13e21afc8a08b3d07a610cc126402789e2027c0138141060612a495f938b02b6026405681e5059a05bc31d805116f22f945bb8b0f03f22d8c3ad942480a318ec28e823100ae05d40fa805116f507d617b93b482eb14741188174804f05bc28e81f50462009c18380b9205a09641408203051a0fb413e41f596f22f945bb875b03e9009e28e823101de009c5bd8b4916722c9c09fc21f02721b9475b8afc804f))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c5ef8c4b03d9065e04882cf02fe05ec0c08cfd032e41e47e28279049a42320cbc17f02f6065c14f947f03a23fe20cbc17b0302500a048c17f02fa02444fb8197287e0bbc94182f104b202f6a4f80bd046d0bc64d080db0a9a05fc2a389730c6e06f41788f7e85df065ca1f809101b615340bf853f0302267c2fa85dd0531065e4fb809101b615340bf817b0a7e065c4cf85f519fa0c7c07a83750ebe5ad44cc41978122036c0bf8197134255841828973131e091c0de831b20ce0b5448741978122065c18e817f02f60b2618d8e4a832f1ccc8ef833081230bbc2a6817f02f614fc4cf809104be33f42fd9629013b0b2448740918032004c461809112e60e4c4c7943f0606263449f80c9013a0e540cb895c872b05fc0bd817d1e2e3c640eb8f0c872702444b9817f02fa0b5c0de902912ba065c4c64091918605fc0bd800b0032096c67e809107822a940d2899907fe103c4ca954d13250cbe9d18cfc85df018c4fb424b9af6067c6ba40db81b6092c5e940db96460bbc62982a31ae651746b783110a061ddcb7c85291a9e35645e982d50272036c0b693d8862335e459182a31ae6008c5e9811713fa0b840b68a7f25d635842fc968685df0bbc5e9424b854635cc3bf824b05c235e2151cbd3004e314c0b28bd2816b1bbc8a840a583da440a035c2d51a99011616d8066803f0c0c65e400da90a0a8c035891f014a00342a5854f003e154c2a2853d084201141f180b51ce218dc8f0876d065e17d4172856706ee4384188811912950cbe28484ca854701ac48f80a5085626ec3b5969480d70294689832f014a247caec89ad137e034c1c99485054601aca8f895080d701ac495439391ee0cbc052891f2bb226b44df895e871f078c7f44387804602b21c2c7790e52462c67e43839fae3f9c13d8f4086ef0ddc3dd907703b6436a1c0c4b904be10fc3c185b700521a2c2e196c486ff1b9c35f812502760e4c3a141e586060792034c069034d0aae06b91e10556013a0fcc02303f10df6277956a86ef1eec0e981e121450dd6b3b8375203e076c7ea437583ae078c851418383063c1c76b8ec286e7009c033437183b63c3a1b7c15b01590db6179836b82d207da1b4cbf5059e2f4a1b3c18504a23fa21afc5d3057a260a0fec2431fb63f040fe8fac86bb53fc67e435988a6141404595c686af45d467e4015802a298a1a7d4f1185105565f98be3171e0554615429d853a0a1c5ec42eb804e2c1a153c2a717d20bac5ca433f8956528219ecbf5080e2fb2066c0cd01ba24d219cc33f0451037606e8256816b02f405a43338dc64cac39e8be50c0e3412198c9a113321d744ce4313ac8e491413443118a7a15142a9854b11a10bfe5d68ba90eba2e9a17acbd717a61d745e842f3972a2e3c3ae8b9085df0584591423197ae009c6bb415d82ba08c2066cac71686033459042df9452009c54142d99576009c59942d196ea009c56642bb96e2009c5644281946a0bcc545427f93820c4a0a2d39f13a605a40a2424b8a3a1d5c3b9803a82eb3d147fd845d200905760ba8a3f05ee0572118ca8914a20bd453a422d93da0bb41788d04841b08c45b8419185020fa40c8875d1861080e0b08a4a839f073c17b82f9188d073ead18c8e833f09fc6b9419185021d7c1f440b3816630a205fc2cd017d05d617c815c82d705ac0ba81ce82d728740b58b72828b05cc52640cd85a204fa055ccd90eb2337201fc0230f0a0ca4b5a83ed022e551c8ef80030a3a067c066803f021605840a280ab045a356c6f293811b0d02ae0b0810b01562f9409193c300a635620a2c1450156063c6fd40ab82160b6403380ab1edd05165f28d61270237e2055c75904962a14101403faa8e477c3c2851d05de0b64033814503221294055875917ca2c8c301803e815702ac5b34191969e1d645a94145828a2d72066c1af041a03346168c0517aa306c2ce83552a91033625382bb00be0cd40c8939b00a603344204191821a0644aee42bb980e300c5ed82bb179108366088bdd27862f2a0d7cac915822ae45658abf06e22b0a0cfc11700060cc417f8311094e05840d7819f041a08b602f8053066a11f496a420d9b5a36a46a4820d1b55067e25b87850046145498c830918d2067c16f41af896e1e1401185151b6631846a581af045a067a188cb45167a2cec1888b3e86632f1c55e8bd917d62fb4086832d8246014a188c59d08f10bfe7b18f1a85fb2f8c9188c2a85e704fc1688a7c85df04e45bd8b25166e1b9c16892631d6e573c588822d15c90b7e1fb81af9ec606ba15dc75924610aa65eb875917a50a9e17982ed17050a761438bb105e22fa2147d38115050a369188a06850f0a1c17482f717f10a1e5d982ed17850a066148c270eb230aa12bc13f04ae09f66e282d11ae9095e16f82d91a9909563bf8328849b1c6419441f7958e2b243ae8acc834f069c0fb965f0e7508d63bc8328843f2ef43038c26841b1d649b941af85be4d247b78f570dae06bc7c4420398e2017c1bb41f9860a1dcc194419f833e53f49e785370d8a58b436f41a783ee3b340d38edc83ef3bbcb2f8fe8839f5604646419386fa29820bac169279505ae0b58ae482bb299c17d8a4282af251c565413f83da019a09ed62305ee1fec9954127974a2aea067c3fd082628c2056c0ad280e39a46ca8ac68197047c0ab8b70815b) (ReplayFast.packedGroup 6 0x3b340978be081cb00cc8f0803305c6008c0c8815502de006401982e306420394011819102aa061423b8fe3012609441218f0b139e057a072c03305c6008c0728178830304240aad607041903968f0803380664254133409b8046099c34c940501c900ce019801901360c84913807502aa0b92072c0e513b90556913831500464a0c2378003021a043c0fb411b9c7e39640ea8e4681370c841918ff31f96489c0774033813600ca077c2771d923dea04dd1c729fe41ec83180930a820c8436b81a3101a026a072c14b02d2581a05ec1f5023d026e01189cf08fd02460c2847e80db32442ef8c76806700641728323006601b428387270a4658fa036c11700670064019891500da0c5447789cf012501b6001818505ca0c5494183230046016c06b809080b7008c16689dd00d900ce01182e506460c5402d963f0e4e135423f803302b5016e47e847e803317e4771801900b617e426187210e4a345401189dd28420b3418a90d3244a11fc001818500db05540878f46803317e425d8d1500b601b413485f90976345402d942101364dd426185d700460b3400c8dc31afe2d0c6e38cbf0212048c0c2825103ce1f643ed87f30fda220c1428d1102da273c9d34019803217e425d8d1500b6508404d93750a36130c39287170bae008c09c80bd04c602741688cef021206147a18e490b1502f601182cd17ca0b6465d8109030a0944af780e503cd027601182cd25361ffc9c0880316e22bdc3ee8651030a079a04dd3750986008c6138bf318562e9c0c2825104d22f8c13182ed1fae0c5c7f6406da6ea130c01182cd00ce2fcc17e8ac680b75084036800300b6345425d82690bf2130c19180230126489418a92830122273c14e884d03ee0bfc08681851e8d02460d482a706da2132036c5f90e4a1c84869405b804e016c0b2816f15a9016e0b285f901f20c5494180270986016c0b7806d15cd016e68a80ee80330c8402d80230032362c013816518b1006602d85f91a2a12ec0118269003237cc013816518e9006626180230032098c048401980460064048cdb1004e059463040198986008c04880192ac237dc05f87ff0e6e194418a90a88033562c00c8d208123130c0368ee3004e059463c406d8eba4fe202dc5f909860c8c68a84bb00460b346078c0d17da09a45ee826300da016c0f4956118261d74176895321e204ec5428b8880db130c0118c0d17ba098c19183170c56304c3ae82ed21e1016e5f6958b176e0066123801880ab00bcaf6401d830a407a00cc1bd20c9004e48c8fa91ea5002e00983230026008c0bf817b001600640c0805506420c54941801d204e3fcc855808d01be0f1c02d890b130252b406b405b82fe05f405e401d80aa004c17184c300460074005805b12c6098c089809b12d1016e036805b00aa004c18a832105c6130c011801d0016094412780910226026c4fc80631195026e489846f01ad0246131809b01be2722036c05500260c5417184c302fe06040c2827904ee258c03687212bd639d2036c01300aa0c840bf817b003a4284048807480b70154009831506420b8c261817f003a01b413c827700b641d47ae8091a34a52b408d406d82fe05ec0be81811fb641141988fac80b70c5419082e3098605fc0bd818504f2258c14f8e350e42433202ac01300460274009805b00aa0c04172405580b601540368013012236440be817f046e05ec0c0818512e220344e88ff3013705fc0bd817d1c6a0a2c7dc94691f59016e0368013004605fc0bd817d00b6026c0c281fd1302242c01381651275026e0098091804625a414a890680b70c54009405580260c540368013004601544d789b502fe05ec0be8961030a07f44ba82371b2218944dc875b12e2069a02ac06d0026008c2a6853f0bea05fc0bd89b500b62f942ee805480db0c84009405b935e2f943af89b4802715440bd801d001614fc0c080910026016c036945d18961aec139406d8026016c193806c80b70244009817f0302016c16081970a9a05ec29f81ed01360bc412682ef17be3fac0ec867d0531026e048801302fe060402d82c1032e07b40bd809b1c95065e16e82cf1399026e0bf817b19fa14fc2a680130f0617d202dc0130122026c0cb831d02fe05ec67e853f0a9a17ec1e081a500b6392c16e852113f5065e04d801301220c7c02d82dd05b624ca04dc013063601b62a6817f02f614fc67e96cd0be9004e048801300da0b3c18e91df00b501b60098091063601b40bf817b19fa566c1e08777063a392c0208929122e0c140bf817b126e24bc3ae831d1c9501b60bf817b00160064031831b065d016e0bf817b03da0b22009c09102fe05ec005818100260b040cb806307260c3446289c5252a26f4473806d2bd6245c02d82db01350c360cb877d00c605fc0c08091059e2f7c0f6830d2cad0e4e3be817f030214741c982cf03da2f7a1c9c17f03020b041c9851d0efa05fc0bd81ed06ea018c00580192745065e0bf8181058202440cb82f107270b6c48b42f185e205fc0c082c102f605f44b181851ff23ec4198c28b13450bc60bf8181058205ec7f5818512c5065e048817f02f606041678197049a0bbc7f581d90532566c1e0877703da0c9c5ef42ef849a0244167817b003a002c14f8ff9064e09dc0528c4b1f0d093604882cf02fe05ec00e800b030241e47e282771ec2)) (q (ReplayFast.packedGroup 6 0x250c1c095551d9e29da014d1e10032097c04b9063019a041c171802306460394054802902a61b5c96886dd08e2000c086810f0809054e346868701e653cc40640e5864603947e5409780fa025c191801904be418c1294097819a025401c907b06460abc15a82b3055a006412f82e30046054c04b847e815302a415c81090f9d025e083800b101a38a436b86dd0d9e16c42d5869d08e2019c28580030386082404b824303e904a67ca81df1ee1033600c825f019a0ab44798323055e0ad4159800b05c6008c84a906320f6489c03e802104a600e40a9847f0252203471486d70dba1b3c2d885ab0d3a11c4033850b03860cbc7dd82431c71054e03e825f139e504c076942e825311fc0628f990eb601a2090c5cf00cd03369138074814f02bc01f80a7185600fc7ce40a7815e00fc05394ef019a226409440cda40a05848c78b70814f02bc17d80cd007e30a40c88c270dc6482c45588b111361ef4563812112522f4416e883f0e0e332c001869f09d212fc22984b313661fc490e943902a60d1c07d962f014e085c60b40cd819a0b9401f8256825305845b9822f16e1033601f819105ca0332057c045007e2e3c01f8c29015e0b945f980cd05ae07b2057c03f060624a4029c08b0429011601f804500a6073c4fd8129015d073e01f811905ca002c094d23b271604a41954053808a014c3ab803f191a04641728315007e2b84628810905c2253c12f81cf187a06140fd81e700064c54351947283cf26ccaff86af03cd07ee12f8117006a26cc08980ff03ce1abc36086f70d39079e8578194839f00fc628825f188e323c62e8c3d039e0614121824510123f6a029c03f00a6079c6474053807e00cc0578303257e014a057c2e504763712029c03f02be00cc02980af0c7607ec0208d7483f700fc70e8607048e367417b8321219500ce029803f02aa04643ac82e500660c0c25492bf02122f9431d8e0502be0bdc3068f972bc207ec4f188011f65014e01f8e211c3e046417284a9257e18ec3788d3d048e0c0c0fd86e1064240e2022c045007e014c6ba43338dc60ccc45592611136557c1178dc2801b00341ac40c1801a0302021c00d008506560068194868b00342954337801a0cda1a0c00d11090cc60068340865f00341a24211801a0842196c00d10f1085e0068216865700343b04103801a040a188c00d07bd0c36006866885fb00349b142f1801a4d7a177c00d25c10bae006944e85d30034aed42d9801a4172168c00d24910b2600685ca85530034985428b801a466a10ac00d254d06be0068390831f00349514137801a475a085c00d22d901b6006915680cf00342aa4021801a0082029c2e100cd00fe01f80f52d6900fe03691eb007e2eb456680032d6a551c5f4843d2bba304c0918053180d00fe03691eb0006008cb0e96b50f0a45cc8ef9547085610f419484e9022e20ac2fc810b035e00fc1808137031e30b46028c111836133440f418f85520b740868f8a826f3e9486d8243012d042e55a8b99175630dc055c2dd110d01b68ef91eb0006008c055806d15f633d4085878506524f6c9eb8cd119b605849cd8c411076506454287fd042a330a036c0ab23d6008c145954700da2d6c09b87870bf22ddc5f082510592052485e4137a3d6000c09b810f164904de9ed8b5100460ca48f58003273620ec42287fd0f7204dca0c8a85042a2d1a09bcae5026e57bc592406daa8e02ac8f580030046042c3c2832927b605840368243150a0b4463b406d8f0a551c14580ab031e587403642d198de0cb462f406d8f0a4f6c011832923d6551c03682db0621063e8f580030046058408586410bf20b2463b9419031d0b262ef92251ee90a2eaa391eb000602ac5bd810b0046058464a89cf1a86090c14582db1af902ae055954705c247ac00180232c3a17e427e81170a3e3e2a145d2251edd02ae17091eb0006008c14587570eb24f5c164961d0bf202ac30181172d0d0b26145875727ae4f6c01183290eb20b84036d1eb000613dc011961d2d6a17e421581170c0600fc7c5830300d90a2e8f5828a856314fcae9429985c2377a14ac2951ffe0cac85d4295852a07740f190d6852b40540f08fe083d3074c75c41c7838e07a2145c2e101ae019a134d005203a07847f3421d843a3f62129c5fd049b53b434342278226045c01e8d18841b123c24a91b083eb3a247488e38838f11cc00181c703a2408c806845d1ea507a68528f6b08ba42620f3cc8b0eb232320ecca45059e4e749d2957515a5075616a82d702ad01de0068db90bea15342e1833680db01b45f08161105501b603b806c83775014056419f860a238a0a5c161029500668bf8018832f4e5c5924179978a009ca3a40ef96420bac55c409b8526130c8f080338046092a00cc0330986036ca20801900460c8418a8323013644e486d824704a2094c64b8a55195632bc65989cf227e30d40768f3a81370c8c18a83210986036ca208019004603bc6578d7504a2067c8648a5b23c2026c6a68d47215a0ba4145829f19fe40dc113907081df130c0dd829281cb03bc0ec81df0646039483b40ef8d520c8c86d81d121460396157813501de43e2019c0e5064200cc00c8023062a0c8c91381791f9601d40c280ef05063fcc85082b1258e056423f41798066039400c83210646489c17182af20f643e4077901f1ea6) (q (ReplayFast.packedGroup 6 0xdc414d414f804600fc0fc832906120d742fc8503029e4f9cad842a3a13e447c0eb901a852f17e42e3837a81bb0a5c06e80d3050908ce1198e4a85430a840ed81d720110a867e381e3212505c6069827502e251aa14fd58b06b90a5e06e80d312810a4eb058008846750841bb40dd85261e0c119803b04be5874031905f2ae2506404b917f01ba562c42a8e4a846700ecb0e823320bd0a4e49c8285954a024a13dd18d1c9509be57f8d1d14ca25e467f803f26320a94622426d887e47d2131c76b2659095e2038413081a0ff45e58a271792492c5e6425589660d32129c75b06f9093615f835e80af0a5c02b41c9839233f2122c02304a908e634d8238824305fc09041f983f200fa0bec17d0681084624a8210802f116400b423b938e00120ccc58f033108e615f830e846f08dc7218e5703c2393211bc23703ba078c74642379d36077c742422f846e08e41178eba8473077c0f08ebe846f3bb476381dd1df508c61cc85ed05b108be0f18ee682431624090412586720494b54832c845b51b43a642178b56019a104c2b52c7d07f634d86fa83f71da418840d1870603447b682791ef1034613b80d083eb00ec390871d0025079e01d8e931cb609e475440d980760b3435184f501b1079674a8e5d04f23aaa0dfc6972c7106f65008f7a82f3042c165401380263fdc0bc90fa82c7058c8088ff104f63d220b1c16321e609dc7cf4187a0263e8413b90f482f30a0c7c2416384f20a0c7c0413d89ba582416541258d5e11aa05ccfbd1e7a09ec7d7409b9d5e3af201dc0b90046026c16684c317a200ec8f082928137026c0928163004602e42618d75052625048f08141247a02bc9f484a9070208c46a38d5f19fe3594b768d568173058c68f8163004e0a4c011894102820c0c0ad80b9175e2ae40bc84c317aa08c442a813d173104960a6816281571afc09288ab015622b20b1c02320bd03e607c8c1707f2300207cc40d07fa2ff206ad667285d00ce0198ae301f22de498c82ba8067035450d803316ee03e45bc8ac905c20794011877323d64f5c9ed8b6b16b217e45f08b4f066a0d2c88440d582c62b22019d1df01aa00ca07cc733000902ae425835306fd0016002800301f230bc09c851d1592061c616819101560a8a0c3c0f917a604e45f280f91592001400184eb094630bc28e850d037a1d5c0c382c51cf1061e0868123089a1afc4968bf506d2098c17686e722a647b40f687f50ff21fdc35286a100321fac93085a70f5a213c45683a3050a0a84230887d0e82061c0df83650b0a14d20decac917ca05a49188b910e462fd2002c0f90272079c5c88ac9054630bc5f2851d037a27045fa8369246200140f641bd82722f9415180f903ce2e445648c2f0a3a30b40c8923117ea253495f81bd177d079e09c851d03cb053406540f981f204e20dec13d175104e60198115807e5a12019cc27022a38744fc82e116e2032c4a68033027200642fc8477037a0854175804305ce0c0c54283331c3d06f601680351df604bc7c54139822a032c4a68b7102c2347c02240338eae046401993fb05c904560658115184e06f470f81e500320c0c5428dc317ca0b5409c81ed19ed06f60f280190ece5a2cab08dc31a7206f461382d503da000483d908e83cb036c61382db022a079c18b81e52d1604fa0f3c0db184e0b6c28481e7027e1d9cb45803083cf0c5408ac0db184e0b6c941805b027d00c60f68051000200c408a41e581b6370c16781ed063e00049ad89e3200d073e86a8f7305063f7a0e3c271038e074c0e88e4c838f3a140eb8e42836b0c6403e8cfc823f03c494b40e59c7a2f42070d18b00b6508439840c788fe225410c803e817b3eec06b94e0813b06a45f9401f8dde007a02dd17f013a018c00c80050642130c011847f030a038406383c70e420b8c48d8323062a4a0ca568003022e016c05e81c6818f0c8c17180231f960c5494180c71c69038618a8321013a018c17180191236008c002847f011258fc3d283230e4e2da4a7f956128ee130c0c286b50dae000c02d811f01ae094486382a70351031e05e89dc813b0e1c002c32105c6028448d809d10c245fc9ba800b0986008c0028315280a099c19584c701c21c5c1dc80df123a01ec94b80c681c338d47f9807504ee0392050c0a100310016005800503de0c5410a409d85c60c1ca02826706460274190800b0086001407080df29e60932070c4c305c60c840058043005a273c183886122fe008c063c8c9020e25340c282511fb603847eb409d8642273c0498307280a0c8c171809d039e09bc13686eb250902761718861060e08dc0638239036a273c049891b0016010c0168035007245fc9ba83230986008c2eb872108e6037c00186350b1220340e382ff004e32ec677809d197d073e1718861060e08dc0638239036a273c0058043005a00d48bf93750986008c03a8ff304f63f4c0e78621026d073e31a8589101a054e4668152836b273c049800b008600b48bf8323004614e42a08549061a0c8436b880d119104c612f81078262041a0a9ca5d004e288a083c1b517e50386131829f208a0b7c0708eb881cb067447c829d03fa009c1168d10819b31446bb82f91a8d02a60f69122812f273c8bf8cfd06ba01f49c592bf02820792014c02300320b8c12f80cd012e00a418a80ef025e417c4e7923d2826) (ReplayFast.packedGroup 6 0x1b8c04a82cd00de57f44c485e10d3e57fc51740b1804628a416f8a4302c2284204cc099012a00ec011806f017e02c4013828d05bd02fe04c809500760b34037813b02ca254c51440b180de05dc5104099812a066c5154095804601bc39980bf146901be03780ef0e66182c50e851d0eb20a1409c406f81de1ccc03780dd000a1d64540406f8126551c07780b101de03fc08887330ab6010417281410606056c04c923d02120b6c100800b0eae144435f8123018a1cdc17b809504b607340638863030a01bc32684ad06aa017c99087a7105e211c26083da818b048c35f80ef01fe0444399855b00820b940a0830302b648ec245923d004e2aa437182db0402002c3ab85110252096c431818500de193403980c500be14ec2d889b31d82583c36f41298212002c09485d701b204ac50b4129801604ac50b811705220c848c581291e8d04ae16888808223293c3ad8a4a81ff03bc399814d0126551c2ad8165040503be39980ef002e17bc002875d01fe477c51a40ffa3be1ccc07780170bde00143ae8a7d00820b8c07f40ef80b603ba07fca19146a0a3c54540ef8eae1ccc07780050eba03fc377927d012503fe8ef828081df0374069927f0125034e8ef81ed059e041a037c4b90b6e10c436f834905e21a7c0378a17089a129c08682890fd21fbc42387ad06a649ec09940c795421d6c54e40c580760d8c305886300e6463402f8185062a3b02058ca830eb62a1a051c0ad247601c2050cc570eba3142032c0651a9902565128a71004e0572047ce5b1cba139a03fc0c5069d01c60ea810680670014304823b01621bc200bc09320c6023c855801701e200b483d897101e60254019838900e2146c02182eb035e482454281a1000a0b9c2488189048e03fca1081a51122229c32781d7132d01c6049801701e600cc2fc877720f603c4047807128420a9c72581ed0196060c3278667242a0c3a038d421034900ce00b802d012641ec855803328420c7410a82a68067037c0888d170c82005c016809500fe024c079897120f603c406990ab011e418c19494211c96069403892a9262e07b42908033014602840ee8f0f079e265c4e896e320de2bc410340a1834a3c741e780a1132d028e72581ed034a075c0e98f11079e3f94050c5c3116a019a019ce070232305a00bd0ab011e418c0499421002e037c68b80330ae617ec2e485c304be1e0cb0e86d7066e000413d81a301ba203416d87ce8067005c06f81112842023c84a9227039d005e0a885f9011e005ca8e8234802f024c00b8151071217e4a1090ab011e39ac0e380330ae61c64389871f1466053c725858b01420cdc0fb804101dd00ce0a8808f284212ec2fc909523be489c13580a104e603ba00bc151097617e4a10808f212a005c2b592150bee1de43bb932f0dae17240008233244e09ac00281a508de0814139864f0cce000c17a8f7705aa175200bc1510bf2023c049803301460ca4a10871901ee4ec405d9511002d028e063803382a25084049808f063a54740518183239a028401940c782a217e4a108093011e09140d5871901ee4bbc01c838b02560694a8887a5044a4afc40680c68357023c19441839c960694330906e82a305440d5809301d6023c193829704b217e418d928305ce0f9c002906307120684a8887770976508484a826b244e0b042378351071604ac0c188f903d105460d5809301d6023c19382590bf20c6ca8887772842425419d86d70dba17140a88227058e099c0ad81f184e6417a0f4d131225e192489541cf873603720acd011039e074484d412f84e60372050c1f102b2028409781e91d7507c60f88243025e3fba121cedf03a23b820f8cf45025e3afa0acc1dd03ae509a050cf4103a63cfa047d09501420444135831506460064049825f20c602841728d172842008c0d181590bf615ac136808e82b31724121408f8ad615d404781f1101a11fc0ac923d0916529a0f8c02d297203cc0f8426d8016008c0a0828b08fe00b440642438032024c12f92270076508413680d1062a028417281110016008c29c85c51cee0b2c26a814121a611fc12180bc84db0c5400c80a102220b9404990950646489c12f91c50ae617142e1826d2312086c16584d52c710bfe7bc81d11ed1013636e804d093d0a9e3c1814585fe1b441938323054e0bfc38c8145007e17e41e081a50cda41bc18680ca828b0a9c19182ff064e1c642fc83c1034a19b43c286d120de0514186c6650c96265c18690be861f265c186c1d71fc90bfe00b81758f0a02b207fc0ff0bf21c44af44017802e00fc82f40ff8e360f242fc406188e6000c1a8955700c207440ba401786460c9c01f8e6b054e0bfc18680ff002e006c23f81850f0608741288004861b0a9c19182ff212a0f1c13983098fe2045a17fc323235209cc15382fb8f061de4250826a854f0c9c1918cfc8183501406081ae85330a9c209841105323002153c2a7081a2aa41708a3485cf243499242bf8ace0f92067c2bf019e100460b403f8ee600fa15dc2bb129905c68aa88fd05dd02ce0b882db05ba02ca16cc2d907f210346b242d99aae0ff46aa42bf819e28d20c5c2132826062a153ca9705c228b20b8c17104ea29f40b282a685771dcc00242a1928e055c0138b7285370a8441941f98536184c0f181f8854f28841708a4e854b3ae40ed8ec683f3)))) (q (q (ReplayFast.packedGroup 6 0xec011802d062a25c40d78091062a002c016917f0642004c00b83c9078e003419180611cb6397403385730e4206fcb1c82e50a861a4c06986d90091019e00b83c7201a3d4c1e484730c3e408a009c00d06463f2c009901680c30184094922680c300bc006800b062a4e548d49227016e0184b178117079a3ad411489b302f101862348116802700341918fcb1e6e225a006c321001a005c1dc83c9058601f410485c90f4a03bca8e8323041a1d3c009893d09ce146c17192f30782508401186d70d1611fc2fe8e668027005c1dc83c9130608341e083c72842002c191803b0d3a485c08b801302c6034433394a70dbe085c002404b86e600f200cc03b004606040c8400d862a02dc00c918b016e01f4104800b00461b5c02580c7006a473498281171ce6174c0ce8171001a399c23f404b816e0acc157832300fa082448180230096019c04980611191019e05b82af0566012c191807d0412240c00580230052022c10a847f00c301f41048323007606140308967025a0ea2030c68d000a09447ef8fe30cae3f82025c00b0046146c24b93cd015a04147338e270052012c1954019a2fe0abc19182b5056600ec1908019002607940f38117026a06c43f84019855a0c8c98682e3004601840c8801902aa05b40b0816f008a0802030c2af056a4cd4191800b021216c42db85ab0242019c34481c3038a016411e8073260a00ec01180d100c2026c0d688c882130acc156832300461a1c3468e7100b20dba083cf751ede078c7a040b9877a00e4ac340979e9e3d9c0eb8f8c80d3551c00b401d8bba0072030c0b900c20a0c13b904280c33d6413c8f54807f01a404b9671063a025c016806906460c9c03080c5042a4d6c83d803f0da604a408340cd8d621ae4033409780d20c8c030832722fe01f404b80cd0222273c09180c5008600d4139810882470c8c19380cd00d245fc04b807d02220c1c8fc4111853e45bca0a40cd8f061de43b6878506460184193917f012e0c7436986db28fa033403f810305ba044412085dd200209e487140cd864641a40668111032d01c617082d7002101a6191832700c245fc67e406180d2005c1e483c702460c9c19187850f0604c43bc82b102660c74a0291f900a6508409c811700e2018209cd1a9023904ce18182c0826301a4a1082a682574cfc0d740698f0a04ac191951d284205fc00b812300d2014c36981f080d30c9ca8e94210f4a01f43ab9297015a504c30a806902a504aea8e8323064e005c1e391f9061104a608b846b0799048ea108097812e0c8c193831d23f1045616c80da812f025c3bc878309421e1418e82fb228e5014083c10720bd040e08190d8822308bc14a81b3037206dc7f187031fcd040e13481e303be430204bd1ab012e05d404b810302131e144a041038f0a025c0a983270646061410e82510f060aea04bc323064e00fc0818097020f0c9c191878308fe032c0c282510439040e04b905e81df0abc1d740d3851605e204ec10b0b26393a02fc4df0279004604e80bb17e6034c5fb805f17ea2f6455e84ab1a3e2fe400886bf067a094c14e89cf1cfd034e02f8bf501762fcc3bc8bc7173a03840c2809d26ea2fe4008875d002e2fb42ef901e813b02ec04e405f80be02ec5e380b703da0b745fb806301a5017e3c1805f020602dc0774103817604c2077c23300fa1e94077405f973a2f1c0c280bb17e62af43c1818d0b6e1b5c5f5805f02e63b3451583cd00c6097c00982e51c4a392a05dc077022902de02d82e48023004405d8beb022a2fcc48b8433157a06a425580b70206022c0214103822a2fcc5f783fd17f218143ae864117b21afc143863b04a645043bc8bf681772fe408a8bf30eba2f6435f891700222af40d480b717de13b425e83d3139e2eca05bc399084202ec05b94670655004608a8106801f003c00896248137026c7578ef305063ac206dc0dd01b5040608081df03c2400a080d11f03ba406a07fc02311e60642063cb6900161b6436b80c701fe0b9408b83cd00ba11a42198493024903fe017825c818f1b5c190918b0db2131c4e78023235211fc71380c7101903be9498686818f004422c80fb2b4d03160bd817f19f902feadc84e680bb005c8c5802880b310e40144015802a017454c805916a50266151809903b6078c7e840b190ea0a940f181d71dc9017600a805d00be0152052d00b014a078c89c409992aa0a8a01ec03d14750256011803d1555020608091b080ef02545ff876b0d8612dc8ef8081294e01da040d1e119720204011918b06b9020604a808113aa5bac8f08bff0ed6008c4818263232a468c1bc853919fa08ac0e440958ed65bac0ff408193aa002c3b585b505fa0c6c3618bff13aa16d42d7800b05d21dac17e8337010212dc10c842f0c32008c2148cfc810308ac8b8810301024682037cdab13b22a3202ac0552d0a286201ec095007a015650380270c0100f60378095013202c4171803b059a05a40b78a211472050418186e3110e285c259923b2716056c24d80bf022600f402a95fd1312178434f87f1145d0156277806f02d2288444c88a3240a21941ea833f02ce0fb4a528055145902fe04c806f012a02c40b4803b02de2884181814102b60b341718a39110e285c259800b017e2264451920510ca0f5419f8a2502ce010c1f88325145d02fe04c82e31472) (ReplayFast.packedGroup 6 0x392c0258045017600c428482db06e63a94751803b06261e64040404b801a011c02285ef01761424377801f028a392c1dc803d00960b6c0008ea3229a047a026c3c707720f048e8846d01f2121caf9822329160f9431880c88097003402380450bde007c0a283c100420f1c1dc8509245a392c3778031000a17a405d800b026e012c11480f906b6522a023c00d006201142f780050176002c284875703da01041678011138201e491686ef003e01b402383c10dae060a023c00d01760104179800303da0b3c00880471856012c12c811701ca087c04b863b0b260e64a45404b801a09841808142808f003405d804106d5011600680bb006233f402383270dde0dd439481ed008a012605d80dd05ea1ad402b80d71a99011e0068cfd064e49f201ec00d09b23a0c0474031801a14243b380772d164a0c185803d2d1a0764018403da50600f43b3807700760c2cb45905f0dda0b3c061403d801a1d9c284968b00ee392c018803d008b01041678010807b4a0c185807720bd00ee00680f1000100be0068f9103c6075c7d295111ed500b60068b41200d00a601f800d017602a2012c00d008e02b2011c00d1cb6075c7514021801a404c88a81d721390066027827c8027407c0ee90da801f0034009801919fa466403e9305001d00663c1800d017603743948021003248ca010c00d0e5202ec06e80132356003c342849d0b460dd40f682dd004612e403980b102d648ec01040239d6a55b2007c5b70b62003c36e84710072095200cc1ed00820b740ab4013801a004c00c825b0d0619dc39480dd0176248c0498eb503de530c1df841f0fe251841a1812f2ada008c12694fe804700341ba809903f201043e2820b06360a6a010c2cf05ba12e40374019801a004c67e80b90afe01f411b8e8f018a4c140498eb50d7a04bc1df8021036a07ec11c84e7057a5892009c00d0d02003c4b586dd19fa1fc4238807d2289003e36d800f0cea063434085b10b5616dc12f8012802b40840f1914280270034394831b25da002c0fd80730002004c1ba8099053602c439b80148027003406e82dd04b601f4a7f936f068a15248fd816a801f00340c68cfd00fa004c0079297045e040c36d87290b6e006406e4021856e5892007c00d031a004c0978cfd2c3a003c15b8e24801f003436d818d19fa01f40108013025e16ac2d88345046e3a3c39486cf0dba003c34480ed0872142c8318087134e139c11082bd047e53fa007c00d0db6063467e807d004216ac2d88345046e3a3c94982bd001e008a010c42d01a9003e006818d19fa3a3c11b800f0b6201f406286cf0dba1b6c21c808b0d1239c409082650042012407b4023801a142c05f400f8d9e16dc2d594ff1e960134007808306c1006600688150d4600640c2821d049e03a402a401983262bea009c00d006a063467e85ab0b6201f41a286cf0db60d5c8e684390d1204845dd869c801b45fc0068321005a0064049803b005e01d4009810f00060c5400584b3070e0c940254019807600340178321005a01d4009810f000602dc23784b3005200f490e86d700c1004e00c80250026008c02d84048033003418a8321005a00bc03a800b0076008c08680030032024c056804b0072047200cc03b001a00bc190802d00ea0434001802500260c8c02282e5003200f425980290d1a1b5c90e4045805e11ba01ec00d005e0c840168075004a004c1728059003100b618a802f004a004c01d8023002e016c01680ff0f9e10140c2804502e600f421c83c7023a000c0868052808b0094011801300b600b420280170bae00bc6148c2b0dc60364001811d23a2086a016c05b002e00bc012802d008a0f1c08e80d702c202bc04a4045805a016c00b8315005e0094009803b0046015415c8185078e047400180d7021e01145ba8b3305f23d1a016c05b002e0c840168025002600ec011816d057206141278ebb01c60f047ef402f806a00bc291808c805f00bc00b83c9078e017418a8321235646a408b80fb002e00340058323016e26cc25987f1295a0b2c108810b013a1abc0ca8db880bb03f48d4402f80160c5401a802f00970854095402f801a0c844f38035005e0c54016800b004602dc08b8e73244e46acb1782cb0dee11fc9dd84b3066205f404f402f8382046c0ef81d11cf900b6025802d005e00340058315244e46ac08b962f016e0b2c1e684d70249012e016802f00460c540dd8112805b012c18a8321016e0174006805f00b61b5c36686d9001600b41c680f3011201842b983c7239e06fcb1c85430dee034c16584d9009101860128013001a0c8c03a868d0031017602e80928097002c0118315016e012c00b8029008602b2025c0b705c60c54025800b0076008caff80030d46010c03f40538a423d22025c013001a00ec01183211fa6012c00b83c9078211cc0ac85210006043c0724043805a010c0d780c1028d012e17f8f50803b0bbc952401380b6012c1728013002e45fc01440138096018400583230046022c009942106420f0400e831501ee085423f81a70332575200ec01300960c84a10808b0016008c18a8215019611fc19183670075004e025800b064600ec011917f00260c5c12f8053019601fc00e847e80970c8c01d8023059a3ad404991a9015a45fc190801307820f241dc83d1030e07d40de80e705ca067c02540618016)) (q (ReplayFast.packedGroup 5 0x45fc011831b009e00c40078093154a0134003801b258e028a027d17f009d00c68bf8037004b024caa38007005a02cc01282a100620642027c00b01250136193917f005a0004b388036809701dc182800680930b8411d400d801a041a023c00d0201011600688908083003493e4037801a0dd2004c00d001100d600680408063003408c402d801a07b2000c00d000100ae0068e4a8053003451e4023801a33f200dc00d0581006606e824a802300341944007807e00340038031003203141bb91c70a7215042a48011004650cc009c029002607841c740118032001c018801b005201c401680108053003414980288023003400d8007006200641bb94ff238e17442e78249002230c45f382ed28fa0c1c03f401b801a001c018801911f60dda00cd17f001a001c018837500fa45f401b94ff023e58fc05282590002024c038927d003230c400882ed17cd001e01f87a5001a00c4003802b1d463a940008017046603c494b94090792002c03d914d230e006c34a81fd246500ae16782db0021001e003803f005600d401ec00d10b6000201ac071005a2f52015c7a5001a00fc018802a805b01c400c4007807e003400380170a1200c40708050800f005c2f8831b01c200f40058259041e062c1d78007010a4a0c505802d0022066c6a6402d806209d400680e100163d2c0bf82d5009e00047528ea320aa12c435382a9275a00b2018c00d03da01c401880110032038401a800d03da01c4018801100320b6c02282ab1a9900d600681ed00e200c4008801905b6037c01e956100c900c600681ed059e0b540188035008a037c17a4045801a1d5c0248728807b005cac5800a806b00c43ab80e1001a5584941822d0016005c18d8384806300340f682cf05aa01c45ea4023801a063c036927c803f008c138400b801a011c005801f0176417a005c00d008a00d4389803f008e00c42f780050bd202ec00585090092392c1e083b9004200f4029845320ae03348a6811f0002012c5e882572ca60132025c0bb05aa397a01ac00d0a1200fc9168705008e01142f780bb00620f041e3804b006a008417a87f1009d00d61e383c10bde02ec284805308e611ac68c8035022a121c15f4053800a02ec001844d009e0bd45eb8bc717a2144412b84eb07fa128c5e28b81179a02ac8f1404f801a02ec06b806b027d012e00680450be2002c284803f0e56063c91685ef124e011c0188005017601440d2818305ea0b242d7858d00ae4b641694047807e00340258047006201142f780050be202ec0058e4b07820ee4010804f00220b3c0008ea51d4600ec08f8971019e01ecae883e50b260aa2027c00d008e) (q (ReplayFast.packedGroup 4 0xcc8e684771f45004e008800f0176002412f8327003e00da008c00f0176002412f8327000e005c158803b01d60224045801d00fe0b7482f400d801e02ec004825904be06440af800d004e029a006c00f0176002412f8259032205540af814b014d0026003800906060042004c007002200fc1808013001200b416e807f0012004401f80070602004c01a804b001e018c00281f704fe045c001810d0032008c006948f0ca2011a00cc0170bd244d40054009802200fc00383010026012c06e80db04de091c004801905ea09fc00d4013808a004a008c03f0021003e01f800e803f006401a819080370b6c06b90cf0141003e007801b003e084c05d8007257a02b200fc00f00220c04010400f8176007c00d917f00fa54440499305011a4a5c0e580390002009400789050a0a11b424580a2804b45fc00f80bb0036544413080250025008605d8006803f006c05a95110082024a00dd17f0036005c0058031056200f400383c907820f1c014802b003e008418d80ad129a146c0a0915500863434a078299000100a600d801722fe002c014803d80d2006a018c01b002e2a94003917f00160134015831b04b600c4059803c809b006c00b8aa522fe002c014403193ee0f041e485e70282504c1188880805300b400380b3060605049c580288037) (ReplayFast.packedGroup 3 0x45fc05d800723c2003c05d800904b2003400080172a22002a000c00d001e02ec0048259064e001c89b81eb0a0e03c49128001000600440a4802f1ea5000e00680bb00120c9c00391370a0e003c1628259017a11fc0f5922501ea000c12f800520be061400980e5021a3e6455981f7024d004e7a98f4d0cb63d22008c0bb005a0b6c1938007058a417a006c00f0176002412c80130ba6004412f83270b4603c407a80eb07ce00040068015009207ca006c0bb00120c9c00780f1000203ac07a82590026174c2d183e700fa004412f819102aa057c006814902de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33019 : (runProg 6 (evenMask 217) (s33019,get4 s33019 0) p33019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6303 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h70 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,Z7457,(R u1 Z3 1)⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨Z2059,(R Z5160 u78 78),Z2059,Z2059⟩,⟨Z2790,Z5841,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7597,(R u65 Z232 65)⟩,⟨Z1326,(R Z4836 u90 90),Z1326,Z1326⟩,⟨(R u43 Z2225 43),Z5297,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,Z6446,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),Z7773,(R u65 Z446 65)⟩,⟨(R u96 Z1600 96),(R (R Z4967 u76 76) u91 91),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u109 Z2357 109),(R Z5521 u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3171,Z6855,Z3171,Z3171⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R Z5060 u78 78) u90 90),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z5661 u91 91),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3307 124),Z7242,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7487,(R u65 Z34 65)⟩,⟨Z1184,(R Z4751 u78 78),Z1184,Z1184⟩,⟨Z2079,(R Z5179 u78 78),Z2079,Z2079⟩,⟨Z2820,Z5868,Z2820,Z2820⟩⟩,⟨⟨Z310,Z3877,Z7628,Z310⟩,⟨Z1487,Z4887,Z1487,Z1487⟩,⟨Z2242,(R Z5335 u84 84),Z2242,Z2242⟩,⟨Z2956,Z6590,Z2956,Z2956⟩⟩,⟨⟨(R u43 Z519 43),(R Z4165 u78 78),Z7792,(R u43 Z519 43)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R Z4986 u76 76) u90 90),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u16 Z2455 16),Z5561,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3202,Z7103,Z3202,Z3202⟩⟩,⟨⟨(R Z985 u84 84),(R Z4466 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1939,(R (R Z5080 u78 78) u84 84),Z1939,Z1939⟩,⟨(R Z2650 u60 60),(R Z5703 u91 91),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3388,Z7282,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z7519,(R u1 Z89 1)⟩,⟨Z1200,(R Z4771 u90 90),Z1200,Z1200⟩,⟨Z2095,(R Z5206 u84 84),Z2095,Z2095⟩,⟨Z2840,Z6301,Z2840,Z2840⟩⟩,⟨⟨Z341,Z3996,Z7658,Z341⟩,⟨Z1513,(R (R Z4913 u76 76) u78 78),Z1513,Z1513⟩,⟨(R u45 Z2306 45),(R Z5369 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6785,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4204 u90 90),Z7841,(R u109 Z660 109)⟩,⟨Z1769,(R Z5006 u76 76),Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z5583,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z7190,Z3237,Z3237⟩⟩,⟨⟨Z1068,Z4524,Z1068,Z1068⟩,⟨(R u70 Z1985 70),(R Z5113 u78 78),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2694 49),Z5742,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z162,Z3760,Z7558,Z162⟩,⟨(R (R Z1250 u84 84) u86 86),(R Z4797 u84 84),(R (R Z1250 u84 84) u86 86),(R (R Z1250 u84 84) u86 86)⟩,⟨Z2177,Z5260,Z2177,Z2177⟩,⟨Z2857,Z6356,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4072 u76 76) u90 90),Z7700,(R u16 Z370 16)⟩,⟨(R u22 Z1539 22),(R Z4932 u76 76),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2325 109),(R Z5399 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z6809,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4266 u84 84) u91 91),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1833,(R Z5037 u76 76),Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z5628 u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3290 u32 32) u60 60),Z7218,(R (R Z3290 u32 32) u60 60),(R (R Z3290 u32 32) u60 60)⟩⟩,⟨⟨(R u22 Z1110 22),Z4626,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2041,(R (R Z5132 u78 78) u91 91),Z2041,Z2041⟩,⟨(R u22 Z2754 22),Z5810,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,Z7464,(R u65 Z21 65)⟩,⟨Z1167,(R Z4734 u76 76),Z1167,Z1167⟩,⟨Z2064,(R Z5165 u78 78),Z2064,Z2064⟩,⟨Z2797,Z5846,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z277 70),Z3829,Z7601,(R u70 Z277 70)⟩,⟨(R Z1333 u28 28),(R Z4848 u91 91),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2229 107),Z5302,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,Z6466,Z2890,Z2890⟩⟩,⟨⟨Z471,(R (R Z4128 u78 78) u84 84),Z7778,Z471⟩,⟨(R u96 Z1607 96),(R Z4972 u76 76),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u109 Z2363 109),(R Z5531 u91 91),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3181,Z6875,Z3181,Z3181⟩⟩,⟨⟨Z907,Z4416,Z907,Z907⟩,⟨Z1885,(R Z5065 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z5681 u91 91),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3318,Z7260,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7492,(R u1 Z44 1)⟩,⟨Z1188,(R (R Z4756 u78 78) u91 91),Z1188,Z1188⟩,⟨Z2083,(R Z5185 u78 78),Z2083,Z2083⟩,⟨Z2827,Z5976,Z2827,Z2827⟩⟩,⟨⟨Z321,Z3881,Z7635,Z321⟩,⟨Z1491,Z4896,Z1491,Z1491⟩,⟨(R u43 Z2247 43),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2971,Z6710,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z556 107),(R Z4170 u78 78),Z7800,(R u107 Z556 107)⟩,⟨(R u96 (R Z1675 u80 80) 96),(R (R Z4991 u76 76) u91 91),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R Z2484 u80 80),Z5567,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3206,Z7138,Z3206,Z3206⟩⟩,⟨⟨Z992,(R Z4488 u91 91),Z992,Z992⟩,⟨(R Z1965 u6 6),(R (R Z5084 u78 78) u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2654 u60 60),Z5721,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3433,Z7292,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7532,(R u65 Z116 65)⟩,⟨Z1207,Z4776,Z1207,Z1207⟩,⟨Z2100,(R (R Z5235 u90 90) u91 91),Z2100,Z2100⟩,⟨Z2845,Z6306,Z2845,Z2845⟩⟩,⟨⟨Z347,Z4020,Z7663,Z347⟩,⟨Z1517,(R (R Z4917 u76 76) u78 78),Z1517,Z1517⟩,⟨(R u45 Z2311 45),(R Z5383 u84 84),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),Z6790,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z683 16),Z4220,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1778,(R Z5011 u76 76),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z5599 u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3248,Z7196,Z3248,Z3248⟩⟩,⟨⟨(R Z1090 u86 86),Z4538,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u70 Z1989 70),(R (R Z5118 u78 78) u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2714 113),Z5789,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,Z3767,Z7570,Z180⟩,⟨(R (R Z1302 u90 90) u91 91),Z4815,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2201,Z5266,Z2201,Z2201⟩,⟨Z2864,Z6402,Z2864,Z2864⟩⟩,⟨⟨(R u70 Z380 70),(R Z4080 u76 76),Z7704,(R u70 Z380 70)⟩,⟨Z1583,(R (R Z4938 u76 76) u84 84),Z1583,Z1583⟩,⟨Z2329,(R Z5406 u84 84),Z2329,Z2329⟩,⟨(R u109 Z3134 109),Z6821,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4294 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1850,(R Z5042 u76 76),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z5636 u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3295 124),Z7225,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1148,Z4648,Z1148,Z1148⟩,⟨Z2047,(R (R Z5137 u78 78) u91 91),Z2047,Z2047⟩,⟨Z2768,Z5819,Z2768,Z2768⟩,⟨Z3563,Z7433,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7477,(R u65 Z25 65)⟩,⟨Z1176,(R (R Z4739 u76 76) u91 91),Z1176,Z1176⟩,⟨Z2068,(R Z5170 u78 78),Z2068,Z2068⟩,⟨Z2810,Z5853,Z2810,Z2810⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3854,Z7606,(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1382 u28 28),Z4870,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z5308,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),Z6486,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z484,(R (R Z4140 u78 78) u90 90),Z7783,Z484⟩,⟨Z1614,(R Z4977 u76 76),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5537,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3186,Z7070,Z3186,Z3186⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4428 u90 90),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1889,(R Z5069 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2612 113),(R Z5689 u91 91),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3339,Z7264,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z7503,(R u65 Z64 65)⟩,⟨Z1192,(R Z4761 u78 78),Z1192,Z1192⟩,⟨Z2087,(R Z5192 u78 78),Z2087,Z2087⟩,⟨Z2832,Z6010,Z2832,Z2832⟩⟩,⟨⟨Z330,Z3885,Z7641,Z330⟩,⟨Z1498,Z4903,Z1498,Z1498⟩,⟨(R u107 Z2270 107),(R (R Z5348 u84 84) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,Z6753,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z583 16),(R Z4176 u78 78),Z7807,(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4996 u76 76) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z5572,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3210,Z7142,Z3210,Z3210⟩⟩,⟨⟨Z999,(R Z4496 u91 91),Z999,Z999⟩,⟨Z1972,(R (R Z5103 u78 78) u91 91),Z1972,Z1972⟩,⟨(R u124 Z2665 124),Z5727,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3451,Z7402,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7536,(R u65 Z127 65)⟩,⟨(R u22 Z1214 22),Z4783,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5242 u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2849,Z6316,Z2849,Z2849⟩⟩,⟨⟨Z352,(R (R Z4052 u76 76) u78 78),Z7667,Z352⟩,⟨Z1525,(R Z4923 u76 76),Z1525,Z1525⟩,⟨(R u109 Z2315 109),(R Z5388 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),Z6794,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4236,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1782,(R Z5027 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z5606 u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3261,Z7200,Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1096 22),Z4552,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2015,(R (R Z5122 u78 78) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2725 113),Z5797,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3505,Z7420,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3795,Z7574,(R (R Z191 u76 76) u84 84)⟩,⟨Z1312,Z4821,Z1312,Z1312⟩,⟨Z2205,Z5284,Z2205,Z2205⟩,⟨Z2870,Z6416,Z2870,Z2870⟩⟩,⟨⟨(R u70 Z391 70),(R Z4098 u76 76),Z7711,(R u70 Z391 70)⟩,⟨Z1587,(R (R Z4943 u76 76) u84 84),Z1587,Z1587⟩,⟨(R u45 Z2333 45),(R Z5413 u84 84),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),Z6830,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4308 u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1858,(R Z5047 u76 76),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z5642 u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u96 Z3299 96),Z7230,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z1152,Z4674,Z1152,Z1152⟩,⟨Z2051,(R Z5142 u78 78),Z2051,Z2051⟩,⟨Z2777,Z5827,Z2777,Z2777⟩,⟨Z3570,Z7438,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7482,(R u65 Z29 65)⟩,⟨Z1180,(R Z4746 u76 76),Z1180,Z1180⟩,⟨Z2074,(R Z5174 u78 78),Z2074,Z2074⟩,⟨Z2816,Z5859,Z2816,Z2816⟩⟩,⟨⟨Z300,Z3873,Z7617,Z300⟩,⟨Z1467,Z4875,Z1467,Z1467⟩,⟨(R u107 Z2238 107),(R (R Z5328 u84 84) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z6585,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4148 u78 78),Z7788,(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1655 96),(R (R Z4982 u76 76) u90 90),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5557,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3195,Z7086,Z3195,Z3195⟩⟩,⟨⟨Z959,(R Z4450 u90 90),Z959,Z959⟩,⟨(R u109 Z1918 109),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R Z5697 u91 91),Z2626,Z2626⟩,⟨Z3359,Z7270,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3696,Z7509,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1196,(R Z4766 u78 78),Z1196,Z1196⟩,⟨Z2091,(R Z5199 u84 84),Z2091,Z2091⟩,⟨Z2836,Z6186,Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z3976 u76 76),Z7654,Z334⟩,⟨Z1506,(R (R (R Z4908 u76 76) u78 78) u90 90),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5354 u84 84) u91 91),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2989,Z6780,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z628 45),(R Z4188 u78 78),Z7814,(R u45 Z628 45)⟩,⟨Z1754,(R (R Z5001 u76 76) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z5577,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3232,Z7167,Z3232,Z3232⟩⟩,⟨⟨Z1008,(R Z4510 u91 91),Z1008,Z1008⟩,⟨(R u70 Z1979 70),(R Z5108 u78 78),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2677 u84 84),Z5734,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3458,Z7407,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3741,Z7544,Z158⟩,⟨(R u96 Z1235 96),(R Z4791 u84 84),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5250 u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6336,Z2853,Z2853⟩⟩,⟨⟨Z360,(R (R Z4060 u76 76) u84 84),Z7683,Z360⟩,⟨Z1529,(R Z4928 u76 76),Z1529,Z1529⟩,⟨(R u109 Z2321 109),(R Z5393 u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6801,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4252,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1818 107),(R Z5032 u76 76),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R Z5621 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3266,Z7213,Z3266,Z3266⟩⟩,⟨⟨(R u22 Z1102 22),Z4608,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2021,(R (R Z5127 u78 78) u91 91),Z2021,Z2021⟩,⟨(R u22 Z2743 22),Z5805,(R u22 Z2743 22),(R u22 Z2743 22)⟩,⟨Z3527,Z7425,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3811,Z7579,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1316,(R Z4829 u90 90),Z1316,Z1316⟩,⟨(R u43 Z2216 43),Z5291,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),(R Z4106 u76 76),Z7729,(R u1 Z414 1)⟩,⟨Z1591,(R (R Z4948 u76 76) u84 84),Z1591,Z1591⟩,⟨(R u45 Z2337 45),(R Z5510 u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3151 109),Z6851,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4380,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z5053 u76 76),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z5648 u90 90),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 (R u96 Z3303 96) 124),Z7236,(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z1156,Z4694,Z1156,Z1156⟩,⟨Z2055,(R Z5147 u78 78),Z2055,Z2055⟩,⟨(R Z2784 u86 86),Z5834,(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3578,Z7453,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7458,(R u1 Z18 1)⟩,⟨Z1163,Z4720,Z1163,Z1163⟩,⟨Z2060,(R Z5161 u78 78),Z2060,Z2060⟩,⟨Z2793,Z5842,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z233 65),Z3825,Z7598,(R u65 Z233 65)⟩,⟨Z1327,(R Z4844 u91 91),Z1327,Z1327⟩,⟨(R u107 Z2226 107),Z5298,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,Z6448,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),(R Z4122 u78 78),Z7775,(R u65 Z449 65)⟩,⟨(R u96 Z1601 96),(R Z4968 u76 76),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 Z2358 109),(R Z5526 u91 91),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,Z6856,Z3176,Z3176⟩⟩,⟨⟨Z883,Z4404,Z883,Z883⟩,⟨Z1882,(R (R Z5061 u78 78) u91 91),Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z5675 u91 91),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7246,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,Z7488,(R u1 Z38 1)⟩,⟨Z1185,(R (R Z4752 u78 78) u84 84),Z1185,Z1185⟩,⟨Z2080,(R Z5181 u78 78),Z2080,Z2080⟩,⟨Z2821,Z5871,Z2821,Z2821⟩⟩,⟨⟨Z315,Z3878,Z7629,Z315⟩,⟨Z1488,Z4888,Z1488,Z1488⟩,⟨(R u43 Z2243 43),(R Z5336 u84 84),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z522 43),(R Z4166 u78 78),Z7793,(R u43 Z522 43)⟩,⟨(R u96 (R u92 Z1664 92) 96),(R (R Z4987 u76 76) u90 90),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨Z2456,Z5562,Z2456,Z2456⟩,⟨Z3203,Z7109,Z3203,Z3203⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z4470 u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1943,(R (R Z5081 u78 78) u84 84),Z1943,Z1943⟩,⟨Z2651,Z5718,Z2651,Z2651⟩,⟨Z3390,Z7287,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z7520,(R u1 Z91 1)⟩,⟨(R u22 Z1202 22),(R Z4772 u91 91),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2096,(R Z5207 u84 84),Z2096,Z2096⟩,⟨Z2841,Z6302,Z2841,Z2841⟩⟩,⟨⟨Z343,(R Z3998 u90 90),Z7659,Z343⟩,⟨Z1514,(R (R Z4914 u76 76) u78 78),Z1514,Z1514⟩,⟨(R u45 Z2307 45),(R Z5371 u84 84),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6787,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4206 u91 91),Z7850,(R u109 Z663 109)⟩,⟨Z1771,(R Z5007 u76 76),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z5586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3239,Z7191,Z3239,Z3239⟩⟩,⟨⟨Z1083,Z4532,Z1083,Z1083⟩,⟨Z1986,(R Z5114 u78 78),Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z5743,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3493,Z7412,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,Z3761,Z7561,Z163⟩,⟨Z1255,(R Z4798 u84 84),Z1255,Z1255⟩,⟨Z2178,Z5262,Z2178,Z2178⟩,⟨Z2858,Z6366,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4074 u76 76) u91 91),Z7701,(R u16 Z371 16)⟩,⟨(R u96 Z1549 96),(R Z4933 u76 76),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 Z2326 109),(R Z5402 u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),Z6810,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4270 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1837,(R Z5038 u76 76),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z5630 u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3291 124),Z7219,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u22 Z1113 22),Z4628,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2043,(R (R Z5133 u78 78) u91 91),Z2043,Z2043⟩,⟨Z2755,Z5813,Z2755,Z2755⟩,⟨Z3545,Z7430,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7467,(R u65 Z22 65)⟩,⟨Z1168,(R (R Z4735 u76 76) u84 84),Z1168,Z1168⟩,⟨Z2065,(R Z5166 u78 78),Z2065,Z2065⟩,⟨Z2801,Z5848,Z2801,Z2801⟩⟩,⟨⟨(R u70 Z286 70),Z3830,Z7602,(R u70 Z286 70)⟩,⟨Z1371,Z4854,Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z5303,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,Z6476,Z2891,Z2891⟩⟩,⟨⟨Z472,(R Z4134 u78 78),Z7779,Z472⟩,⟨(R u96 Z1608 96),(R Z4973 u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2381 u78 78),Z5533,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3182,Z7045,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),Z4420,(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1886,(R Z5066 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z5682 u91 91),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3322,Z7261,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z7493,(R u1 Z45 1)⟩,⟨Z1189,(R Z4757 u78 78),Z1189,Z1189⟩,⟨Z2084,(R Z5186 u78 78),Z2084,Z2084⟩,⟨Z2828,Z5978,Z2828,Z2828⟩⟩,⟨⟨Z323,Z3882,Z7638,Z323⟩,⟨Z1493,Z4897,Z1493,Z1493⟩,⟨(R u43 Z2249 43),(R (R Z5344 u84 84) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2972 u60 60),Z6712,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4172 u78 78),Z7803,(R (R Z559 u76 76) u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4993 u76 76) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u80 80),Z5568,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3207,Z7139,Z3207,Z3207⟩⟩,⟨⟨Z993,(R Z4490 u91 91),Z993,Z993⟩,⟨(R Z1966 u6 6),(R (R Z5086 u78 78) u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2659 124),Z5723,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3436,Z7398,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7533,(R u65 Z117 65)⟩,⟨Z1208,Z4779,Z1208,Z1208⟩,⟨Z2101,(R Z5236 u90 90),Z2101,Z2101⟩,⟨Z2846,Z6313,Z2846,Z2846⟩⟩,⟨⟨Z349,Z4030,Z7664,Z349⟩,⟨Z1518,(R (R Z4919 u76 76) u78 78),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R Z5384 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),Z6791,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z696 u6 6),Z4224,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1779,(R Z5023 u76 76),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z5600 u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3252,Z7197,Z3252,Z3252⟩⟩,⟨⟨(R Z1091 u86 86),Z4540,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1990,(R (R Z5119 u78 78) u90 90),Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z5791,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3500,Z7417,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3773,Z7571,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1304 u90 90) u91 91),Z4817,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2202,Z5279,Z2202,Z2202⟩,⟨Z2867,Z6404,Z2867,Z2867⟩⟩,⟨⟨(R u70 Z382 70),(R Z4088 u76 76),Z7706,(R u70 Z382 70)⟩,⟨Z1584,(R (R (R Z4939 u76 76) u84 84) u90 90),Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R Z5408 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3137 109),Z6824,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4296 u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1852,(R Z5043 u76 76),Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z5637 u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3296 124),Z7226,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1149,Z4652,Z1149,Z1149⟩,⟨Z2048,(R Z5139 u78 78),Z2048,Z2048⟩,⟨Z2771,Z5823,Z2771,Z2771⟩,⟨Z3564,Z7435,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7478,(R u65 Z26 65)⟩,⟨Z1177,(R Z4740 u76 76),Z1177,Z1177⟩,⟨Z2069,(R Z5171 u78 78),Z2069,Z2069⟩,⟨Z2811,Z5855,Z2811,Z2811⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z3861,Z7608,(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R Z1383 u28 28),Z4871,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2235 107),Z5309,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),Z6530,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4142 u78 78) u91 91),Z7784,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1624 u91 91),(R Z4978 u76 76),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5540,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,Z7073,Z3189,Z3189⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4434 u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1890,(R Z5071 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2613 113),(R Z5693 u91 91),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7504,(R u65 Z65 65)⟩,⟨Z1193,(R Z4762 u78 78),Z1193,Z1193⟩,⟨Z2088,(R Z5194 u84 84),Z2088,Z2088⟩,⟨Z2833,Z6012,Z2833,Z2833⟩⟩,⟨⟨Z331,Z3886,Z7642,Z331⟩,⟨Z1500,(R (R Z4904 u76 76) u78 78),Z1500,Z1500⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5350 u84 84) u90 90),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2983 124),Z6755,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4182 u78 78),Z7810,(R Z589 u28 28)⟩,⟨Z1731,(R (R Z4997 u76 76) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z5573,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,Z7144,Z3211,Z3211⟩⟩,⟨⟨Z1001,(R Z4500 u91 91),Z1001,Z1001⟩,⟨(R u70 Z1973 70),(R Z5104 u78 78),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2666,Z5730,Z2666,Z2666⟩,⟨Z3454,Z7403,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7537,(R u65 Z128 65)⟩,⟨(R u22 Z1217 22),(R Z4785 u84 84),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5243 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6330,Z2850,Z2850⟩⟩,⟨⟨Z353,(R Z4054 u76 76),Z7672,Z353⟩,⟨Z1526,(R (R Z4924 u76 76) u90 90),Z1526,Z1526⟩,⟨(R u109 Z2316 109),(R Z5389 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6797,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z750,Z4240,Z750,Z750⟩,⟨Z1784,(R Z5028 u76 76),Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R Z5607 u90 90),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3262,Z7201,Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1097 22),Z4592,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2017,(R (R Z5123 u78 78) u90 90),Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z5798,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3506,Z7421,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3797,Z7575,(R (R Z192 u76 76) u84 84)⟩,⟨Z1313,Z4824,Z1313,Z1313⟩,⟨Z2206,Z5286,Z2206,Z2206⟩,⟨Z2872,Z6418,Z2872,Z2872⟩⟩,⟨⟨(R u70 Z392 70),(R Z4100 u76 76),Z7721,(R u70 Z392 70)⟩,⟨Z1588,(R (R Z4945 u76 76) u84 84),Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z5414 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),Z6837,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4370 u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1859,(R Z5049 u76 76),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z5643 u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u96 Z3300 96),Z7232,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z1153,Z4676,Z1153,Z1153⟩,⟨Z2052,(R Z5143 u78 78),Z2052,Z2052⟩,⟨Z2781,Z5828,Z2781,Z2781⟩,⟨Z3572,Z7440,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,Z7483,(R u65 Z30 65)⟩,⟨Z1181,(R Z4747 u76 76),Z1181,Z1181⟩,⟨Z2076,(R Z5176 u78 78),Z2076,Z2076⟩,⟨Z2817,Z5862,Z2817,Z2817⟩⟩,⟨⟨Z307,Z3874,Z7621,Z307⟩,⟨Z1468,Z4882,Z1468,Z1468⟩,⟨(R u107 Z2239 107),(R Z5329 u84 84),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z6586,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4156 u78 78),Z7789,(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R Z4983 u76 76) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5558,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3198,Z7091,Z3198,Z3198⟩⟩,⟨⟨Z962,(R Z4452 u90 90),Z962,Z962⟩,⟨(R u109 Z1924 109),(R (R (R Z5076 u78 78) u84 84) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R Z5698 u91 91),Z2628,Z2628⟩,⟨Z3382,Z7271,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,Z7511,(R u65 Z69 65)⟩,⟨Z1197,(R Z4767 u78 78),Z1197,Z1197⟩,⟨Z2092,(R Z5200 u84 84),Z2092,Z2092⟩,⟨Z2837,Z6296,Z2837,Z2837⟩⟩,⟨⟨Z335,(R Z3978 u78 78),Z7655,Z335⟩,⟨Z1507,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R (R Z5358 u84 84) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u90 90),Z6781,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4198,Z7816,(R u45 Z634 45)⟩,⟨Z1755,(R Z5003 u76 76),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z5579,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3234,Z7169,Z3234,Z3234⟩⟩,⟨⟨Z1042,(R Z4512 u91 91),Z1042,Z1042⟩,⟨Z1981,(R Z5109 u78 78),Z1981,Z1981⟩,⟨Z2681,Z5738,Z2681,Z2681⟩,⟨Z3464,Z7408,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,Z3756,Z7545,Z159⟩,⟨(R u96 Z1236 96),(R Z4793 u84 84),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2155,(R Z5252 u91 91),Z2155,Z2155⟩,⟨Z2854,Z6346,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z361 16),(R Z4066 u76 76),Z7684,(R u16 Z361 16)⟩,⟨(R u22 Z1536 22),(R Z4929 u76 76),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2322 109),(R Z5395 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6803,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4258 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u107 Z1827 107),(R Z5034 u76 76),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z5623 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3267,Z7214,Z3267,Z3267⟩⟩,⟨⟨(R u22 Z1104 22),Z4616,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2022,(R (R Z5129 u78 78) u91 91),Z2022,Z2022⟩,⟨Z2748,Z5806,Z2748,Z2748⟩,⟨Z3530,Z7426,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3816,Z7580,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1317,(R Z4831 u90 90),Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z5292,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,Z6434,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u76 76),Z7732,(R u65 Z434 65)⟩,⟨Z1592,(R (R Z4950 u76 76) u84 84),Z1592,Z1592⟩,⟨(R u45 Z2338 45),(R Z5512 u90 90),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3153,Z6852,Z3153,Z3153⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4388,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z5056 u76 76),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z5649 u90 90),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3304,Z7237,Z3304,Z3304⟩⟩,⟨⟨Z1158,Z4702,Z1158,Z1158⟩,⟨Z2056,(R Z5157 u78 78),Z2056,Z2056⟩,⟨(R Z2785 u86 86),Z5837,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3579,Z7454,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7459,(R u65 Z19 65)⟩,⟨Z1164,Z4732,Z1164,Z1164⟩,⟨Z2061,(R Z5163 u78 78),Z2061,Z2061⟩,⟨Z2795,Z5843,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7599,(R u65 Z237 65)⟩,⟨(R Z1328 u28 28),(R Z4845 u91 91),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2227 107),Z5299,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2887,Z6458,Z2887,Z2887⟩⟩,⟨⟨Z455,(R Z4124 u78 78),Z7776,Z455⟩,⟨(R u96 Z1602 96),(R Z4970 u76 76),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 Z2360 109),(R Z5527 u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3179,Z6862,Z3179,Z3179⟩⟩,⟨⟨(R u22 Z894 22),Z4408,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1883,(R Z5062 u78 78),Z1883,Z1883⟩,⟨(R u49 Z2587 49),(R Z5676 u91 91),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7247,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z7489,(R u1 Z39 1)⟩,⟨Z1186,(R Z4754 u78 78),Z1186,Z1186⟩,⟨Z2081,(R Z5182 u78 78),Z2081,Z2081⟩,⟨Z2822,Z5970,Z2822,Z2822⟩⟩,⟨⟨Z318,Z3879,Z7632,Z318⟩,⟨Z1489,Z4889,Z1489,Z1489⟩,⟨(R u43 Z2244 43),(R Z5338 u84 84),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2966,Z6600,Z2966,Z2966⟩⟩,⟨⟨(R u43 Z531 43),(R Z4167 u78 78),Z7795,(R u43 Z531 43)⟩,⟨(R u96 Z1666 96),(R (R Z4989 u76 76) u90 90),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨Z2482,Z5564,Z2482,Z2482⟩,⟨Z3204,Z7119,Z3204,Z3204⟩⟩,⟨⟨(R Z988 u91 91),(R Z4480 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1955,(R (R Z5082 u78 78) u84 84),Z1955,Z1955⟩,⟨(R Z2652 u60 60),Z5719,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3418,Z7289,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z7521,(R u1 Z100 1)⟩,⟨(R u22 Z1204 22),Z4773,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2097,(R Z5222 u90 90),Z2097,Z2097⟩,⟨Z2842,Z6303,Z2842,Z2842⟩⟩,⟨⟨Z344,Z4006,Z7661,Z344⟩,⟨Z1515,(R (R Z4915 u76 76) u78 78),Z1515,Z1515⟩,⟨(R u45 Z2309 45),(R Z5372 u84 84),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6788,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4208 u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,(R Z5008 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z5587 u90 90) u91 91),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3241,Z7193,Z3241,Z3241⟩⟩,⟨⟨Z1088,Z4534,Z1088,Z1088⟩,⟨(R u70 Z1987 70),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2712 113),Z5745,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3495,Z7414,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z7567,Z164⟩,⟨Z1299,(R Z4813 u90 90),Z1299,Z1299⟩,⟨Z2180,Z5263,Z2180,Z2180⟩,⟨Z2859,Z6368,Z2859,Z2859⟩⟩,⟨⟨Z372,(R (R Z4076 u76 76) u91 91),Z7702,Z372⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R Z4935 u76 76),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2327 109),(R Z5403 u84 84),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3115 45),Z6814,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4272 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1841,(R Z5040 u76 76),Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z5633 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3293,Z7223,Z3293,Z3293⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),Z4636,(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z2044,(R (R Z5134 u78 78) u91 91),Z2044,Z2044⟩,⟨Z2762,Z5816,Z2762,Z2762⟩,⟨Z3547,Z7431,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7473,(R u65 Z23 65)⟩,⟨Z1170,(R Z4737 u76 76),Z1170,Z1170⟩,⟨Z2066,(R Z5167 u78 78),Z2066,Z2066⟩,⟨Z2807,Z5849,Z2807,Z2807⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z3847,Z7603,(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1378,Z4857,Z1378,Z1378⟩,⟨(R u107 Z2232 107),Z5305,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,Z6478,Z2892,Z2892⟩⟩,⟨⟨Z475,(R Z4136 u78 78),Z7781,Z475⟩,⟨Z1612,(R Z4974 u76 76),Z1612,Z1612⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5534,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3183,Z7068,Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z4422 u90 90) u91 91),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1887,(R Z5067 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R Z5683 u91 91),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,Z7262,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3679,Z7500,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1190,(R Z4759 u78 78),Z1190,Z1190⟩,⟨Z2085,(R Z5188 u78 78),Z2085,Z2085⟩,⟨Z2830,Z5984,Z2830,Z2830⟩⟩,⟨⟨Z328,Z3883,Z7639,Z328⟩,⟨Z1494,Z4899,Z1494,Z1494⟩,⟨(R u43 Z2251 43),(R (R Z5346 u84 84) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2973 124),Z6739,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4173 u78 78),Z7804,(R u16 Z570 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4994 u76 76) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u80 80),Z5570,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3208,Z7140,Z3208,Z3208⟩⟩,⟨⟨Z995,(R Z4492 u91 91),Z995,Z995⟩,⟨(R Z1967 u6 6),(R (R Z5087 u78 78) u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2660,Z5724,Z2660,Z2660⟩,⟨Z3437,Z7399,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,Z7534,(R u65 Z118 65)⟩,⟨Z1211,Z4780,Z1211,Z1211⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5239 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6314,Z2847,Z2847⟩⟩,⟨⟨Z350,Z4032,Z7665,Z350⟩,⟨Z1519,(R (R Z4920 u76 76) u78 78),Z1519,Z1519⟩,⟨(R u109 Z2313 109),(R Z5385 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6792,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨Z1780,(R Z5024 u76 76),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z5603 u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3258,Z7198,Z3258,Z3258⟩⟩,⟨⟨(R Z1093 u86 86),Z4546,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1996,(R (R Z5120 u78 78) u90 90),Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z5792,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3501,Z7418,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3793,Z7572,(R Z189 u76 76)⟩,⟨(R Z1305 u90 90),Z4818,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,Z5281,Z2203,Z2203⟩,⟨Z2868,Z6406,Z2868,Z2868⟩⟩,⟨⟨(R u70 Z383 70),(R Z4092 u76 76),Z7707,(R u70 Z383 70)⟩,⟨Z1585,(R (R (R Z4940 u76 76) u84 84) u91 91),Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z5410 u84 84),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3139 109),Z6825,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4298 u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1853,(R Z5045 u76 76),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z5638 u90 90),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7227,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z1150,Z4656,Z1150,Z1150⟩,⟨Z2049,(R Z5140 u78 78),Z2049,Z2049⟩,⟨Z2772,Z5824,Z2772,Z2772⟩,⟨Z3566,Z7436,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7479,(R u65 Z27 65)⟩,⟨Z1178,(R Z4743 u76 76),Z1178,Z1178⟩,⟨Z2072,(R Z5172 u78 78),Z2072,Z2072⟩,⟨Z2812,Z5856,Z2812,Z2812⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z3866,Z7609,(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R Z1385 u28 28),Z4872,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2236 107),Z5312,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),Z6532,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4144 u78 78) u91 91),Z7786,(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R (R Z4979 u76 76) u90 90) u91 91),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5553,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3191,Z7078,Z3191,Z3191⟩⟩,⟨⟨Z936,(R Z4442 u90 90),Z936,Z936⟩,⟨(R u45 Z1892 45),(R Z5072 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),(R Z5694 u91 91),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,Z7268,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3684,Z7507,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1194,(R Z4763 u78 78),Z1194,Z1194⟩,⟨Z2089,(R (R Z5195 u84 84) u90 90),Z2089,Z2089⟩,⟨Z2834,Z6118,Z2834,Z2834⟩⟩,⟨⟨Z332,Z3890,Z7652,Z332⟩,⟨Z1501,(R (R (R Z4905 u76 76) u78 78) u84 84),Z1501,Z1501⟩,⟨(R u107 Z2273 107),(R (R Z5351 u84 84) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2984 124),Z6762,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z618,(R Z4184 u78 78),Z7811,Z618⟩,⟨Z1742,(R (R Z4998 u76 76) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z5575,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3216,Z7159,Z3216,Z3216⟩⟩,⟨⟨Z1002,(R Z4506 u91 91),Z1002,Z1002⟩,⟨Z1975,(R Z5106 u78 78),Z1975,Z1975⟩,⟨(R u124 Z2668 124),Z5732,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3455,Z7405,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7538,(R u65 Z130 65)⟩,⟨Z1220,(R (R Z4786 u84 84) u90 90),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5245 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2851,Z6332,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z358 16),(R Z4056 u76 76),Z7676,(R u16 Z358 16)⟩,⟨(R u22 Z1527 22),(R (R Z4925 u76 76) u91 91),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2317 109),(R Z5391 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),Z6798,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z767,Z4246,Z767,Z767⟩,⟨(R u43 Z1789 43),(R Z5030 u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R Z5618 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,Z7204,Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1099 22),Z4596,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2018,(R (R Z5125 u78 78) u90 90),Z2018,Z2018⟩,⟨Z2731,Z5801,Z2731,Z2731⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3799,Z7576,(R (R Z193 u76 76) u84 84)⟩,⟨Z1314,Z4825,Z1314,Z1314⟩,⟨(R u43 Z2212 43),Z5288,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,Z6422,Z2873,Z2873⟩⟩,⟨⟨(R u70 Z395 70),(R Z4102 u76 76),Z7722,(R u70 Z395 70)⟩,⟨Z1589,(R (R Z4946 u76 76) u84 84),Z1589,Z1589⟩,⟨(R u45 Z2335 45),(R Z5417 u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3147 109),Z6849,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4374 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R Z5050 u76 76),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z5645 u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3301 124),Z7234,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1154,Z4688,Z1154,Z1154⟩,⟨Z2053,(R Z5144 u78 78),Z2053,Z2053⟩,⟨(R Z2782 u86 86),Z5830,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3574,Z7442,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,Z7484,(R u65 Z31 65)⟩,⟨Z1182,(R Z4749 u76 76),Z1182,Z1182⟩,⟨Z2077,(R Z5177 u78 78),Z2077,Z2077⟩,⟨Z2818,Z5864,Z2818,Z2818⟩⟩,⟨⟨Z308,Z3875,Z7622,Z308⟩,⟨Z1471,Z4884,Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R Z5331 u84 84),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z6587,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4160 u78 78),Z7790,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R Z4984 u76 76) u90 90),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨Z2435,Z5559,Z2435,Z2435⟩,⟨Z3199,Z7095,Z3199,Z3199⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z4454 u90 90),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u109 Z1930 109),(R (R Z5077 u78 78) u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R Z5700 u91 91),Z2647,Z2647⟩,⟨Z3384,Z7276,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z7513,(R u65 Z70 65)⟩,⟨Z1198,(R Z4768 u84 84),Z1198,Z1198⟩,⟨Z2093,(R Z5203 u84 84),Z2093,Z2093⟩,⟨Z2838,Z6298,Z2838,Z2838⟩⟩,⟨⟨Z336,(R Z3980 u78 78),Z7656,Z336⟩,⟨Z1509,(R (R Z4910 u76 76) u78 78),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R (R Z5362 u84 84) u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z6782,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4200,Z7827,(R u109 Z657 109)⟩,⟨Z1756,(R Z5004 u76 76),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z5580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3235,Z7188,Z3235,Z3235⟩⟩,⟨⟨(R u22 Z1044 22),Z4518,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u70 Z1982 70),(R Z5110 u78 78),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2682 49),Z5739,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3465,Z7409,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3758,Z7552,Z160⟩,⟨Z1237,(R Z4794 u84 84),Z1237,Z1237⟩,⟨Z2175,(R Z5253 u91 91),Z2175,Z2175⟩,⟨Z2855,Z6348,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z362 16),(R Z4068 u76 76),Z7687,(R u16 Z362 16)⟩,⟨(R u22 Z1537 22),(R Z4930 u76 76),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2323 109),(R Z5396 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6805,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4262 u84 84) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1828 107),(R Z5035 u76 76),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z5624 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3272,Z7215,Z3272,Z3272⟩⟩,⟨⟨(R u22 Z1106 22),Z4620,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2032,(R (R Z5130 u78 78) u91 91),Z2032,Z2032⟩,⟨(R u22 Z2749 22),Z5807,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3531,Z7427,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3818,Z7584,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1324,(R Z4833 u90 90),Z1324,Z1324⟩,⟨(R u43 Z2223 43),Z5293,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2881,Z6436,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z437 65),(R Z4116 u76 76),Z7770,(R u65 Z437 65)⟩,⟨(R Z1594 u32 32),(R (R Z4951 u76 76) u84 84),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u45 Z2339 45),(R Z5515 u90 90),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4392,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R (R Z5057 u78 78) u84 84),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z5652 u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u96 Z3305 96),Z7239,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z1159,Z4704,Z1159,Z1159⟩,⟨Z2057,(R Z5158 u78 78),Z2057,Z2057⟩,⟨(R Z2786 u86 86),Z5838,(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7460,(R u65 Z20 65)⟩,⟨Z1166,(R (R Z4733 u76 76) u78 78),Z1166,Z1166⟩,⟨Z2063,(R Z5164 u78 78),Z2063,Z2063⟩,⟨Z2796,Z5845,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7600,(R u65 Z239 65)⟩,⟨(R Z1330 u28 28),(R Z4847 u91 91),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2228 107),Z5301,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,Z6460,Z2888,Z2888⟩⟩,⟨⟨Z459,(R (R Z4126 u78 78) u84 84),Z7777,Z459⟩,⟨(R u96 Z1606 96),(R Z4971 u76 76),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u109 Z2361 109),(R Z5530 u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3180,Z6869,Z3180,Z3180⟩⟩,⟨⟨(R u22 Z900 22),Z4414,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1884,(R Z5064 u78 78),Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z5678 u91 91),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u96 Z3310 96),Z7257,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,Z7490,(R u1 Z43 1)⟩,⟨Z1187,(R (R Z4755 u78 78) u90 90),Z1187,Z1187⟩,⟨Z2082,(R Z5183 u78 78),Z2082,Z2082⟩,⟨Z2823,Z5972,Z2823,Z2823⟩⟩,⟨⟨Z320,Z3880,Z7634,Z320⟩,⟨Z1490,Z4894,Z1490,Z1490⟩,⟨(R u43 Z2246 43),(R Z5339 u84 84),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2968 u60 60),Z6697,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4168 u78 78),Z7796,(R u107 Z551 107)⟩,⟨(R u96 (R u92 Z1669 92) 96),(R (R Z4990 u76 76) u90 90),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R Z2483 u80 80),Z5565,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3205,Z7137,Z3205,Z3205⟩⟩,⟨⟨Z990,(R Z4484 u91 91),Z990,Z990⟩,⟨Z1964,(R (R Z5083 u78 78) u84 84),Z1964,Z1964⟩,⟨(R Z2653 u60 60),Z5720,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3432,Z7291,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7531,(R u65 Z115 65)⟩,⟨(R u22 Z1205 22),Z4775,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2099,Z5230,Z2099,Z2099⟩,⟨Z2843,Z6304,Z2843,Z2843⟩⟩,⟨⟨Z346,Z4016,Z7662,Z346⟩,⟨Z1516,(R (R Z4916 u76 76) u78 78),Z1516,Z1516⟩,⟨(R u45 Z2310 45),(R Z5382 u84 84),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),Z6789,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4212,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,(R Z5010 u76 76),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z5593 u90 90) u91 91),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,Z7194,Z3246,Z3246⟩⟩,⟨⟨(R Z1089 u86 86),Z4536,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u70 Z1988 70),(R (R Z5116 u78 78) u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2713 113),Z5746,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3496,Z7415,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z7569,Z165⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z4814 u91 91),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2200,Z5264,Z2200,Z2200⟩,⟨Z2860,Z6384,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z373 16),(R Z4078 u76 76),Z7703,(R u16 Z373 16)⟩,⟨Z1572,(R Z4936 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R Z5404 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3121 45),Z6820,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4288 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1849,(R Z5041 u76 76),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z5634 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u96 Z3294 96),Z7224,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),Z4644,(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z2046,(R (R Z5136 u78 78) u91 91),Z2046,Z2046⟩,⟨Z2763,Z5818,Z2763,Z2763⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7474,(R u65 Z24 65)⟩,⟨Z1175,(R (R Z4738 u76 76) u90 90),Z1175,Z1175⟩,⟨Z2067,(R Z5168 u78 78),Z2067,Z2067⟩,⟨Z2809,Z5852,Z2809,Z2809⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3848,Z7604,(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1381 u28 28),Z4869,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),Z5306,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,Z6480,Z2893,Z2893⟩⟩,⟨⟨Z478,(R (R Z4138 u78 78) u90 90),Z7782,Z478⟩,⟨Z1613,(R Z4975 u76 76),Z1613,Z1613⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5536,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3184,Z7069,Z3184,Z3184⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4426 u90 90),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1888,(R Z5068 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z5685 u91 91),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,Z7263,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7501,(R u65 Z63 65)⟩,⟨Z1191,(R Z4760 u78 78),Z1191,Z1191⟩,⟨Z2086,(R Z5189 u78 78),Z2086,Z2086⟩,⟨Z2831,Z5996,Z2831,Z2831⟩⟩,⟨⟨Z329,Z3884,Z7640,Z329⟩,⟨Z1497,Z4900,Z1497,Z1497⟩,⟨(R u107 Z2269 107),(R (R Z5347 u84 84) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2975 124),Z6749,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4174 u78 78),Z7805,(R u16 Z576 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z4995 u76 76) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z5571,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7141,Z3209,Z3209⟩⟩,⟨⟨Z996,(R Z4494 u91 91),Z996,Z996⟩,⟨(R Z1969 u6 6),(R (R Z5102 u78 78) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2662 124),Z5726,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3439,Z7400,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7535,(R u65 Z126 65)⟩,⟨(R u22 Z1213 22),Z4782,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5240 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2848,Z6315,Z2848,Z2848⟩⟩,⟨⟨Z351,(R (R Z4050 u76 76) u78 78),Z7666,Z351⟩,⟨(R u22 Z1524 22),(R (R Z4921 u76 76) u84 84),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2314 109),(R Z5386 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6793,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4234,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1781,(R Z5025 u76 76),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z5604 u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3260,Z7199,Z3260,Z3260⟩⟩,⟨⟨Z1094,Z4548,Z1094,Z1094⟩,⟨Z2006,(R (R Z5121 u78 78) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z5795,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3503,Z7419,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3794,Z7573,(R Z190 u84 84)⟩,⟨(R Z1306 u91 91),Z4819,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2204,Z5283,Z2204,Z2204⟩,⟨Z2869,Z6414,Z2869,Z2869⟩⟩,⟨⟨Z389,(R Z4096 u76 76),Z7708,Z389⟩,⟨Z1586,(R (R Z4941 u76 76) u84 84),Z1586,Z1586⟩,⟨(R u45 Z2332 45),(R Z5411 u84 84),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3141 109),Z6828,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4300 u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1856,(R Z5046 u76 76),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z5639 u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3298,Z7229,Z3298,Z3298⟩⟩,⟨⟨Z1151,Z4668,Z1151,Z1151⟩,⟨Z2050,(R Z5141 u78 78),Z2050,Z2050⟩,⟨Z2774,Z5826,Z2774,Z2774⟩,⟨Z3569,Z7437,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7480,(R u65 Z28 65)⟩,⟨Z1179,(R Z4745 u76 76),Z1179,Z1179⟩,⟨Z2073,(R Z5173 u78 78),Z2073,Z2073⟩,⟨Z2815,Z5858,Z2815,Z2815⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z3868,Z7611,(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1466,Z4874,Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R (R Z5327 u84 84) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),Z6578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4146 u78 78),Z7787,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1653 96),(R (R Z4980 u76 76) u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5555,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,Z7082,Z3193,Z3193⟩⟩,⟨⟨Z941,(R Z4444 u90 90),Z941,Z941⟩,⟨(R u45 Z1904 45),(R (R Z5074 u78 78) u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2617 113),(R Z5696 u91 91),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3357,Z7269,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3691,Z7508,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1195,(R Z4764 u78 78),Z1195,Z1195⟩,⟨Z2090,(R (R Z5196 u84 84) u91 91),Z2090,Z2090⟩,⟨Z2835,Z6182,Z2835,Z2835⟩⟩,⟨⟨Z333,(R Z3974 u76 76),Z7653,Z333⟩,⟨Z1503,(R (R Z4907 u76 76) u78 78),Z1503,Z1503⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5352 u84 84) u91 91),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2986 124),Z6779,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4186 u78 78),Z7812,(R u45 Z622 45)⟩,⟨Z1743,(R (R Z5000 u76 76) u91 91),Z1743,Z1743⟩,⟨(R u113 Z2506 113),Z5576,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3220,Z7160,Z3220,Z3220⟩⟩,⟨⟨Z1005,(R Z4508 u91 91),Z1005,Z1005⟩,⟨(R u70 Z1976 70),(R Z5107 u78 78),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2671 124),Z5733,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3456,Z7406,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7543,Z141⟩,⟨(R Z1226 u32 32),(R Z4790 u84 84),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5246 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6334,Z2852,Z2852⟩⟩,⟨⟨Z359,(R (R Z4058 u76 76) u84 84),Z7678,Z359⟩,⟨(R u22 Z1528 22),(R Z4926 u76 76),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2320 109),(R Z5392 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6800,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4248,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1815 107),(R Z5031 u76 76),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z5620 u90 90),Z2522,Z2522⟩,⟨Z3264,Z7206,Z3264,Z3264⟩⟩,⟨⟨(R u22 Z1100 22),Z4600,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2020,(R (R Z5126 u78 78) u90 90),Z2020,Z2020⟩,⟨Z2734,Z5803,Z2734,Z2734⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3800,Z7577,(R u1 Z206 1)⟩,⟨Z1315,(R (R Z4826 u90 90) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2213 43),Z5290,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,Z6426,Z2876,Z2876⟩⟩,⟨⟨(R Z404 u80 80),(R Z4104 u76 76),Z7726,(R Z404 u80 80)⟩,⟨Z1590,(R (R Z4947 u76 76) u84 84),Z1590,Z1590⟩,⟨(R u45 Z2336 45),(R (R Z5509 u90 90) u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3150 109),Z6850,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4376 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z5052 u76 76),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z5646 u90 90),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3302 124),Z7235,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1155,Z4692,Z1155,Z1155⟩,⟨Z2054,(R Z5146 u78 78),Z2054,Z2054⟩,⟨(R Z2783 u86 86),Z5831,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3575,Z7443,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,Z7485,(R u65 Z32 65)⟩,⟨Z1183,(R Z4750 u76 76),Z1183,Z1183⟩,⟨Z2078,(R Z5178 u78 78),Z2078,Z2078⟩,⟨Z2819,Z5865,Z2819,Z2819⟩⟩,⟨⟨Z309,Z3876,Z7627,Z309⟩,⟨Z1477,Z4885,Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z5333 u84 84),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4164 u78 78),Z7791,Z512⟩,⟨(R u96 Z1660 96),(R (R Z4985 u76 76) u90 90),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u16 Z2451 16),Z5560,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3201,Z7098,Z3201,Z3201⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z4462 u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u109 Z1931 109),(R (R Z5079 u78 78) u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2649 u60 60),(R Z5701 u91 91),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3385,Z7281,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7514,(R u65 Z71 65)⟩,⟨Z1199,Z4770,Z1199,Z1199⟩,⟨Z2094,(R Z5204 u84 84),Z2094,Z2094⟩,⟨Z2839,Z6300,Z2839,Z2839⟩⟩,⟨⟨Z340,Z3984,Z7657,Z340⟩,⟨Z1510,(R (R Z4912 u76 76) u78 78),Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z5368 u84 84),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),Z6784,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4202 u90 90),Z7839,(R u109 Z659 109)⟩,⟨Z1768,(R Z5005 u76 76),Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z5582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3236,Z7189,Z3236,Z3236⟩⟩,⟨⟨(R u22 Z1051 22),Z4520,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u70 Z1984 70),(R Z5111 u78 78),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2688 49),Z5741,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3488,Z7410,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3759,Z7556,Z161⟩,⟨(R u96 Z1247 96),(R Z4795 u84 84),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2176,(R Z5256 u91 91),Z2176,Z2176⟩,⟨Z2856,Z6350,Z2856,Z2856⟩⟩,⟨⟨Z363,(R (R Z4070 u76 76) u90 90),Z7697,Z363⟩,⟨Z1538,(R Z4931 u76 76),Z1538,Z1538⟩,⟨(R u109 Z2324 109),(R Z5398 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3099 124),Z6806,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z776,(R (R Z4264 u84 84) u90 90),Z776,Z776⟩,⟨(R u107 Z1830 107),(R Z5036 u76 76),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z5627 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3278,Z7216,Z3278,Z3278⟩⟩,⟨⟨(R u22 Z1108 22),Z4624,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2038,(R (R Z5131 u78 78) u91 91),Z2038,Z2038⟩,⟨(R u22 Z2750 22),Z5809,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3533,Z7428,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3821,Z7586,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1325,(R Z4834 u90 90),Z1325,Z1325⟩,⟨(R u43 Z2224 43),Z5296,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,Z6442,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z440 65),(R Z4118 u76 76),Z7772,(R u65 Z440 65)⟩,⟨(R Z1596 u32 32),(R (R Z4966 u76 76) u90 90),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2356 109),(R Z5516 u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3169,Z6854,Z3169,Z3169⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4400,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1877,(R Z5059 u78 78),Z1877,Z1877⟩,⟨Z2574,(R Z5658 u91 91),Z2574,Z2574⟩,⟨(R u96 Z3306 96),Z7240,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z1160,Z4708,Z1160,Z1160⟩,⟨Z2058,(R Z5159 u78 78),Z2058,Z2058⟩,⟨Z2787,Z5839,Z2787,Z2787⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33019 ok33019)
