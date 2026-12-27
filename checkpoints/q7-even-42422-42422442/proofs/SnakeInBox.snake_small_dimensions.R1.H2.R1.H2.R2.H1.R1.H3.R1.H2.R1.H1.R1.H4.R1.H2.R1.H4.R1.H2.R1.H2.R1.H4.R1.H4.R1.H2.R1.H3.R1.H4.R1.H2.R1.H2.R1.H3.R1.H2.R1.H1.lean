import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1153025966802305086) (lf 57349)) (node (lf 128105521160329) (lf 6862963493724590800912) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528711) (lf 7600977394952135344186) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 1153014971685486604) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 3195235) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124835161333661736) (lf 8855193846986918133790) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405666967755) (lf 8855446073854818779212) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718439) (lf 747678909252026388) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731948680) (lf 1080971122617221136) (lf 9731948680) (lf 9731948680)) (node (lf 66524279136297) (lf 9372062969021915398174) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 134155384815724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372063017957968363702) (lf 9002947946860493013028) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 253969) (lf 918841539252813888) (lf 253969) (lf 253969)) (node (lf 34638576148511) (lf 8855337969871575646252) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 8781587002582412951560) (lf 1827019) (lf 1827019)) (node (lf 70927023611969) (lf 104460852903984) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3522871) (lf 9445804950002544263272) (lf 1335443)) (node (lf 8633913990596238000266) (lf 9371765723749927010320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 9372062984415078187066) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 1098976173398310924) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 3825623061) (lf 7379517371482252951582) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 9150666047623862812768) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 8560117993903508357140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 927848736225869854) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475176) (lf 8264979106917989695528) (lf 136351858475176) (lf 136351858475176)) (node (lf 974919) (lf 639585917098639368) (lf 974919) (lf 974919)) (node (lf 136905641238713) (lf 936839989206581286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 12819325087) (lf 9371900847131911159852) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 1071934784021839884) (lf 2089183) (lf 2089183)) (node (lf 17248952513) (lf 140746079174704) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 9371810759746200797200) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 107759387836428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236821) (lf 7527136360068471586846) (lf 7852236821) (lf 7852236821)) (node (lf 114912858317001) (lf 14160855052) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 765702099828031524) (lf 16443662515) (lf 16443662515))) (node (node (lf 466965) (lf 864785697394393132) (lf 466965) (lf 466965)) (node (lf 103916399648923) (lf 8855446054063609479208) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023575) (lf 765686706665242632) (lf 2023575) (lf 2023575)) (node (lf 2056427) (lf 801734199408476202) (lf 2056427) (lf 2056427))) (node (node (lf 10846928731713944436742) (lf 1080987066810892384) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 96718788228421268288241712) (lf 8855301946572114755638) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 765702099425329164) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1098976173398786098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 16040419471) (lf 9150512881256066826256) (lf 16040419471) (lf 16040419471)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 765690005200125966) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898509) (lf 878301992559493136) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 8855355976573503766558) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178546321) (lf 130856044576816) (lf 132505178546321) (lf 132505178546321)) (node (lf 136905641205973) (lf 1153011673150652452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12617728148) (lf 1008913531129298998) (lf 12617728148) (lf 12617728148)) (node (lf 12953559227) (lf 7600896322462261133356) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 7674674271766769500168) (lf 15101272265) (lf 15101272265)) (node (lf 115457138711704186634616894) (lf 97863783039024) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 9371954895824997842998) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 846767993437601804) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 9445669815625443835960) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 9445777908613570691140) (lf 548875)) (node (lf 1044936279962468488) (lf 7600833256674315042832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512007) (lf 9371864826031473524794) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 104457765781516) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3211625) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 6862963501421172195358) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 9372026965513663807564) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 828743699055116308) (lf 1974385) (lf 1974385))) (node (node (lf 114358941237384) (lf 1144021517400522768) (lf 114358941237384) (lf 114358941237384)) (node (lf 466985) (lf 7379472340983537303592) (lf 466985) (lf 466985)) (node (lf 134704738771093) (lf 738665108095467528) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926621122665) (lf 1153011673151143972) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509813777) (lf 1008911880586788928) (lf 6509813777) (lf 6509813777)) (node (lf 11732696719620923932702) (lf 7822338316140471222316) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1663131) (lf 9445777875628221857800) (lf 1663131) (lf 1663131)) (node (lf 70926084087873) (lf 107759387836464) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7822257235954015617040) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 936849882931986444) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236851) (lf 9150404802561591132190) (lf 7852236851) (lf 7852236851)) (node (lf 62127843434513) (lf 950373879711924232) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 855765300309114900) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 253975) (lf 1080953531370700830) (lf 253975) (lf 253975)) (node (lf 34638710399027) (lf 8265006128515753967656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 6789068426640514777096) (lf 1777875) (lf 1777875)) (node (lf 141303956054201) (lf 801734195516145706) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6778331173) (lf 1008918479804039244) (lf 6778331173) (lf 6778331173)) (node (lf 140200551833759) (lf 9150666019036560490540) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 765693303332175884) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956119745) (lf 7674674294856513683506) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 882795696851320965) (lf 3359055) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403915789) (lf 8265042144118633463824) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 8855392024062220468288) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 114356457701388) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3441023) (lf 13892722831) (lf 13892722831)) (node (lf 11363716797751540088852) (lf 8855301933377975222302) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 132505178595529) (lf 122606552743972) (lf 132505178595529) (lf 132505178595529)) (node (lf 66528306159701) (lf 7010528450110397169700) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 1008900880973791267) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9372026945722454507560) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 828737101985349640) (lf 5973385289) (lf 5973385289)) (node (lf 17249034429) (lf 9445588743135569625130) (lf 17249034429) (lf 17249034429))) (node (node (lf 10847144912192639614982) (lf 1117024662070427760) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 9150485880549023481910) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 846766893925957644) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8560136028093227171896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583311) (lf 9371900831738748370960) (lf 16040583311) (lf 16040583311)) (node (lf 114912724082885) (lf 8855392028460266979400) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 882783596853985294) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473615) (lf 864780748316999696) (lf 3288473615) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 8855364983772758523934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966672) (lf 855785089840693304) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147507) (lf 9002812838871671652388) (lf 8121147507) (lf 8121147507))) (node (node (lf 12617728148) (lf 1144021519950659638) (lf 12617728148) (lf 12617728148)) (node (lf 1548475) (lf 7379562415175108132908) (lf 1548475) (lf 1548475)) (node (lf 778333) (lf 9445561702846107680776) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 855785088431358000) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 26940786647049) (lf 9371657637358869921808) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 7379562422871689527354) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1153012772662198284) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1071957873766793272) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8781695128555888640080) (lf 1204357)) (node (lf 58827831877675) (lf 9150359758868735950864) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 8265096210403906191418) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 7248150540) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812294115631236) (lf 3178861) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7718002739) (lf 7600833264370896437278) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092566125297806) (lf 8855446074954330406990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 81371108605972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 819744752982736926) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 8264916056523206393896) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109332) (lf 828737101985054728) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445950812216) (lf 1044926379994775590) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 794689) (lf 1080969474624847936) (lf 794689) (lf 794689)) (node (lf 140200686117051) (lf 9371864818334892130348) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 666610811518697484) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 114356457701424) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 9371783738148436525072) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 7600977398250670227520) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1098979471933243404) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094107685) (lf 7527109338470707314718) (lf 4094107685) (lf 4094107685)) (node (lf 62128917192781) (lf 116009482878988) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804368) (lf 1044916484659019796) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 7527172394363048755240) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777815) (lf 738665108900970504) (lf 1777815) (lf 1777815)) (node (lf 9445854497302812229816) (lf 882798990016774186) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125905692598437) (lf 954876383787122766) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260913) (lf 8264979114614571089974) (lf 35738356260913) (lf 35738356260913)) (node (lf 140752589668560) (lf 882786895388639244) (lf 140752589668560) (lf 140752589668560)) (node (lf 3187075) (lf 9445561725935851864114) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 12617883818) (lf 7600977371862391160848) (lf 12617883818) (lf 12617883818)) (node (lf 8634004080183119200394) (lf 9150593972437638709312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1153049056546455564) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 3342721) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855638) (lf 7600959365160463040542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595473) (lf 122606955397162) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131109) (lf 828752495148138532) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302683) (lf 1080958479508570156) (lf 1302683) (lf 1302683)) (node (lf 9224227824150619963546) (lf 7600878308063751618604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120967257) (lf 74774038839304) (lf 8120967257) (lf 8120967257)) (node (lf 140754267570364) (lf 8781695107665167712298) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 100616656707719) (lf 6198817656675055681552) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 9371864823832450269238) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 90167201529868) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 7674701319752812838968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 2751602697) (lf 2751602697)) (node (lf 130854635749518) (lf 9150666003643397701648) (lf 130854635749518) (lf 130854635749518)) (node (lf 13758972100) (lf 9372026963314640552008) (lf 13758972100) (lf 13758972100)) (node (lf 140203907735787) (lf 882783599538503694) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 900827137522073616) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 8855392005370522796062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680003) (lf 122607895412792) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 8560118002699601379364) (lf 16712130803) (lf 16712130803))) (node (node (lf 4228112399) (lf 918841538850160698) (lf 4228112399) (lf 4228112399)) (node (lf 1548461) (lf 8265006130714777223212) (lf 1548461) (lf 1548461)) (node (lf 761883) (lf 855758703239348232) (lf 761883) (lf 761883)) (node (lf 9445881518900173848766) (lf 1071957873766367280) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727649128457) (lf 7379454313390888255504) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 8265006138411358617658) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 846770192460890124) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 9445588753031174275132) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 9445804936808404729936) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 7822239221555506102288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 9150593969139103825978) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 828760191729549324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376418857106) (lf 9150359766565317345310) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523156041) (lf 9371954912317672259668) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084186217) (lf 801722104780570644) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 7084369471799921393704) (lf 136902151184553) (lf 136902151184553)) (node (lf 974937) (lf 74774038544392) (lf 974937) (lf 974937)) (node (lf 136905775554745) (lf 9002812839971183280166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 352291) (lf 1144019866924613667) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9371873825534146887724) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 846754799297871884) (lf 1040479) (lf 1040479)) (node (lf 17249018097) (lf 1099005860212703280) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 7822284257551779889168) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 9150503900445091135552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 103361341259788) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852204069) (lf 8855274911780210950174) (lf 7852204069) (lf 7852204069)) (node (lf 53331750363153) (lf 14965669900) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663492304) (lf 1153002877058121748) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 819742003734659206) (lf 927848736896958504) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124557991190806554) (lf 8855355982071061905448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023647) (lf 738665112927502344) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1071950177184907306) (lf 2056315) (lf 2056315))) (node (node (lf 8412490009117514285188) (lf 1144027568137027662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 7379562420672666271798) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 1071938082556772364) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 936846586276347954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 11476983951) (lf 9150503874056812068880) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162573) (lf 9372062987713613070400) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 1099009158747635724) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1187857) (lf 878288798419763216) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 9150485867354883948574) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 116011630624816) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641320661) (lf 1044925280483147812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671579283) (lf 878304194132918326) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 9150404810258172526636) (lf 4094124077) (lf 4094124077)) (node (lf 991321) (lf 7674647250169005228040) (lf 991321) (lf 991321)) (node (lf 2089087) (lf 828760191729549360) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663461) (lf 7084261372214724771856) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 765703198936973324) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8560172056890246201400) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 6862945487022662680606) (lf 62125695672337) (lf 62125695672337)) (node (lf 100948774286038799349235726) (lf 8265096220299510841420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 7674584206371291693076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 1008895936393117712) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 9150593953745941037086) (lf 8120639543) (lf 8120639543)) (node (lf 1990867) (lf 127557509677160) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 846766897147379748) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459926) (lf 1080971125435793466) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956091) (lf 7527172396562072010796) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 8781532959386884407304) (lf 1007691) (lf 1007691)) (node (lf 70927023808609) (lf 936852081955274800) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 128105521160359) (lf 8264898028930557345808) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 7527172404258653405242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1044928579017981964) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 882809987817570366) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8560226106682844512324) (lf 90117)) (node (lf 828755251310133384) (lf 7084324422609508073488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181895) (lf 8265060181606887161914) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 97859890708492) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 11216124826914660876304) (lf 9150341752166807830558) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858300559) (lf 9150593979034708475980) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 765693303735009300) (lf 16040911055) (lf 16040911055))) (node (node (lf 114358941237384) (lf 1116971880478695440) (lf 114358941237384) (lf 114358941237384)) (node (lf 8120639543) (lf 6715389554328785485864) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 1153052361456877678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 1044925280752042020) (lf 2039929) (lf 2039929))) (node (node (lf 532511) (lf 927848738507571264) (lf 532511) (lf 532511)) (node (lf 69823216705591) (lf 9150485875051465343020) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 9002947931467330224136) (lf 1826971) (lf 1826971)) (node (lf 70926621089889) (lf 1098982770468175920) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1153055653616320620) (lf 1597587)) (node (lf 1417261) (lf 7084387473004291375120) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 1153019369732063244) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 7852204083) (lf 7822239229252087496734) (lf 7852204083) (lf 7852204083)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991999184976) (lf 828743702544842772) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295408773) (lf 954870333990141982) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780456) (lf 9371783751342576058408) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 581655) (lf 7674485120582419595272) (lf 581655) (lf 581655)) (node (lf 136905641107641) (lf 1044926380263669798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 17114325179) (lf 8855446056262632734764) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 1098956382188716044) (lf 1826975) (lf 1826975)) (node (lf 17248821441) (lf 1153055653616320560) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 7527172381168909221904) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9150512907644345892928) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 1071964470836232204) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 7852040213) (lf 7600923336363444011038) (lf 7852040213) (lf 7852040213)) (node (lf 123709085573325) (lf 14966161420) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 6567806592340562624548) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825377289) (lf 878307491996762156) (lf 3825377289) (lf 3825377289)) (node (lf 138001394393267) (lf 9150593959243499175976) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056379) (lf 828755797172748330) (lf 2056379) (lf 2056379))) (node (node (lf 10847144912192706764834) (lf 1080987068958376032) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691421881) (lf 9150449851752004452406) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876163) (lf 90163174998028) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1153019369732538418) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 12819161231) (lf 8265096187314162008080) (lf 12819161231) (lf 12819161231)) (node (lf 100344827885064449117683724) (lf 8265069196502723313736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148748914294828) (lf 765690009226657806) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1140973577) (lf 837748700024881168) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841255) (lf 9150503881753393463326) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353681) (lf 140751649374256) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443547861) (lf 6789203550022498926628) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261716) (lf 1080963977066709046) (lf 1261716) (lf 1261716)) (node (lf 12953559227) (lf 8264979109117012951084) (lf 12953559227) (lf 12953559227)) (node (lf 16711950553) (lf 8560117987306438590472) (lf 16711950553) (lf 16711950553)) (node (lf 115457138711704186097745982) (lf 1071954575231434800) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727649128487) (lf 8264852992934283558928) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 9150666024534118629430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 91266713174028) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1044936275868319800) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 1071964470836559940) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 7822194185559232315408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503843527) (lf 7822347331036307374138) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 107756703318028) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3959873587) (lf 7084324430306089467934) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 9372062994310682837068) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 882786895388868628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13959831688) (lf 878294296917508126) (lf 13959831688) (lf 13959831688)) (node (lf 8120639529) (lf 7527046293573482151976) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 765686706262343688) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621024313) (lf 9445831934216913190948) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6510092319) (lf 1008911876090257472) (lf 6510092319) (lf 6510092319)) (node (lf 11732696719620923899934) (lf 8265060173910305767468) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 2056347) (lf 1071931485487726600) (lf 2056347) (lf 2056347)) (node (lf 14167680478939081080896) (lf 1071964470836232240) (lf 14167680478939081080896) (lf 14167680478939081080896)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 8264979093723850162192) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 1044936275599491084) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3422855189) (lf 9371765731446508404766) (lf 3422855189) (lf 3422855189)) (node (lf 53331750395977) (lf 1004417075240370184) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279994892218925104) (lf 882786898073387028) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 450583) (lf 1080971123556745246) (lf 450583) (lf 450583)) (node (lf 33539064487979) (lf 8855301938875533361192) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 7674512142180183867400) (lf 1827033) (lf 1827033)) (node (lf 136904835801273) (lf 828755793683021866) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3020201989) (lf 1080976073842098252) (lf 3020201989) (lf 3020201989)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564909264) (lf 81367081844748) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303419248833) (lf 8560118010396182773810) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 8855337954478412857360) (lf 59927477723149) (lf 59927477723149)) (node (lf 7181295691) (lf 9150539929242110165056) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 1153035862406725644) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 11363716799950965997588) (lf 9150449838557864919070) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 114912858284177) (lf 1004417077119418404) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121131123) (lf 765702103854563364) (lf 8121131123) (lf 8121131123))) (node (node (lf 3959676955) (lf 1008900885470511148) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 7084369473998944649260) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 855758700152225800) (lf 8120901717) (lf 8120901717)) (node (lf 16846332093) (lf 882798992701292586) (lf 16846332093) (lf 16846332093))) (node (node (lf 12282306727) (lf 1144046259834699888) (lf 12282306727) (lf 12282306727)) (node (lf 106115624304824) (lf 8265060179407863906358) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 855774093314916364) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 846777892263657528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 104465014505614) (lf 8855446040869469945872) (lf 104465014505614) (lf 104465014505614)) (node (lf 114362968260804) (lf 9150539933640156676168) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574799) (lf 936826793187737614) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398543) (lf 864770297789153296) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 9150512888952648220702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906933904) (lf 1004417078461595704) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523817079) (lf 9445534696641506197540) (lf 8523817079) (lf 8523817079))) (node (node (lf 1540244) (lf 878307492936286266) (lf 1540244) (lf 1540244)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 7674692286165279014920) (lf 761939) (lf 761939)) (node (lf 9445881521099734106334) (lf 936849882931986480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727649128485) (lf 6346436645261274316816) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 7527136375461634375738) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 93461709930508) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 1098979471933669432) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 9003056057440805912656) (lf 1597573)) (node (lf 10994520700901422022666) (lf 9371720687753653223440) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259987013) (lf 8855392020763685584954) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 130849266073612) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 7822194193255813709854) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125265038) (lf 9372062995410194464846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084202601) (lf 1071938082557001748) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 8855211866882985787432) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 855758700151930888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643491687329514818043960) (lf 91266713255974) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6510092305) (lf 1080969471201927232) (lf 6510092305) (lf 6510092305)) (node (lf 12953575607) (lf 7822347323339725979692) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 738668406630367244) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 1153035862406725680) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 7379562399781945344016) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668971721) (lf 7822338327135587500096) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 1153022668266995724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43432789794827) (lf 3424633) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094107669) (lf 7600896314765679738910) (lf 4094107669) (lf 4094107669)) (node (lf 53331750395921) (lf 122606552645644) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753663541480) (lf 8781695095570539806740) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10671546503) (lf 878296496611885096) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665770) (lf 7600959370658021179432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023635) (lf 6789140484234552836104) (lf 2023635) (lf 2023635)) (node (lf 9187586568371679461560) (lf 936842186350526506) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125905424130181) (lf 1008919579315667022) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356228145) (lf 8855274924974350483510) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564909264) (lf 936830091722391564) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195139) (lf 9445579740334361378866) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 103365704237220) (lf 7822338300747308433424) (lf 103365704237220) (lf 103365704237220)) (node (lf 1679437) (lf 9371954901322555981888) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 130849266565132) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 107215269134371) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 7822320294045380313118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 97862105317424) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131093) (lf 846766893926055972) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269907) (lf 1080971124496269356) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 7822239236948668891180) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 1071931485487235080) (lf 794713) (lf 794713)) (node (lf 17181917372) (lf 1071950177185398826) (lf 17181917372) (lf 17181917372))) (node (node (lf 12282290311) (lf 6346391609265000529936) (lf 12282290311) (lf 12282290311)) (node (lf 1597507) (lf 8855364996966898057270) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1071946878649925644) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 8560145035292481929272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899086345) (lf 3375457) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605737) (lf 9372026932528314974224) (lf 35737416605737) (lf 35737416605737)) (node (lf 13960323268) (lf 9372062992111659581512) (lf 13960323268) (lf 13960323268)) (node (lf 16175194347) (lf 936826795067047950) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288473613) (lf 918813493921603600) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 9150539910550412492830) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 1153044112502423608) (lf 679955) (lf 679955)) (node (lf 17114800375) (lf 828752498637864996) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 927848738104918074) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 1098979471933243440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 89464347826477860678582280) (lf 7527028265980833103888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7822338331541218279556) (lf 8855301948771138011194) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 855777391849848844) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 936852083834486844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1071984262045859944) (lf 1597575)) (node (lf 12550774955) (lf 8264961079325340647440) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 882803388063301644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 3211631) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273685835922) (lf 9371720695450234617886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 9150666041026793046100) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 9445534687845413175316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425491) (lf 900809546275553310) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897448) (lf 8855256902879259574312) (lf 105565532897448) (lf 105565532897448)) (node (lf 729111) (lf 1071931485486940168) (lf 729111) (lf 729111)) (node (lf 141303956300009) (lf 9445561719338782097446) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 417827) (lf 1144019866924638272) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 8265096202707324796972) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 882783596853706764) (lf 778271) (lf 778271)) (node (lf 17249018081) (lf 1153049056546455600) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 8265006115321614434320) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 9371864829330008408128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 1153024867290284044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593097067841052678) (lf 3539321) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7852204053) (lf 9150422816960100646942) (lf 7852204053) (lf 7852204053)) (node (lf 62127843385361) (lf 122607894986764) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 747687701318516772) (lf 1990771) (lf 1990771))) (node (node (lf 188425) (lf 1008913530189774888) (lf 188425) (lf 188425)) (node (lf 105016045559987) (lf 8265096200508301541416) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826967) (lf 747672308155727880) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 1098971775351783466) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362575921) (lf 7527136373262611120182) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 1098959680723648524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1044932977333436466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 16040419495) (lf 9371864802941729341456) (lf 16040419495) (lf 16040419495)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1153055653616320524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 774698303698001936) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091735) (lf 9371846796239801221150) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 122608700391472) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662549) (lf 90167201628196) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 878307492667850806) (lf 10671579275) (lf 10671579275)) (node (lf 4362575917) (lf 9371765739143089799212) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 801715507710803976) (lf 15101272277) (lf 15101272277)) (node (lf 70927023792239) (lf 855781789896425520) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 31338833174565) (lf 7379409277394614468624) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 9371900852629469298742) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 91262686642188) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 9445615772429915291704) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446953) (lf 7084306415907579953182) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465358) (lf 8855392030659290234956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 738671709997269012) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957257) (lf 1008885487811190800) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 9371954882630858309662) (lf 4362543159) (lf 4362543159)) (node (lf 1728659) (lf 127558314983528) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 9445579732637779984420) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 1116999922454822970) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356211743) (lf 7600959372857044434988) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 9445615746041636225032) (lf 614427) (lf 614427)) (node (lf 70927023808577) (lf 103361341259824) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 101716168319113) (lf 8855193839290336739344) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7822320309438543102010) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 93465736462348) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 1044939574403203134) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 936856481880997956) (lf 90119)) (node (lf 1044936279962468516) (lf 7379472327789397770256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217785703672605851654) (lf 8855355991966666555450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 101158828245004) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124835161333661712) (lf 9371702681051725103134) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 131405666967751) (lf 9371954907919625748556) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 765693307761541140) (lf 17114718415) (lf 17114718415))) (node (node (lf 114358941237384) (lf 1116999919636250640) (lf 114358941237384) (lf 114358941237384)) (node (lf 532537) (lf 6862963506918730334248) (lf 532537) (lf 532537)) (node (lf 102762974726248130400632852) (lf 639585914816921608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621139061) (lf 1071946878650515492) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 794655) (lf 954870336271843392) (lf 794655) (lf 794655)) (node (lf 69823216705567) (lf 9371846803936382615596) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 9445669789237164769288) (lf 1728667) (lf 1728667)) (node (lf 70926621089857) (lf 1153025966801928240) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7158066364012550996100) (lf 3195197) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7379535378184181071888) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 7600959383852160712768) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 846777889042399244) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42332338626571) (lf 3441009) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094058533) (lf 8264961087021922041886) (lf 4094058533) (lf 4094058533)) (node (lf 44535523123217) (lf 9372063005305799114848) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225344864161882050265136) (lf 9445561709443177447444) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 116558232961156) (lf 1008895937332641822) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261800) (lf 7379562412976084877352) (lf 136352328261800) (lf 136352328261800)) (node (lf 974871) (lf 639585921125171208) (lf 974871) (lf 974871)) (node (lf 141303956185305) (lf 1098969576329019430) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9150593961442522431532) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 738671705165299724) (lf 1843297) (lf 1843297)) (node (lf 141303956250849) (lf 6936804531906789441586) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 7600959357463881646096) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9371873836529263165504) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1098986069003108364) (lf 1925227) (lf 1925227))) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 11363464596172407341076) (lf 7822284265248361283614) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 114912858316945) (lf 122605479002132) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 6789167521225479897124) (lf 16846315699) (lf 16846315699))) (node (node (lf 466953) (lf 918828887084204067) (lf 466953) (lf 466953)) (node (lf 103916399583387) (lf 9371954888128416448552) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 765686710691774472) (lf 1777753) (lf 1777753)) (node (lf 17114816699) (lf 846770195682263082) (lf 17114816699) (lf 17114816699))) (node (node (lf 10847144904496058220550) (lf 1117015865977405536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744829) (lf 9371810780636921724982) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876131) (lf 801730896981164044) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 9445831941913494585394) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 16040583335) (lf 8855391997673941401616) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947084) (lf 8855365006862502707272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 828740400520232974) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 878304191582781456) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841239) (lf 9371864810638310735902) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966728) (lf 116010422992946) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1117027414004498644) (lf 6936777502612443775012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12617728148) (lf 1080971125167358006) (lf 12617728148) (lf 12617728148)) (node (lf 12685107373) (lf 8855274919476792344620) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 828737105475076104) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711701987074490430) (lf 1098976173398310960) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241161) (lf 8855148803294062952464) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 9372026953419035902006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1071947978161569804) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 8781695115361749106744) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1098986069003436100) (lf 1106053)) (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 9150512904345811009594) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 114354578391052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717969971) (lf 7379472335485979164702) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092566125297862) (lf 9150539936938691559502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202605) (lf 936830091722620948) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3422724115) (lf 774708756708950046) (lf 3422724115) (lf 3422724115)) (node (lf 991289) (lf 7600833269868454576168) (lf 991289) (lf 991289)) (node (lf 1098997070630109380) (lf 74770012012552) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943320) (lf 765703199339659302) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 532497) (lf 1008913531800387648) (lf 532497) (lf 532497)) (node (lf 106115691405495) (lf 8855355984270085161004) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126021966727823514) (lf 1098953083654602760) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17249067257) (lf 1098986069003108400) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 8855274904083629555728) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 9150485886046581620800) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 101162317971468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154917) (lf 7084387480700872769566) (lf 7852154917) (lf 7852154917)) (node (lf 62127843418185) (lf 116007604420616) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 936830093601931284) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691241495) (lf 1116999920575774750) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 9150449844055423057960) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 666607518889443336) (lf 1777863) (lf 1777863)) (node (lf 9445854497302812360920) (lf 846770192460939306) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88255274378863047984037892) (lf 1117004870861127756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 9372062976718496792620) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709958062288) (lf 801722100888010764) (lf 123709958062288) (lf 123709958062288)) (node (lf 9482770504547611443392) (lf 828760195219259442) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059301) (lf 9150485859658302554128) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 9371900858127027437632) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133265261412394) (lf 127550597431308) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 116009483468836) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679253) (lf 9445498667844487168036) (lf 7852679253) (lf 7852679253))) (node (node (lf 3959644179) (lf 1008900880973979692) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 7379517379178834346028) (lf 138001260109995) (lf 138001260109995)) (node (lf 729173) (lf 936823494652854280) (lf 729173) (lf 729173)) (node (lf 17248985277) (lf 936842188229836842) (lf 17248985277) (lf 17248985277))) (node (node (lf 11342766215) (lf 1144050655733727352) (lf 11342766215) (lf 11342766215)) (node (lf 140750441922748) (lf 8855355989767643299894) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 936838887815544844) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 9002857885863061717048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751537159) (lf 3391835) (lf 2751537159) (lf 2751537159)) (node (lf 130854635782310) (lf 9150593946049359642640) (lf 130854635782310) (lf 130854635782310)) (node (lf 114362968260804) (lf 9371900862525073948744) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324303) (lf 78072573722638) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 878307490117713936) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 9371873817837565493278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609772716176) (lf 1044936275599712312) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147447) (lf 7010591500505180471332) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 900822190994817082) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 7600923344060025405484) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 846751503984590856) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 1044936275599491120) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112224777) (lf 6862945479326081286160) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 7600923351756606799930) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 801734195516096524) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 1153022668267421752) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1071971067906326608) (lf 1138823)) (node (lf 10994736881380184383522) (lf 6863008529720864587792) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 40136939708425) (lf 9150539925943575281722) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 134148203610124) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376620322978) (lf 8264916051025648255006) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092016033906830) (lf 8855446078252865290324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 1098959680723877908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 878304192522305566) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 9150359772062875484200) (lf 136902151184567) (lf 136902151184567)) (node (lf 778329) (lf 882780298318807048) (lf 778329) (lf 778329)) (node (lf 113643749955258445145505848) (lf 1098969576328527910) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 8265069181109560524844) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 747675606019325964) (lf 794719) (lf 794719)) (node (lf 141304358904033) (lf 127550597431344) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 7527136352371890192400) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 8265060184905422045248) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 855787287454646284) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852236857) (lf 7822257243650597011486) (lf 7852236857) (lf 7852236857)) (node (lf 62127843418129) (lf 122606955347980) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957392) (lf 1071938082557493268) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282224791) (lf 878307491728326696) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 7822320299542938452008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 7674584199774221926408) (lf 1728663) (lf 1728663)) (node (lf 9445854497302006923448) (lf 1044928579018031146) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 774711505958748292) (lf 1080977173353726030) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362592305) (lf 9150422830154240180278) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 1044916484389896204) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 855781792983531570) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 4764852231) (lf 4764852231)) (node (lf 12617883812) (lf 8265060158517142978576) (lf 12617883812) (lf 12617883812)) (node (lf 59928820162629) (lf 9150666030031676768320) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 134148204101644) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 734173610343907344) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091763) (lf 8265042151815214858270) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912724066449) (lf 122607492284464) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852564565) (lf 855774093315014692) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 8264961094718503436332) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 1098953083654111240) (lf 8120901705) (lf 8120901705)) (node (lf 16779215036) (lf 1098971775352274986) (lf 16779215036) (lf 16779215036))) (node (node (lf 8486322021408760414342) (lf 6715326490739862650896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 9150512902146787754038) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1098968476816801804) (lf 1597603) (lf 1597603)) (node (lf 3293455) (lf 855785091518414904) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695672361) (lf 9372062961325334003728) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028331806735) (lf 7822347340931912024140) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 738671705970737172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957261) (lf 918841536031588368) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 9371900839435329765406) (lf 4362543159) (lf 4362543159)) (node (lf 1745107) (lf 122608298065982) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 9445561718239270469668) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014032031887) (lf 954870335869190202) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 8560172030501967134728) (lf 1007699) (lf 1007699)) (node (lf 2105473) (lf 1153022668266995760) (lf 2105473) (lf 2105473))) (node (node (lf 101716168335525) (lf 7600815242275805528080) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 882798990016725004) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 1153024867290677308) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 1099005860212736104) (lf 1204363)) (node (lf 15772000427) (lf 8855256889685120040976) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 9150666026733141884986) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 1044932977064558604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 4094107699) (lf 6863008537417445982238) (lf 4094107699) (lf 4094107699)) (node (lf 62127843434573) (lf 9372026969911710318676) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084186161) (lf 7010591491709087449108) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5704425477) (lf 900827138461597726) (lf 5704425477) (lf 5704425477)) (node (lf 1116998273120780456) (lf 7084387486198430908456) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 680007) (lf 1098953083653816328) (lf 680007) (lf 680007)) (node (lf 141303956283625) (lf 855775195913764902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351843) (lf 1144021520621748288) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 8855392013067104190508) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 936826793187459084) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 130849266565168) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 8855301925681393827856) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 7822347334334842257472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 104460852903948) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 4093943829) (lf 9371783745845017919518) (lf 4093943829) (lf 4093943829)) (node (lf 62128917192721) (lf 116011227922444) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219))) (node (node (lf 466967) (lf 1080971124227833896) (lf 466967) (lf 466967)) (node (lf 105016045559979) (lf 8855392010868080934952) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023623) (lf 7674593206973476683784) (lf 2023623) (lf 2023623)) (node (lf 2089211) (lf 1153014971685535786) (lf 2089211) (lf 2089211))) (node (node (lf 1026915284114751620) (lf 1080980471888609364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 70922862534705) (lf 7822284278442500816950) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 1153002877057400844) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 8781695112063214223410) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (node (lf 12819193999) (lf 7822347307946563190800) (lf 12819193999) (lf 12819193999)) (node (lf 59929625468941) (lf 7822338331533634011208) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 738668407435853838) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1140973581) (lf 774698305241579536) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 7822338308443889827870) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 14160855088) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114405) (lf 1071946878650023972) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550660251) (lf 918841538581725238) (lf 12550660251) (lf 12550660251)) (node (lf 1423172670715281452) (lf 7084387488397454164012) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 7010591485112017682440) (lf 14564368585) (lf 14564368585)) (node (lf 70927023726655) (lf 882803388063301680) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 22542605918217) (lf 7526983229984559317008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 8855446061760190873654) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 801731996492808204) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 8560226100085774745656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695639569) (lf 7379454321087469649950) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929432590) (lf 9150539935839179931724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 9445471637450629873684) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398537) (lf 1008913528579162128) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023607) (lf 9150666011339979096094) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1153049056546455635) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 855774096402137124) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 1144021520219095098) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956087) (lf 7822320301741961707564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 8560226073697495678984) (lf 1007643) (lf 1007643)) (node (lf 70927023743073) (lf 1071960072789655600) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 128105521160357) (lf 9371702673355143708688) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 8855337977568157040698) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1071950177184858124) (lf 7449927719) (lf 7449927719)) (node (lf 3457321) (lf 9003056047545201262654) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548871) (lf 3326251) (lf 1044942872938086468) (lf 548871)) (node (lf 1044928033423917192) (lf 7527046280379342618640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 9150503897146556252218) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 103358119936012) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3342691) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124835161333628944) (lf 6715389548831227346974) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 131405666967695) (lf 9150666036628746534988) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 801722100888240148) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13959831694) (lf 1143993478645571600) (lf 13959831694) (lf 13959831694)) (node (lf 8120705081) (lf 7084324435803647606824) (lf 8120705081) (lf 8120705081)) (node (lf 102762974708232082422267924) (lf 666607512983797768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 70926621139049) (lf 1098968476817391652) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 4362330129) (lf 1008911876090232867) (lf 4362330129) (lf 4362330129)) (node (lf 69823216672799) (lf 7600977387255553949740) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 8781695088973470040072) (lf 2056395) (lf 2056395)) (node (lf 70926620958785) (lf 936856480001851440) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 7527109330774125920272) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 855785088431357964) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094058517) (lf 8855256897381701435422) (lf 4094058517) (lf 4094058517)) (node (lf 62128917192783) (lf 9372063014101892137072) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 9445579723841686962196) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7527136365566029725736) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 666607514862911496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303956185273) (lf 1153012772662771750) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3020234789) (lf 1144024269602144328) (lf 3020234789) (lf 3020234789)) (node (lf 17114325175) (lf 9371954890327439704108) (lf 17114325175) (lf 17114325175)) (node (lf 106390194929471084095537232) (lf 747678904554258444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141303956250817) (lf 7010591508201761865778) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 7822320286348798918672) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181279307) (lf 8265096213702441074752) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1153029265336860684) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966112276) (lf 8265006123018195828766) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709085573321) (lf 116009482977316) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 6936741473815424745508) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832359645192) (lf 918828892922937388) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 138001394393259) (lf 9150666016837537234984) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 801715503818473480) (lf 6510288981) (lf 6510288981)) (node (lf 17249034485) (lf 855777394937020458) (lf 17249034485) (lf 17249034485))) (node (node (lf 88859811120682653817520134) (lf 1144037463741677664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 8855337975369133785142) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 828752495148040204) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7231970454783723536440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 16040386703) (lf 9150539902853831098384) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114897932) (lf 9150512912042392404040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 846754799298150414) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44531361898505) (lf 864770297587589136) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322675) (lf 8265069173412979130398) (lf 135802505322675) (lf 135802505322675)) (node (lf 8855378520966094717072) (lf 122607492759602) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 801730900873592868) (lf 2023543) (lf 2023543))) (node (node (lf 1540250) (lf 1116999922186387510) (lf 1540250) (lf 1540250)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454554312) (lf 9002839845076273135624) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 115457101795695841518534718) (lf 1153019369732063280) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31339370061861) (lf 9150296708473952649232) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 9372062982216054931510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1098969576328445964) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 9445777902016500924472) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1153029265337188420) (lf 1138821)) (node (lf 32438613270539) (lf 8855211853688846254096) (lf 32438613270539) (lf 32438613270539)) (node (lf 8486430125394151096454) (lf 9371873833230728282170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 127550328537100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900812294115631238) (lf 3457387) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3959840787) (lf 7527046288075924013086) (lf 3959840787) (lf 3959840787)) (node (lf 8191291231262545068174) (lf 9371900865823608832078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 1044916484390125588) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 7822194198753371848744) (lf 8120705081) (lf 8120705081)) (node (lf 972894631594852500) (lf 801715503818178568) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445950943288) (lf 765703203366191142) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 794641) (lf 1080969471201902627) (lf 794641) (lf 794641)) (node (lf 12953575611) (lf 9150503889449974857772) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 1152996279988355080) (lf 6510321749) (lf 6510321749)) (node (lf 17249067249) (lf 1153029265336860720) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150422809263519252496) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 9371846814931498893376) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 1071957873766367244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 7379535385880762466334) (lf 7852154901) (lf 7852154901)) (node (lf 44535388905489) (lf 1152996279988248584) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419314385) (lf 9002947938064399990804) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546515) (lf 1144003926154002462) (lf 10671546515) (lf 10671546515)) (node (lf 32439015923739) (lf 9371810772940340330536) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (node (lf 9445854497302812360888) (lf 855777391849898026) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552453) (lf 1144026468625399884) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 828743699054886924) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 103365704237220) (lf 9371846788543219826704) (lf 103365704237220) (lf 103365704237220)) (node (lf 13758980235) (lf 8855446067257749012544) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1099005860212703244) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 7527172388865490616350) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573265) (lf 122606553235492) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306045013) (lf 801730896981262372) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959644171) (lf 1008913530458210348) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 7527091331768779194412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288969) (lf 1044909887320358920) (lf 6510288969) (lf 6510288969)) (node (lf 17181917428) (lf 1044928579286925354) (lf 17181917428) (lf 17181917428))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 140750441922744) (lf 9150503894947532996662) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1044925280483049484) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 9445579743632896262200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899020805) (lf 3490139) (lf 4899020805) (lf 4899020805)) (node (lf 130853293572238) (lf 9371954874934276915216) (lf 130853293572238) (lf 130853293572238)) (node (lf 13960323274) (lf 8855446071655795523656) (lf 13960323274) (lf 13960323274)) (node (lf 13503521126143666995278) (lf 1152999578522746894) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175837705) (lf 900799095143686160) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 8265096195010743402526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 116010825646136) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 7674674287159932289060) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080563215) (lf 900827140340645946) (lf 2080563215) (lf 2080563215)) (node (lf 1581245) (lf 7822284272944942678060) (lf 1581245) (lf 1581245)) (node (lf 1007709) (lf 7674701293364533772296) (lf 1007709) (lf 1007709)) (node (lf 9445881521099197104318) (lf 101162317971504) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31339370061833) (lf 7084306408210998558736) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 7822284280641524072506) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 828755793682972684) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 855787290541670460) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1153035862406955088) (lf 1204359)) (node (lf 10994736873683535806474) (lf 7084369458605781860368) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259986953) (lf 8855446063959214129210) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 140746078683148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 8855211861385427648542) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 70926084202545) (lf 1153002877057630228) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12013756563) (lf 864780749256523806) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 9371720700947792756776) (lf 136901614297257) (lf 136901614297257)) (node (lf 729159) (lf 936823494652559368) (lf 729159) (lf 729159)) (node (lf 113643749955257345633878072) (lf 801732000385220646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 319523) (lf 1116999922857476160) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 9150512896649229615148) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 78068546912268) (lf 778319) (lf 778319)) (node (lf 141304358772929) (lf 1071984262045827120) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 7600923328666862616592) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 8855355995265201438784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 936852081955274764) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961376916589078724614) (lf 3473785) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3825508373) (lf 8264979101420431556638) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192777) (lf 14160363532) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541456) (lf 1098959680724369428) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159239) (lf 900827139132686376) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9371846801737359360040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 8560027915313891016712) (lf 1827015) (lf 1827015)) (node (lf 9445854496202495295672) (lf 93465736511530) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1026915284316102818) (lf 1117005970372755534) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 70922862583857) (lf 9371783759039157452854) (lf 70922862583857) (lf 70922862583857)) (node (lf 827459) (lf 81371108376588) (lf 827459) (lf 827459)) (node (lf 3252619) (lf 882803390747803698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 12819194023) (lf 8855355968876922372112) (lf 12819194023) (lf 12819194023)) (node (lf 44535388872717) (lf 9372026958916594040896) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712141) (lf 140746079174668) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7600770206283894702214) (lf 711647910458277904) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957927) (lf 8855337962174994251806) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 122607894986800) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114419) (lf 936838887815643172) (lf 16712114419) (lf 16712114419))) (node (node (lf 1532059) (lf 1144021519279570988) (lf 1532059) (lf 1532059)) (node (lf 35738222026797) (lf 8855256905078282829868) (lf 35738222026797) (lf 35738222026797)) (node (lf 729161) (lf 1152996279987863560) (lf 729161) (lf 729161)) (node (lf 17181868220) (lf 1153014971686027306) (lf 17181868220) (lf 17181868220))) (node (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 8265096208204882935862) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1153011673150554124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326223) (lf 9002866893062316474424) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4899282953) (lf 3440993) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446957) (lf 6346436652957855711262) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929465414) (lf 8855365009061525962828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 6567779561946705330196) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398541) (lf 1008885487810928656) (lf 44533509398541) (lf 44533509398541)) (node (lf 466999) (lf 8855446048566051340318) (lf 466999) (lf 466999)) (node (lf 1728707) (lf 1099000918584492112) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 7010609514903689986084) (lf 16712130743) (lf 16712130743))) (node (node (lf 999886538786652302) (lf 1008913531397734458) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 882780301003620360) (lf 679963) (lf 679963)) (node (lf 70927023808625) (lf 855787287454646320) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 128104447402149) (lf 7822176171160722800656) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9371810782835944980538) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 936842186350477324) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 9445831947411052724284) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 1153049056546488424) (lf 1597579)) (node (lf 15771984011) (lf 9150404794865009737744) (lf 15771984011) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 9372026955618059157562) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 97863783038988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 3825623077) (lf 7084369466302363254814) (lf 3825623077) (lf 3825623077)) (node (lf 44535523155985) (lf 9372062998708729348180) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084153393) (lf 7674674278363839266836) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 696341) (lf 918841536971112478) (lf 696341) (lf 696341)) (node (lf 136352328261814) (lf 7379535391378320605224) (lf 136352328261814) (lf 136352328261814)) (node (lf 974931) (lf 1152996279987568648) (lf 974931) (lf 974931)) (node (lf 141303956283577) (lf 882796793678037030) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 9150539918246993887276) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 78072573444108) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 134148204101680) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 9150449830861283524624) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 8265069192104676802624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 1153025966801928204) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 7852236837) (lf 7379562407478526738462) (lf 7852236837) (lf 7852236837)) (node (lf 101553901283135817486237712) (lf 122608297689100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577896691) (lf 747687705345048612) (lf 16577896691) (lf 16577896691))) (node (node (lf 172041) (lf 1144021519011135528) (lf 172041) (lf 172041)) (node (lf 103916399648939) (lf 9371900844932887904296) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 8560036922513145774088) (lf 1630359) (lf 1630359)) (node (lf 2056435) (lf 6789203553321033809962) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 8657575985) (lf 8265006136212335362102) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 747687700647411724) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1071954575231909938) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 16040583339) (lf 8855364976076177129488) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 738668411462385678) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26939175854093) (lf 819734301515366416) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107859607) (lf 8265060166213724373022) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 14966161456) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114389) (lf 1098968476816900132) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684845205) (lf 927848737836482614) (lf 12684845205) (lf 12684845205)) (node (lf 106115557187757) (lf 7379535393577343860780) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711885013) (lf 7231952413996934955016) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 1044932977064558640) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727112241189) (lf 7600770206279531741200) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 828753594659684364) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 9002947957855609290808) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111943) (lf 3162467) (lf 110512261111943) (lf 110512261111943)) (node (lf 11215908654132547092496) (lf 8264898036627138740254) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858300615) (lf 9371900864724097204300) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718443) (lf 6567788569145960087572) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 1080943082922860560) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655849) (lf 9372026940224896368670) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 134154579509356) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 936838889694953508) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 8265042159511796252716) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 936823496532164616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023743041) (lf 882809985133166640) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912811079) (lf 9150485882748046737466) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 1098971775351734284) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1098982770468552766) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p27815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75c17181c30fe61ec414642e39a9a07f46be8d7f0d3635ac0fa8d3d0bf2075c1678d6f051a1ec43f9825d038a014c691428d90120b8a003d07503fa35f40fa8d3d0bf205846ac81d71a86428453e828d10021ed43fa81c5000e35fc2ed83b8836741d40b08d5920e6011c0d980431a56251e6b98d171afe11cc22d8946a0e741d40fe8d7d03ea34f42fc81611ab206740de85d90bea17cc6bf8d731b060f5435e83b91106350a832c80d0386221e3db87f6910706740de85f51ae635fc6a68d1708e6116c83b906c87730ee432488070b761eec4434825a0e6345a1aec19d05420a8c695835d1b05122e229845b07f235ca1d9c19d053a0a841518d6b1a56360c126835d808617cc0de41b187b6018c2458607081d05866a6819d02c234ac0218113036206f42e085ef053235f46bf869b07660d741158241077741ec6a1435d83ae0a04404880b0f621ed43ff88250772350c19f835d1ad50ee6324821487670584695819d008606c40de85c1204e0b342f98d8302260a646a683b91ad60cfc19d8d431ade42741d98d6087730ad41d88d6105aa35ba0d8c1611a56075c0ce909f1a8606c46b081f503fa428469e8d7d059a29f42fc90271002200c35d86c10f6a1edc6c187f5110617740e280070b7619246bf42e387760a020d8c2e302c234ac0ce81b1204e1b046c182b5077106c684f8d4314fa20043da87f50ffe1ec441a8809059a0b8c0b08d2b03620ee61b28d6a836335fc0d8822303ae353415a83b91b060a04344869b0d3a40b46be8d850bfe07dc38e8d3d208241940e081c3082213f42858001000e16d41f28d7294fb42646a642e3a13e350c11181611a56044c0ce8293059a428468b8d7f012e192410c804b8ffe20043d887b510121fd46b08113033a0a6436285d30526010c0eb8d4d009607dc1718d7d1ade1a6c1d9828080970b346548cab1a7a07040258053004a29f469150a1a13a350a84fc1611a56044c0ce824d0436421414c86c50ea9425e3f988bd10111f261ee858c82c3075c6a681190f92350c1a58223049a35ac6bf82b3058235846c181fd1afa1a6c0b083491ade0ec4140880b0f6a20941ae4161833a0584842434b833a0d2c2df85c10be6360c1608d6b067e0a6400e8220869706740de800f00220d2c14c85cd04410d2e08c833f069605a283acd171a9a41ce1218d7e8f9335343e482291a2d1f263e482cd213e42846c182bb1ac207f46be81f51a7a075c6a690750bea41cc6bf8d7308b6345a83ac5f9033a06f40088027008e345c6b9909720e942860ce85f30d8206f40088296a13f3534111909f1ac207f46be8d7f0c92176c34d821521371ffc3d888910cbd1f260eb8d4d0f92427c84d8d60a13f088c15982bb1ad6360c68b8d7f012e192410c83bd8ffe1ec440481d71a9a1d346c2869d077a0a023e4d09d1ac20aec3e48d82a13b075c6a6909b83ea07f469e8d7d0bf2070c3fa87b51002426668b80970452084a3e4cd4d033a17cc0de8027008e345c6b980970452084c3ff87b10f92425e22d8d7ea12b06740de509387b2011c2fa83f4a12306742f781b6a11f005c09240ad815a225c3e7c8710f9d42362ae8510a1170864843d0870ffd1f363e69089915a20e2843c7b10f91058608b8160a10b1b0414c5083833a06d2840c19d008e17d40dc4947928e0a841558d611a6a06f40db8d4d03fa07d44a28d7ca0ff19540518220a0fb044c360833f053141ee19f8d6aa0f317cc3608299002206f283bc60b20ed251669e860b03c617e44a289470022009c68b906d20ea350c83bc2611b021a5435a8b8ca0eb025c3e487b10fe61ffc0e18213059a0a2c19382931ab11f263e480aca0e717646bf86490d360854838c6610ffe22f4448506f85260a5400885c1037941b668b8d23020a037c503506b8ab616b23f2c8c50fc941a62c4846ca0cb1b043724c779a6a35ac15e8d2a94bf41a463b9065095a126452f5069a0d24194525849d148941a68348c61093e3192834c4b50952316a833c1a302a6055c14c4c77897612bc2528c76a0cb294452b84a31485418e02785f90389418658a86191705417e1828c2ca0bb082410185ef0c71416e0aa80a30b192a06295852914fb026c04f858c905f22cc45a882e8f7f2a0453e8ad90c2e2b5a3dec8b711721ef43df88430fc210842918146a0b322dc82bc8a9108541562ce856109be16b2541c0c120892a0682a8a830c2a2a0282ac6190c362bf2321c6af0c83190c2de8640a0a7167427a855b0a8534de0f181d91a6d1e962ce85630f4a16ba828c59d09861134247504582a205da217c59f2089109621784250a8532fe66d8cd90a8532f665e8cbf0a85413e32786868883056c012443b888214b421d43f987b2142c2f883f8a09b06742fa81bc8c9f1944327858ca097054c0aa8024a09321d4311c8c110ad188631185b50c41411e222846090a31efc42844c18b3e101c22684c1091d41162038492a087167426985aa868b0dc40b540a1868a0284110465f8c92197a820c5eb0c7140fe0ae8178a07b0bd41ba903b85160b4281cc12b023e051a81bc28b06aa0b1a81ac55920670c0c38845698ad22b2c0c28c508ad306440c18af88a2b13bc28a85690a0940c60a88178a05f0c1417b8bc2a05b36046bf86911a9940ae2e885bf2053010c0de502782260a5a812c1950359) (q (ReplayFast.packedGroup 6 0x170414b40658c02175a030c409004900de1ea84ff07c900266a680071a6a00240ec8d3d03ae0b5c0d181eb1afa18140ea806500ce005c6548cab052e1b0c2a1872b064100266a681a3000e34d40ca83bb05ae0a0419381611a86089403083b103aa07e43d78d7d006e1aec10987ed117a1ffc43f8663001202641de8d808427001c69a81950b7100de0038d35044a068c0ca90270f6a34ac6c0803704ce06b469187ed013222f43ff82128763001c69a85c90c1218146c08d7d0bc21ed2030c32700c21ec469186c10762360a0b0cd4d07760a040038d3504b6095c19f8d6f1ad608e481681608f6b068c0038d35032a08943258215100622b43f881ad006e409c69547b185ae068c00b82968beb026433143b1800e34d42f48195044a02641098803115a1fc42dc40098c9617dc004428187760b5c0d180071a6a0a5414986c10226360c1618d2a82c317d41d887ef02c20a021ddcd4d000e34d40ca83bb117a1fb441287af0b7316e40d647af800e34d4397c5e71afd17d60038d35032a0d4c11c82bf1b0635fc2f381ad18ee009c01d81131ae6142c09245b98066345a1ddcd3d1a9a16e41dd40a9812a037c05445b98ffe1fcc0038d35032a0b342fa81c10b7217f400280531b02348c412821704c2350a32fc23b1a2d0eee69e8d4d0346001c69a865f05260a5c3608d830776001c69a8327032a1c746a1833f057e35aa38ec7ff0fe6085410985b9000a071232fc7ff1a9a068c0038d35022634ac32f871d052a1b041618d828e3b001c69a871d077708e411283ba8e3b0c9c0038d35032a085438e465f800e34d408987ff0fe634f46a681950b720714002865f064e198c38ecd43067e31da331c195044a084a32fc1131a56068c14a86c11b06001c1618d348beb001c69a8195059a0b5c69e81d90385178e3908324891715742a143f99ae6001c69a82ab055a34ac6c1804507f10f9e0cf80071a6a35ac63b82a5057e35646c182d70d82409a1dec2671a450ece397852f0e6d002610b80090b750d760798d16869722fc3e542c1918a22ba14ec7af00150a363d9800a8437065c0e181c5059e014c6b7825d1a4508660ce9028837b1f043f141bb833a17bc0dd41b3833a06ea056c6490159058645f880a812f17cc025c19d036d001e003804b0446025c0b08d82812f001c0ce81b30376010c6958d17004e012c11182e31ae60a341608d6b049a350c6bf821b012e116c84382168367345c0258223000e06cc6a18d4d0bde35f46bf869b043617641718d73015b00d404b845b015a1982025c0071a9a35fc10c829c800f0a340038327033a012c0de8d6106ba35641488d8305760ef2148c19d20f106f60258291033a0a3400383270be606f400890851ab2010c6958d17008e35346bf8243128d0a466c1829106963562148c1fd1afa17740fa8d3d0bf2012c0eb828d000e0674148828b055e34ac02181bd0bea35fc6b983d50766350c32481c30b761fd445f88808767010c83a88828697012c1468007064e067419583b306960ef66958043022606f42e0829887670a3416681fd1afa360c2ee81f51a7a17e40eb8d4d1a86070c3f987b1112235fc115869b0cbd0cae0ce906e80970a346a682230766350c0258d6103fa35f468b8d7f012e19242ed869b2136085a025c04b1afd0ace089908480970bcc1958d590766350c111828d000e0c9c3248d17012e0acc6c182bb1a56012c10b42b38766350c111832b1ab20acc6b58d17012e192414683bd042d0cae14683b3000e350c19583711ad50ece0d7822303ae0a340038d4d049a35fc6b58d170566356415383b305520a2c6958d611b0607d40fe848b1a7a35f42fc81c30bb61a6c3fd86630f762262159c28d000e0d540eb83271a9a06742f181131a560b041598d831ac21b040fa81fd052a34f46be82cd07cd178e146800706aa075c1938d4d033a42141498d83059a0ad46b081f503fa34f46be83e78bf21a6c8328280877322f43f9428d833a065c0cc819b1a7a350c6ac83b903ea35841f3824d1ad60acc15a8d2b1b06044c14643e7832e34f41dc81f51ac2066c6ac81991a8606741a58d2b0086044c0de85c10be60a646c1833f056a35aa1dcc1991a8641d40d9c161053a06cc6c140079a9a209400342198486345a003c00705c635cc0ce8d7f02c2360c10d829d0366350c10c81bb004e345c04b845b2115086600381611b060a740d98d43043635fc2f182e31ae635342f78d7d0d36345c04b845b20e20862171c19d008e17d40dd429d9afe35340ce9081036e06d46b985ef1afa345c239869b08b62e34836894504ce1ad210dc1611b0635fc6a686470c9236046a181b3210235cc68b847304c2116c83641b3833a09346b582a9058235646958043022606ec2e0821b053105866bf819d0be606dc0dd8011004e011c0218d171ae634ac0d981610c92350c1268d6b054e3564146c21b210906ce6bf8d4d0d121a6c34e902d1afa36142ff871d0c7505866bf85e508b60f5433088950f6e20e408f83e6800f35340eb81611ab2001c6b0829d05420a8c1d9835d1ad634ac6c18d43044606bc53e8d171afe1ffc40086490f621ed440488910fea122c0d982810cc20bd42da85db038635f40fb8d3c8367353434e874d1b09001e0b08d5920ea06cc003824d1a9a07f46be8d7f0d3635ac0fa8d3d0bf2) (ReplayFast.packedGroup 6 0xc1c44ac6d30e21224627a908c90730b4419a8819104723044114817918a205a40dc28b1f4d1ece33f86f88d871b0c1b787b30f2621fa160c2c1102d1ece41c8b03063a2c5458b889114ee04b41c387b302ae2c1439d832d119222d440d88248f671ecc36148918f6a1b0a441c389115d217e462885f0a4d1be637c86fd0bad20e641c8b110b3a1dd4361836f084a29dc0c089eb10422c5c43fc73d0ea520e63ba86c3063a2c543bc8b1710630dbc1cd83cc9017167426e85610b551cae41988308d872c1c361818314ed1b0e41c8b03063a2c5458382fd0d862c4443f880b0e55213e46588279152213a405c1510b460c7458a8b030dda41545848555104e07042d68b0f0a6213bc82280c702562c342cb83fd0a4e217c46288af0e2a18544054827863a2c542aa85a3092e138c26784d916262c3458586150b2e0ff42228715115e2314424847908ee02bc335882702f521fe3618b110b462c1c2d78531208a063406289ea90f7136c2374839863a2c5458387750f0a1e1c5898b110b3a16c4271872a904f0eac58b48258dda0be481d439187220d8c1e64821863a2c543ba87771626203627185b090171e7c58948038f4616ba400c7910b5d1ffe2aa87f78c2a1c521c6c38d06c20f2a3f9c15107291fc62a784b70b4d1fbe82581668fd7032c01247e98e7e1d423f1c59d0ac616ba3f0c4d109251f7631585d70f971d043a747c190661faa3ddc4d90b591ede2c587508f6b05443d9c36f02cd0afe15f8eea8f630b443d7c8b510351ea645a87dc8ee31bd43aec6f10bad1cbe3a183690ea11cae0c689ea8387070c461471d818a4112361c191160d1aee33c848c8cc716841ce876d0b1605e2330c0c7091d197e27a85108c931314226846c8c1313d428645f590fa21ea109c5a1042502462d083ab0cf61dc2047c08f001a02422f3c67f0d02175a2e8c11f0a0916e639e876c865319c433a85d6863b0ca453b831d065229dc58382cf030a2c422dbc11902d50ca6194842582a2059a1fcc2f705a10e562d18395026a05e21f3c13315050f260ad80bd02ed0c760c5831c876f20cc410439f8aca18c439a427f84fe215a1c5c15702cd0b3e2ce8563059d0e2646288c286bb1664377837d0ec10cb62cc86ef070e1d82194c36f160e0b840c88b10863b2c44170c59d04250b7e14582c6859f1ea42d742b388460ac642b8285918220fa141c39f026a40fa13fc8c1118d099e42b88c10fb5084e2b18212843717fc3b542178dae1b742eb421590fa1fa2109c79b0b5d079e43d887d1171070e462882a8383167483541ad8aba143a0d4c3e90a1d065603c81618fe622f43e140df8dfe1db2019c5cd0ba2045c14c4003800e34d46a6865f0005001643e87e08007000c1ae8d4c800735340018d6f076a00cc6a680031ade00246ac80071a6a065406f8d23000a34f413382591b02350c3258215100222fc405902d0509001616781d904fe203445680050561037e6a680031ade00246ac80071a6a065406f8d3d059e0764029827f212e070206fc1611ac200246ac80071a6a037c6c282ad0cc60f9a0b0c0091ab2001c14f8d3481bf00cc6a680031ade00246ac80071a6a0ab46c180df101222f43ff88270bea350c12d8d810eba05c41c440b7813202da06fcd4d000e34d413f828503ae07640f586890d2e34f46be8d810c121c842f5863a806735340018d6f001235640038d35065a0ca46a18d6b02c2096c12c8d811a46345c11d80df0352079c6b0902d00660ebc1e482851b0a20240b8875d117a0a2c413838a8067000c6b780091ab20cb46a1816104b609646a680071a6a345c11d8d2301be40b401981ad050a202c45f87cb015106b60038d35000605846b780091ab20cb46a18259020a353468b8d2301be06a40eb81e71ac207ac6be825b076e0ddc1bc8d850e4e0c746bf86051a2e32a465582df05c2070c6b9847308b627740d68a5a838717b4212863e835b1dcc2c5817e8353353468b80071a6a00cc11d8195035235340018d6f001235641968d4302c209646918d1701be001c69a823b04b61fbc45f880b205a0a0a0b0c0031ade00246ac832d1a8635340038d35032a34f416781d902c2348c1308d810bfa070c3f988bd0fda345c0038d3503b2065411d803303531cbc0d641619a9a001c69a8d3d03b200246ac80031ade0b3c0ca805303821fcc3fa88bd117e1fb43d98825051e345c0198095035a16dc00540058b6a06543fb81a90385000e00181d7000e34d46a681e703b207ac6b08d3d000a35f201dc727063900160048d59000e34d400282ad1b05001616c872107ce0f0c18e4003800e34d40ca80031a7a095c13282631a9a350c6c08d23044a0ec440188ad0fe21cbc1094003801235640038d35032a00ec6a18d7f0bce1924118821b05160ac44568803042e000c00281ad02c20702158c1950fe21fdc0d680010381086e0038d350462179c0ca871d117a1fb42dc403b801235640038d3504be35346c085fd04361fcc45e88910fda197c6c080091ab2001c69a81951afe40b42f386470cc206b4229803b07f1002615983690012358400382b11a69198e3a68d82856700246b080071a6a0adc15c8d2b1b06068c15943b18c960ec22f0c05f0a850ef608983bb83460a4a1d8c099042d0ac61588d6a8503068c360829682c30ee43f640678346))) (q (q (ReplayFast.packedGroup 6 0x63c50181851516168c1f38151063a1bd45a5817b16d201dc30c84c10d6335a40468533807a058a260cb71031e280c0c28a8b16e613042d186b10a621c948228d6301fe3f720bdcb71030a2a2c0c78a030dea2d2c5b984c102a2154c2ca85650a663f8426a8b6b0b22169c4398875118a2304461885702f62ddc37985d10e6114ce2b28b71030a2a2c37a8b4b0a661ac237ac5a311591ac65b88185151605440c78a030aa604ac3c68b77160e051c3ec88c5118605ea299cb71031e280c0c28a8b16e613040a885a30aa61654035853316d616442d38873118a230c3c68b771e3605ee2d1906b16ba03141d0817a8a671354062810282ff168c0bf443f8eea25044a185650c62138439a87370a6614e429e86f50de210dc21f85f1008201f42eb904b0d613ea62d190309e372d2c09a8283208a40c45ae80c706e61cec5b6866b0ec52a0e5418b709b0704a40958a8b036e2d2a260c4a7205a1302699c44508bd34a601e908f011933ce814841e961706145454b078232047c58346b18c9e1ac2541c185031e2a2c501831b13d7168c0a88135018a05da321c5650f3218c439645d18aa61b1c36f8b6f09de163c2e84511818a14360ae83a10653168c0bd41b5864a06d2149c8830e2106de2d08b0a836b2dc40db852b0a5e14c41498567063a2da403b8b75062206d484f832916ee1de46b4808f030a2a2c0a883e721520232194c94112861cf43b583290e9d06d618e8b6900ee2dd41888941128606140c78a8b140605441f3816721520f24046874d004a06d46998d6702420b0c694429396ea2dc4149855d21422dba149c55d16de2dc43ba858f09de0c745ba83110aa6047c369850510ae230445887110e2e1bac30b8b770f1e2dca0dbcb710c8606dc18e8b75062225044a189eb16de13d42888b730f5a185c2d08185031e2a2c501815107ce40fc0b390a9026a04bc1b4874d16960a4c0128b5d0a1a0a2c05e8fab098210ac7d4451189ea1dd418885530b2a25044a1878f16ee1bac0c2818f1516280c2d1815107ce13840b390a906d21d345ae85111b06046409088c3004a231405e83c90fb2040c093806b028d27ae5b88643036e1dd418e8b750622154c277858f13d62dcc30b811f0da62a0a4f5cb710b1e13bc3ba831d0622154c3c78b770dd6047c36989ea961704d41d49030836f0c745ba8311128242845b786fd036e2c2c5b986170f063f9c77a863b0c0a3c6c0ec8f74961725048508b6f0dfa06dc18e83110aa616540c2818f1516280c0a88cf302ce42941b48ef516ba2c2c46288c32146360e39d906b0ec22d2c09a8d8296170c44457871503d63dd237ec4f50dc62c2a10dc6fd04350ca637186db0651428618e83110aa613bc2c781851516047c369850510ae23044588cf30e261c4430b90a516e533ce37586ed16ee2d2c39e80de8c872dc48508b6f063a2da403b8b750c360c446798185031e2a2c50185a302a20f9c854808d1ac6190c0854cf3863a2dd41888cf316d201dc0c2818f1516280c0a883e7215202348538d68a153048c0b150a7a13e2dd4852c779214741cc5bb50a1863a2da403b8b750c360c442a984ef0b1e047c369850510ae230445887db0e2614940a3509f96ea0c745b4861b16e619043c18fe699e716846918cf2a13b167c2038542a1370ff4222866b084240a423b43c98b460f2284cc60b086d422e2ce908a9ad716743358b6d098e16b2420cd6b10810a161fe9047083e0a14422509785621072421c8a90a42210c210508d94fa1c4a060c0bd01820092845c4d30b59421e261846a905f20bc1e0507b8e821cfc2eb50798b161d5283bc8b5108141d6332826ca0e71cf41d58b12a0e316743cf85aea0df1c54457906d918a16644618760a0d71cec2cc83830dde1d82583cb0716dd20362ce880c8fc3168433c876b0a7a03243f046618b46101c265866086030c04832c6ed0e2940fe2d183ab02f140b60638b6c81bf168c1d480dea05331dc41e4fa7889a11ba281c4ef0a05360e2d18373018a05f26c0c59d0b5d35fe30b861b170135ce1f090089adf0ff42104d6b916a22926a1c4970b36202c26684d7162a2da45b68b6b107a02c41fe8445118a32a258ac80b099a2da458a8b6c8f73157c58344c1896212dc2538b6b16d213045b6400b801621c43dc4d3d89c20422695c6c70e2d348e3bc8b768d77101c35d4d17a0ae1f7a588c7150cd62c4445b485b90fa216a655c31d011e01c46ab4ca9909211e263bc8c510912c5e3cf880a962716845894b0789ea2c1a0d4c4f503512c5630d855500ea0ff4252842096271e3c33d876e96231aa4453c8a9114d2c3e29885410e612c3637a86250e592c2e1f5850c961316843c686f30ed92c1e36f8510960b168c81f4a77902e21ca4f5c505128b29f438849338c2a1082175c61508390ba6174854105d516e637f85a10f2616e2410c6150d510a0e2d182828d8716743d5880c863b251453b8185162220842ad8b0f0d8606044f59055161216740c18b07063a2c54499836f0f4616c427184d916261904585861507c240241f98b03808a05aa410c94514ee0614588859d03062c0a361c94514ee0614588859d030227ac0c18b070d861dd441085af162e14bc1cb85b89607200c5834a838e2e141453ec6231161251e3d083d0928b168c36188ad826a05441d281789133) (ReplayFast.packedGroup 6 0xda417b86df16ba051c304828b0fb21f7c1ef881720ae0b44290841e8ba3163c36985d09ac32dc40c28a8b1ab303140804d4391a21cda69bc5030c4621d42ca4d358b260f8484b85029a4715fc46648ab8ab61daa428c4770d4621444554caf8232047c5b7855b0cbe36043a6816a92670ff44994cab825e009258ac5310e6d250e035841e817b049c0948737151500260048943017a0c345ba494396e200240c28a8b05ee1bd45a54009801207045b7854d017a2dd44a18b1520aa16c45b487750f3e1e445b98b770c2a1bac3de8714962b00240e08b14950729f42804943801207045b7854d017a2dd4277813f027641542d685b116d214b43ba879f0f222dcc5bb86150b321bac38a88af11620e2442f8623082a0ff42818b6d0ade164c3af8b6b0cca2506226848c817b158c2d640099282250c5b8800916ea2a0c6548185151605441f38cab16de02f45844cab8aa6163c369850510ba188c0de8875028e16546c18d2299532dc408c818516122a2a58ac11f16dd2c4e22284788d77055c1b481648ba31654824850480132dc44a0894315060614545815107ce00245b787b9017b42a40908025017a041a004c185151605442a9817b09fa163c08f80090102058c092812f018a05da004c17b1ac200242e88317055a2d2c28282670d752c260a88162960f0ac420f4a8380d6042a468c0af08f11fde3c187f6918b002c2dd48c38e761d82249c0c90925230620285ba913f1e4444f48bf8bda0fd245ec68b08ed22d633281cb04e122ce0e582ee915b1b1c3b948a9808e413244fc6ff11271cf42d7488f8a421072446c679110b1cf438e4881888a11da43ec04507e90ba60e582e890e319ac23b486f807a01042874131826200923eec6250fb91ef62ab87bc815b08dc056486d85ea40da35dc54d2071132626486ba87231e4c1c8483383c234da2d3c1e520c507160cb81c48393065c0e443e387aa0f8a1f2c3d507c9141e277850688f3165c23c450589de1412280c4ef0a0116562ca85a68ec316643b041738b3605ca3b1c5990ec51d7e2cc875e8ecf16643b3447d8b2e11f223bc59708ed11ee2cb847a902b20cc40a457f90fa15fa401c87d1005218e45f8862851b22fc1464837917e20da435c8bf11251936454864c908f22a442347fd91521ff241dc8b5107521a645a88b290af230442b484591822112408c8c1102121864628860905320a446848679052227a432c8291119101643884048fab21c43ea47c790e21f1a14ec8bd05391936447864c8b7722142dd4863910216ea2bfc86f0afd2186435857e90af21b42bf452790ca149a424c8690a4d20ee43185269007219c293480190c2149a202c83b08091fc62fc81c7832e071a3edc5950fe11eee00e82988ecb16643b247738dda40d210dc5a104351dbe2ce87ba8edb1cf458941ad89ea06b23b5c5a110010ec62ce8802833306641d843e78b460f9a39bc5a320890fde0d1908487e30f641f841d587b20fda050c1a1014106e60ce81b8833f067c0ea45b18b3a16c22d6c59d0b59144e27a85128a1f13d4287445187ba11421f9c3d907e50fd61ec83f4891f167c24745b38b3a16ca207c3db081d08860d082208923167c248448d8b3e1232249c59f092512562cf84948e6316843b9471d8b421daa378c5a10edd17460038d34801300246ac429983460a6214dc1a305350a5e0d18296852b068c14a45b98346409a0bec5a302f905de2d1817682f3168c0bc45af8b421db22d5c561211510fe39e8b08872f0e5c2dc427d834241fa0dac561208505ee18e817b0b3a06d43ba843f16ea09f44058b69101a280c2d785b10a62125c58a84cd09ae350c41e8b6d16d62a2c462859707fa11148228849015e11e213ec43f16ea15640da8775063a2dcc30b877716ee1cf42d58a0300e209f42e887750d6316742b085ae8b57167482a85af0b622da4297855b092e133c26c80770ed62dbc5b68b6b0cca0f842cb83fd088a11dc8148422887f06d421ac7750fc506d62ce831d05c22dd40da8309140601c458b8b69011e1e7c65785b1092e2c5426684d7107a2db45b58cab118a0ff422280e919510c262ce84e30f3e16c20dac2e116ea167418e8b730c2e06d41848a0300e209f46558d571f36158421a85aa86132dd418e8b730c2e16744a185af20aa16c42ad8b690c8213645b780771b122dac1f0843f201106d61708b75063a2dcc30b8311036a280c038827d0612174604786411a9d0c262ac859d0ac20e7c45988b5114a16b424b86a91ad60c221cfc7150dd60c263c88b76836b0b845ba831d16e6185c82a8641036a14b42ad85a920aa2da41848b6f063a2da403b89431afa0e7c5b583e1200610fe02083f2873f041c02c808d007a01048348162861312b42518b6b05ff2db40649050836b0c745b9859d036a20045bb41b58b3216742d684970f7641542678b6b16d22db42ab80770c32426a0bdc31d16e206d45418185031e2a2c501817b06121bd45a582ff063a10fc5b480770b462d2c1cf85310e390e7e09587750aa625044a18b07028e1f6c46088570ba21cc41d98b0d0de21f72184c17b16e20614545818f14060c7418485a307ce054418e87990e6e0e7c5b480770d611cde2d185410e391cd608c816282f72dc40c28a8b16e605ec3be8b7709831cf41d58b0882f70c741848b7316e2)) (q (ReplayFast.packedGroup 6 0x437a196c18515e90b2608c82c9065a1b4c64c432d882e046419690ab0ab21cec20988c90f5e0e0c36990bc882f1b4c5eb42c9865a42ac2ac8711115e0e24164873b08250b265f082c907022bea209c76120d60e143ec432da15615645d88c11156e306c36990d9065906f6277841310aa2174311885f037a22c40a384170e251f665528aa315561b4c7e245158b26111469a869908bd01be03788c4882b220c38a441389de14542838415028e1f640de885f1176104a20ac4150836217c4578712a1bf04ac0c2882515ea1ebc464906aa1ab061455a460382560a2c86b86ef0e760b443d788c921aa1d82164cafb183604b414588251032204416f82c9174e069412a44338b261412213c433084e150a300c6030c02150a86ec58f0a090b7e1ac82dea1b712b41594c978a9a15642a98c96a183430457b4a7d8b2629f42824b5d8e760cb2232c59308ca2d7428250d98ade410a86ad0d521ae1df40c28afca1af061458050d58ef21e0c869c18515fd43460c28aa8a19f061454c50cd878e432e1b790c982ce431e2c587529fef0a2c50d4fc58ef242fa15fc12502a6059a154cfc505520afc7d942a985520ab477d4fc59e163f147fb475d8eba1652862caa50302286a861cab7030228aa860c18114d542fe2c79042a17b2f5c853c12b1049429685390a4a177152c85cc6d30b26410a85bc743069d42d61f08502a167060453450b186c20e2a5edc6eb0dda2f6a857c185155542b60f38594a1571bac3768be0a14f063c0c08af8a14b279c0c28a6ca14713342d84fc5854a3f12850c3b7119d216e40a88ba9027216c409509f89ae16c2836c38310491ec683586ef07061ec44644b0d87da048c0d6475da0da21ca321c643161a1d7284dc303150d425e2b28631086d22d605788b4a117003c04450858a92117a2dcc077063905a62dc81688827104c389448d8cf2123283fc777174d41a60e68202a0cb1e4c39e836f0ea1418e2a685531735413605882fea09314045ae8466a08f164c8238b5d0a0140fe2808a7d0e1940d640188b8a0631bbc41d88c89ad71f0445d4b77880e12325bad07b0e9d0c2e30b830b0e2d2dce0a9816296e316242374b6f8e9e162c0b14b6d87fa22025b5c58f0a8e12ac1f08d3696d305fc067c0cb019e00925a5c78d0e7a1bcc38e4b0788fa0394354462f8c5e175a43cc82710f12a2e20384e894070e04412439f8d0219fc10b413d87be1b1c30440bd875205e2004c009140604f405e903f05c22c5c3cf8b7516d236042d880730ab6125c26b8b6f16d6164c3698b06827b154c2ac8b7105c22dd205ecb7320620024501903f05c22dd409e855b1b021dd41868181151605445a58119206a156c6c08009140606045458151169604640e082e116ea0c341cf8b6b0ed62ddc37587752062131c6b58b6d088a412405e80af08f6212c4268827108a21a43d488cb0e22051c3af86c701da15bc30483df08c140d65b4807320694126093852302f211dc1b99045904e232c3b24b4b8cbe1d340b2439f9b021dd41708b752062002450185ab09862da45b680730c2a0ff41cf9059084104f681f82e116ea2dcc818800914062dbc5a58b6900e618540c08a8b023e0acc5b5813d0eea1ddc6c085b116ee14bc29884c30e7a1c7439b8b6d0cca02bc1fe9048827b2dcc8188b6f207e2d2c5b48009140601cc1708b750c2a06045458151023e0acc5b584ef1f562ddc2cc86eb027a14c439b80af208a000c2618b6d07fa19ac824c421205211f2822c0590a6714cc044413d8012280c03982e116ea16b46c084c316da0ff4210883d20ae217c45b813d073d3eae3c8876b0e7a3eaa159c3e10b260acc2814b4b85c22dd481885ab0ac22dac3b585ad1b02164c5bb84c70eea35ac5b68445023e02f4057847b1096188c3698504817b002450181811516054437580bd0e6e0ca409a837316961d9418188c911961ea4413814701c611ea821c9450a0940fe0048a03031e2dc281cc12b05ee051a818c4970012280c25e84bb16e240c45b4503788ee213c3af50358c2a1ef41cf4b0789ae13345b58b6d07c20ff45838500a06315842d6502d8b0e11c2813c6ff07521cc2801c06b08793f861b487430ea517462a9811f0ba122ce1d288b29fbb15e43af4fab8a5e3c6e1d585ae9b07149c82b84209ac3156c2d9432d865a220c3b947ed88460ac61588500853b0a743f6464f8a46107a244c64f09121142657c30320c932a6203848e9617113c23642ff87fa11e207fc04107e50026004849701fe0bfc5b590550b622da43cf84ad16e504c609b813085ff03fc00484970b621e7c3b7852d0b562da45b984a305fd05ee1f4847281ff002424b817b16e22c2c5b584ab09362da45b6808501fe0422585cb710012125c5858b6909423e9c5b64b0b82f6002424b8085021503fe0638b0a8013002407f84d909be138c2678b6b16d22dcc5b6855707fa11146548b750c2a32bc69a8b6f0ab61dac6c08b770eea1bac3358477109a21a483b8715028a1082654c2e101fd117e1f0850308be2d76423885881ff00245b88553030a2a2c0a88ca91ac201ac07f80bd0e6e0ca409a83731696360c5ba8303028e1f640b3881706d220945ae4d8396e2061454580091ac203fc39b8135169605441948373025e14c405e817b010a2da4040806b1952154c0b18167024a) (ReplayFast.packedGroup 6 0x133c064848e89bf0f641ed85cb0b86158426f84370872021431d517586de432c3d1883302ce05240b5811907161e4c3ba9175025206144e289c712ee156437583850e761d8446488cd0f5208540b980af020201ac18681469fdf167c8b64f118dd643ea75ec4d508d934fe0358100906706140c088fc83d33fbc4e141df83be3c444198ebd03d234fa8bbc4f707b61c8c38c8542a2eb004c1b783d9208a008c092816aa2e70db41e8517189b611aa8b7c393079945b61ee84f722d7055c3a1858c88d70f641ee846aa2d31cf42d0916787ba13dc0a8858ca2cb45943c38781139d45964cb87791339458e1ec83dd08e145867028e2d045637ba8afc3dd07b612328adc4e1010d3c460ef8d4f1db20774788509787b20f6c84b4297852e1df43c485d722ae456c85e85d70efa0f64009802322aa273c8228124a2b7456c4ce515d831223b28adc73d0b420f7427b858d030a054448c5159826a0bba14bc5d7052e26343bf89c7131a39fe39e85a107ba13dc2c681511cef060c49342978bae455c4e280130046006c8ac8319062a0a5c0d9893b033e25843ba83d90026008c82289bb024a047c73b828b12ee0d8e1b1838f079939de7438e7703b239fa8acc77506de0f428abc7850f061ddc4e3898d22ab0e6c7ba484193020f844c2457d894635bc42086aa8667142c0ea4331866615f4198462f8c5218ba8a9c1811419454633b86730bad453e0c28918a29b1ddc57b514b830a2ca22d3c1970b4d45260e68068a28f16842ce87270f5933d60d082210b9e009265ec183152914de29b85390a7614ac67a8cbca28b0974080514399ae090c67851418bde07fc01f81b899eb092467a513f87260f2a89ecac507c22afa89dc9e906ee28c289bd13715992ebe1c28bae815b17940564a9d88221392542c37f06fa0de454e4a798b42168c53c85a10b462a1453d8385165d2a162d085a306ee0de45425139870e0e0c5565131809e44c289bc38117ed44d602781c68bef1a542fb861c86930d241d6513380a644c2591c49b0eb929e658e8a7906fe2c8a898c5fd038944be30e88650ff527e60c2818113f11f3601a83e30f9a02aa812c02d204944b61cc90e087170da41c550d38dd61ddc3af5061856e0a847675049a0920adc1508ee6a0933bcc1558faca08b157c36f86089da70f842569004886310c42f6804103a921e62a490488223153c25085948137044404d80248a2f129c33585170ebe1464290859510f211da28bc8cb119a209c2fa84770a2e165275dc66b117a1bbc8224d3b8a9e12dc3ae4d2f9c0e3b4c1248f7a87eb01042f6843107e907b68698ca283d71bac88841e38be21d5a0efc1df03d6078c0f88d2e83bf3aec0f681df1a753aee75d8d309aff0c746bf90611751430e01e808c9fdf271430a89a09def430c7f78efd04823bda7f7c239047a3fba861ced51f02091c7bb4fa396aa0a2c5b14f758f2642fa7b3d0c3031e06144eb4ee185920c8274bcf671eea0a8c150829f1f463a5c3ec8ee0a2571b8c3a7512990ba205416551279baa3c1c1218ede9f0b3b846eb82431e113d2613e86530142163271fcf491f0a08a471f50ada15a1c5275dc1e51d7544967b38eeb047a3f0a891c14b14060e048914ec39d8644946e282251c05449611782291d9d3b0e6f68f2904763b0a891c81910460cc2890c55b1b01230e37588c2a23f16442ca511d8b2212c42ca511b8d72121c35951198086011c28751178102042a88ac55b076115e62bc8476a22721a43ff47eb9196209c45e413382b22c247d481510652048c09987eaa2231c44441875e835315740d4510f824605aa886c8690e2903060ac80c0a21701ec06181008a4f11e4413852681830304220c15902fa0ca40998440a21302fc0618024a20f05540a9808100f60092882c4d502151ece2d787b30de1440e4548206a203031c08350ff810a042287ec4a70eb943ee39d875ca1f3021426a843aa1ef1734372508f810a423a87ac12d21e741ac850906c82b305640978178a1e31bbc16850ef870204b4501814b103e08540b950ed86de204e0a8816485bf141440982dea1d708ec1248e90a1d3187403c90e78f8e222a872c44508f5438e535877714dd32ae0998caa917b12b4222887187fa21c222fc4ad088a22f422f50e1818a0ca286fc4cf0b61198e3cb8d810a5e14c43315035a06a1c5286cc56109be16ca6c1c59707fa360a86bc41d20ae149a846c54b211a141286ac4d90b61280e0968a0298170ff460550d182a611442c650cd8f4616c285fc36f07990b2616490bd86de05aa824c59307c2412214ec051053942be36981bc858f141440982c6a11f18d4270843a9d8f14c46c0422d9d8e423c1168f2d048a37aa847c225047608e46f8422d845a08bc7034ec79d8e3b4c6e182331d813b1e8478dc1047e3b1a847c229044e37227e2c10f027122ee006908e8fb3010c3d8c5f321290b261b790cd084a0b243d183cc8c072bec209c18114dd0cb6007801d02490b26866836f21620c6418982f3079a1dd43c987a105920cb48688413082f061455d4413a1ae0e0c301432d97be3064652828b02561ec2164c36f219a0f343c9877521620c4c17982c9062642c408c82f30fb20cb485785510dd6105a196c5510dda42fc209832c8fb3154417986d317b60cb42098417830a1f62209d0d50706)))) (q (q (ReplayFast.packedGroup 6 0x684127446786de44fa231c4630ada119a441c88302da3d9c1c28602915b42ac456873b230a232443485590e2122b60b688ad17c12c865b18b210cb6069c13a8edaa3a70e145d38b450cb60d648e951e593f23bdc8f1cb6316bb2e9c5ae8b5493f327e41c2838117c127e660d83871761220e0b68f670c0627e439d8617230a220c38741cd839a09ba6b2d1d71ac935ae0578d6a85db14bc29882eca3c30c745d3873b0ab20c2c4419184a3bf220c3ff48bf885622fa8eec4830b19476e12a91bf033a442c01251d9808604924e0c6ed1381475e0a081451a5927ee0c089fa9fd33dbc7f186951fd1475618190c49ad7156409487111ad605ca824d0491d4639ec14f8e9885cf0b9c17285428a5714ac2c64d659d4604fc6b251d384ea3dea4fbc18113ed474624d911ea39f028c8c3c36f0f424322860c8c900d61ea40a3443b85c610ea819c5f3036522463d090be87ff22441ff48ad870204b44128817115a180a7d8c30d21713cfe85c8a629e2302741384ca981a6009264ac36b02d5324637590b89323047c369843289571c440a0843285070e14461411d830a2a1a051c11d0f6a264462789950b2215440518c2b09561654439881705062f04095818f147a0f9c64a811916d6312409187ef01820da46484c9596120472648c373104a2fca051c11d0f6a313c4ca899102a2168c3818c9117821bb41818b09031e28f41f3831f2172312458686590fde1bf48c18369001208645f983bd051638647d88ee3014608bc79f4c91823a1ed46278283826a16440c782831f521cdc51e8bf3018e324424d8c40992315441b983a91e22315a545c12b21e527063758be48a07031c39b4449887a2a2c21d411d823a313c0c28ac888031bb481943ffa126144a0f6c4ab149504761b7811d07fe24a44958af7031e27940f6839715fe1bac18690b908022bc20f6c3ff154e04ac1c58ab921e607b48328f750d8e0dcc3b982c110490ffe8e8859b023a0dbc1cb838b025245d4860818503da270460b86eb02960e1439d8761118e233410a8173015e0ffc8ce8c9508032c343f781d3826e01f40e943ff888611146548c90823b461c57b8ad70ab21644255859510e621dc1c48869023a2a9c3b986c720ca2bfc835838b157104768c3855915ee164456b84ab0b2a21dc434887307120dbc381839715fe1bac08e8ab90e761d841b983cb05e60c4c3df8714823b0e5c57f86eb0ab21c0c1868715239e1efa08dc503023a046c8ce883b0a02111c224840107fe1b3c36488c4a30f461c8e8c38b030a04a460b8bdd21e6280c6518817115b419445788aca30f0dbc1cb838b061a45d40f690c10dd615640c28c6f1382305c4a283850e7632543b0910f11921fbc43487150c16186c8c38b40a183061486051cf86260e328c3c31300f60744104436582ae0d940b349138da6244a5dbc6150c2e27c21bdc37b06ee2eda542ca85230e2af232cc1210246009232bc6590cae218a8e6c559061e1c528e5c3a7113d40fe2aa859307c21b4c81f48938f22224a8e4c44507fa44aa8e3ca33238b060455f51c3953e060450b51c18dda1bac5e251bf82aa059a8deca3703022b0a8ddc2210b7e42528dcc3db09ee150a051c155014646940b1858d09ea0cb2868c01d09f643428dbcac9030228f2353c65b0d4d46d65568181144546ce56691b1830229028d7c1fd085601220e9c0c303a601a2894d12908653dae70a84ff1b553cc6798824304523d2a798cf89046e3cc2732cf6b1cca11d47b85149881245228d6c04b0be61d3a8d5c3e10c3640228d4c6eb1289469e6db8da5047a36aa0b2c58b0e9205928d2c58b0e92059a034c40900d1461e1bb9186a3471cf433d878f0e3946868d0818703262bba8d0c9e10316298a44ac54b1129467e463882306694676277859310ad2c463758b1085630ac420e470f8e1e146438b519b895a18541594a83915e0e2483e49138b26152c30a83e115061c5a488c911122600924a2c5550b260f8436989449d8f3b1c0be4f1b8e7a3c6a45bc4ad116d43de2df90f69953132c654512b8dd61cec335903682df166c22283fd083a20f463b885f02de11e245bc59307c222da3d9c73d22561eca45bc5590ffe185445888b70c46415c281813f08451ede8c183710f6d46661ab82770781465e2b084c70b5942e62ac811f2171465629685aca327047c69a50598cbe143c36383df0e2e416420e51918cd6127435350ff89c243fa8c7c5990712217c8c6c5752309462e26785ad0a5a14c4247858902ed46262c990b4a30f0dd41bc8aaaa247460c1b890788a2f1df428b50db8516448a3fbc54921b5153e2a787f6856715241594d358a9234d289cc37d227132be2ac8cae880b0f5c202507d8ef6461a199c5f1066502f609a80bc8993168426441a3834641f2287c55b0a1d1bf62ae86fca30f1cec1bc91858dd61d82245c4f5091525164a285009f8f12841fe84768913163404f84889c4b3f2c712845b1f8d460e1b88166a1c30544870512d82a244b28bfc36f02d6004c0118125222a45548b183d906de05ac0098023024a4114212838b128e0f2c1b991750b9e174c2ea85cb0b8624ac14b917ea303154c2a689baa2ff247c495892d1262249c48a8591096215647884d0199ce333c1568d00a2fb157c304508787b20f74843517b8ab618228bcc3dd07b6) (q (ReplayFast.packedGroup 6 0x41dc413821518821c440b9844507fa1b1c36580b3016a11dc40186090cda15ac27983df0b76118420f80290015210e37f83a70e61046e1f0859309de052c09485590b361bac08d47df90861f7a4c5c7952145261e37f871c90a3133c0e0476d8f2a203237ec6ed05fa1c42245c445233912062d3804f03290f1e371875480df0e2c02a89fd00de0c34094805503062efc3768a0321de43cc40b80af0302314c4578a3b0ee632bc36383c701461ffc30b8c291652021408043c78e7a1e3c3a7406f80aa01bc4fe428f8e7a08463c7875280df060c037420f874e1db2037c055061a0f1c229806f0e7a1bfc1d391a30e62028c33286850d0230fc24e8b35188e08444fb83a70902083a108c703064a2ca47e8861709ca3f4c37e863a841f1bfc8d1873d074e122a037c1290ab2052c02a870318a61bac223873b217206048c28c471476231c46488cd104621a43d482150e2205cc363806f01461eb430b86150f6e2ca461481cb161a1bf484a8b0280df02bc36586d10d8e15644c58987224600241ac8335066e0abc147820f0422051c035804d02121384614860f00dd0f1e1e3885089031cf437f8731131a2624229876d0e7a1684240485180aa27f21e3c055061a29f41b9873d0dfe1cc434286650eda16842ac870306ee028c61f8445093a2cd452588510246060451d8b1f064a2ca430b86a3166e0b8c0d985ef078d2c7e4c6898908a6120609184f509023bda428c05506e629f439e86ff0e621994186868506ee30fc3b680a3093a2cd458f8a4a8d471a8c42888a50a42443259bc65b00120dc412a4b35888a156485c86d3023e148421984771667209c42c4b1f86e6015453e876d06ee1cf437f848b8e621a1461f85a1014619942454b038c16185410380851851122e24e8445131a262424583451852002430a83fd0cb6214253eca7d17e20dfc60d4a7d86ee0e14629448182be16342448101020e021424084e49497311c1bb8c1093fb060c5f849fb8216121c08049f7830228ea245cb0d02c605548258131091512ae2e585d30e0246e21f8c5c30b9618e21e3cfe31c56116c7ec4391821604041c6c0c909c9023e2a5904280ab0f1c047805483c70b24233408f87e2114c381839106de0ec43d1856103c6119c17982c92162023c1c681810e061a243208559176e402425589f7088e0f8451244ab93fa12ac52749f7948e28a430a844693e31e8c8644391a0aa15641f8868908a61c0c1b787a308ce27b42d883cd21be0bcc16490b1092e0dcc320838d13f613bc2c989f70722166c58f8b3313e22cda4fdc7030d1219042ac89fb18da2fec59a8617088d27ee094861519fa27ec09485590b361bac2238c0b206927ee30a8559167e323c03b8d8307262f6a4fbc6151ae527b658183f2828305040a2919a91831bac7d84603861a244a1f8c4530e06119c16483f106de0ec43d190b10ac20f3404781e306e60e3416482f30e0629f430190a30c8227ec0c084ab1495180e37585590b3627b40c0860309de164c4608a25148a27c60a5873b088a348c8c246039452180c52349ed825227dc0c084ef0b3627c44fa89ed088a0ff40a5873b233a200253ec9fd216623040c08a4e93fb06044fe48c187c201dc6bd48ad823e44a2255c61b00ee36221f8c46705920bcc22987030d8641541b787a32162078c1c683f10dd6156425590b9182631a4301c61b088d12ae85c8b3c87e31c0c3208b4918e246ac64e41e383c60fc208dc73b070a461446388c90c46046a233c36f0f460f42223c6eb0e760e148374055a1620f1c02a82f30ab20ebc8e784470dd6119c85c8c1088cf1bac16482f30e760e148c288c910d21c5430b90b91675111e02a83c70ab20ebc8e784470e060e4c770444785923dd464c8b4507231b4c08f8a7d06150e361cb8ee080ab01541c888ad078e05b41c691d52156060479f4055915a0f1c1d7816d239e0dbc1e8879300aa0c0c23390c480ab0f2c1b9855902da180c7b386eb0252166c0a5873b230a060446388c9119a298c47b88fb0c464674434821509de111422384ab02e620ec36786c900aa22dc38a860d118122b61e3836f079622b464a918302a63f2e0928043007a451412748ad87160ebc8e7836f07a21e4c89f830d115a196c7b78fcb047e38b27fec65b1fd13f367ea8f691c4f090c713411382260a621e3c3c70d8e0dbc7d1d1eb0ead1056375841523093bde88587ee93f31d0411048ad96c62d5487a8ba6882b185c20a43c7a22a0f1a441c65b04f2029c70843c7a1620f1a1b0c36102cd0f1e8aa83af239e0f1c45689f906260bcc44149f9878e119c456c16d061a27e44568f669ad71564094814696bb0dbc1e5448b8812122a590c27d0b190f1e5ae82f3217a0dbc1d791cf0e062c844fc83bd21560c841e3918304aa05246b543c79dee0f1c3ab87d923c6196c8928ff5054a3c2277bc9f923ca1f640fe8fff1f061a6c7fe4d6b83f635ac0804b2196ba42f41b78123075e473c18991ef21062c848e991e10cb63bdc1e38fa11fea08e47844b5da17a0ebc8e78467061a0dbc0918fa323de420c59091ed16b93e8e8bf836f0242048c8ed83bd061a41a47e68f731f5e3fac1208fa2a0d3048c3ec91e900f641a28f7c36f230609542c590330ea947b632d8fcb1ede08e477951eba34a1d528f4c7ef034208b44a551e7833a) (ReplayFast.packedGroup 6 0x5c40e885590252060c0b8838b0b360c340c28bf1185218541608bbf066a311c08f86d3037a1c3c29088af116222e463b8623000a14142838d6b0ada0f7c0358649166e30fa19ac989131a04a439e85a1066a125c26283ef187d0b0650182c1195d0fbe1d3910b0f660fbc08c8659133601ac45543ef82c605ac825874d07de144a19ac989131a442c2274171830631a42d2879102e201548908c3317d60c3419a87e1a3962eea101c1cb04051b460c18bb718d206145998c4e8cd3208c19b446da2e22652227c4f508da058c227858c86171284620417b8f1e1cf43f040a38146060c1868703064a1a240bd85a520aa015418587910da213643b7838b0382151443d8b2f163a19a4592487b8d121c0c3208617061a1c0c192859b0252216c2238c4d185e047c03b8ea11a52358a42dcbf717d22fbc375811f215d1b461868c230da22c9c61d855500ee04a4375806f0e2a2fac45c86bb000a04640a3430b8e06190486a86d11fcd05ee0c1817b07160c2c30b914a861706145f88c5305c71564037417b83060c3438183250d121cf46348b6d071600240c28b2917e2069c2ac861706b231b40bd8c47023e1b4c165885b061505ee171864109aa05ea171cfc91de21d345ed42118b4a0c244c940a383060c34381832501460614108830920aa2cac62b8c2b0ab2186c1c5844717e508460c18c4f1652304426d887b166a0e2c239827d00120b8c0d38dc7041f3bcc11b8ec48147060c39e8bb7041e2c641a9821101452c6658c870306461cf46058c6d9f9e0dc400491ad1dea06140d38b2896330c441818b1898171e3c605420f976e060c1074c6983060614608c0551869028e0518c3707162fcc1ac800916db2db426a8b34841f083c605c185189d2f6e84182e30246144a5dbc1830b4a0c243c890d51325124e26784928437086c820874e975f13645b8816696db460c1a283710b121d542388333808a0cca59fc79121a9113e2278658967b219c3fd4293860e0a4a59dc6eb20dd2ce60219082866b1bb419a8a02966f040408580af092e11e2307c6eb0c1e41f259acb7123050dee1bf837a96671e3c33d84db0d6d0a4e36986eb052641f2598c76b0a5e224a58fc6350f592c0e0f0913083a30214882406983a201a213dc61704f61aa2525c043206527f61b891be93ef0ff424c841e9337051c68b8d6e933302bc828499380aa30da4c7c55906061bb481a49418b12059a489d161046e090c795446d8b12412c1f7846c8bc301f4080406380c61782059c4ad016502fe083810b017e016401248ab817e0402452c4d90381140626d850090df1134262846e8a03058c883810a87db0f84280882e80930fb44379119009120be24c8b6c8bcf179c421406187d21574030807d08711db6417870e8e2f0fa487c46e98402042a368c6d118c2186c59c46d18c2e185459846cb898646544a046ab898616b2242c4850a851a8e34288428cdb1554334c61500dd184e1c38bae8c1f15ac4644501966614022ddc3e10a03152c2c985008b670e9c2d7428f86e20a3a19ac817066915fe83e81c3838646622b5c86911290cd64578894856b1e7c2668d6080df1bac0a583850e76111c8c288c71192208c434870d056a0a8c19a405580aa002c037451d84ee1a9a103c1cb040d13ce3c8873d0ed614bc342871c88c31e7c851445d8ac2131c2d9441d895e111482641718f221d141b48752827b1854657411b8ab6197a030c3db00c102d63cf87528167164c30a90b51a6a188c29088b10ffd002e1c58183001502a683d875280170c34005816d01662fdc05491b48167002c0b686eb21722fbc2ad91b50dd641541848be90b5a2fcc26787ff17da22bc63b88bc80170c340058791015222ac05981810d6228e44898a3281671cf43c8816d030246dc83890a30b6228e42978a37092e1c743328b3481531cf43c8855920aa1db486f8d81224216c429784970e3a199405480b3016a2cd44898c24816b309c61e8615088a1a8a059c65b0ea60dc400440a998922cd4620400b8016052c09485590b3605b40c091b311d6239c37590f30e760e1422390b92386461451c88c71192232c466855b0382211443487a9114e085483884970e2205cc8db86c70d96185430686170c12197c8e389ef07be0fac08c8123232e10b46b591bd009a1114895851d039615fc05491910cae11743fa87f11bb502a6026860b0d36081c23190950052088c03c80a906961f12005d0550612002c05980b5184e324461740b58ab218542238603189902ce82a8309001604a42ac84530ab6070426780b3185e309437590f30e760e14223866b1772461430586172222232459286c70f52072c304865f21260464103806b1ad502ce0e084cf092e156c82a8309001615642298615088e311422283fd20b202cc42688a508ee11e40578171016a107409e86ab166e424c8bd811b1a5504f60e084cf188a19a433386910279107609485590b3605b4381831f23820eb46749034827b156c2ac81c1092e18542678c4507fa4164091899b13320b3408d87ff0e2e1ba436386d110c618243fa88bf03923fec7f182d91e45046e08c81c1092e34fc3de40b390d241dc38b813d0839002e0a581290ab2166c4c789931856315c08d86eb0e760e142238c49230a184c307855b0382231c46488cb119a125c267884510d2))) (q (q (ReplayFast.packedGroup 6 0x106c3e64a5d82a2246448b904a94a708dc7604a399a4203b46cb4a298dd622520bac17523b918c63cf909e88770464876406f8aaa18543bb806e83bf1384318843b03bd278663b8389110212fe290875e83cf1df437581e687d31eac84f41c39452070c1f48a390fe60b3c60789e0838728a40e1877507d228e41c9836f07d20f3451c41c3897e27840c281c2948f1e741e84a29897e278460783e914720b3c53e846694330a2c8cf906a897f0fa43da8a3887d30fa425f818313c1070e53381c300aa294a505c4970b6112fe25f8a19148d12fe1708a67097e29943c281510b5615848cb8a530b5a297424b876b14d228a433588cb114e14748c18a0a9433070c1708a670dea286425f8a650f0a0bf437687ff115e0e245148a690e3b05442ce876b0f2214a429785310e3a1cda531c3fd088a350a25fc2e114ce2c5c523855502a21bd450c86ed0b3a070c83884610f3e294c294852f0a62297424c8fa90e6e165c1fe844506e602bc38e812b08f229a442688270ef620ec465918c888f04d47d441c3897e29a40e18a670dd63044532844714721dfc187819114c616ac52387ff115e0e24514d07d19f9070e25f8a69182229942238a39160e282c1708b0b06d228a40e18a190dea46820e1c3790efe0bd40e1906a96170b845858447888e33f61c58a28888f33f46088a65097e29a439d87b513c2061453182cf0b561e8c5338a470ab216c43bb91850c2a125c26188c9088e297483b81451add33f625f8a69216228a41c1838513c21fcc50c4c1198220dbc51c8cfd0f3e0fa267ecc1106de427c5318191147130467d18b07141605ac3ec8238960f0dc40b581670b12162c0a8847108de2c1c4f0833309a6303e0c28a6296172c2c51c4b0d86e24322585c425234112fe25f9155147112fe0c189e11f560fa60c88a6286cf1d0c1b3875287c704d40bc41d58bda0752185c45508320f8a0d4c68f08ea12fa04dc30b181e30443c1877718a501f6085810702ce05ac041807d0135018626a8b0d03520fa4585812100c21962674c36b084933663d590a2995315841d84c998ede32462988c8f818a1cda39ac6230e6931c61e1831e8e3b1cf4244871c98db28d44ee818b14a931a60c6818313a51126004818d0322283215ecc69089213b2153cff714550a9663682a51cfa0a9c77542a5857a0a9474d4c6d9df63a9c1558fb298d315942b184ec86170c2c634877f0f123292634cca10f02329a608cc0f18ae1de46274c0f8ef61e143c38ca286170c2c628435f871e0d7a386c5512159079e2a886150fb6079c38641bb807e06ea605c6c105291cd639a899897ef052c096838102e52fb62ef85a707c622c641b87f4847308e44584bdb9e220882024c55d00912efe2d19166976f0d6414581a71dc911ee63b838908f52db62ac830f0e210ca6126833f164a0a6400e91ba848f014c0e2424582a20ca211cc247048a08e411d8e38848b091c70882451a5d091e1238249047a381a458cb6d1162370c1258d2e916309044584b6d9db6374411f8ef88ea31cf43c88750967f0ebc183902e966f1bbc1694b3582a2460a599d1510d650d7e1af83ca86c305441b0447b88fa11ec2908fdc818f031c8c54b27823e0f92052c3d50fea1fe441b828d0f8e0f8c0528078964b0044007833f049a088458ec5cd05312c6620d83e2873b0e747ba4b0786e21d52542ca85070a0ddc6224a8597da0dfc6074a7d9dc20c7a501c07f22910dee1bd8a84933315248c4445f87fa117a0b4d06702d106f62ab81bc932712a45834515894614523eec7990fb923463be8d3a8fdf443c3f747ed8a921fb2142c499050922e633287668e6714843b345f1947e1e24538443188621e043c48a72886329043be8a3c808310c402081d50be21cca45bc6af08e51a0e34184949163090c6e448ab8046004c092487b8bde08620e7c1cf041121c63ec875490b736740778e6a8f9302043d8430b98b21df462a42c185820c2c61542c1896e0b0232fc55f0cbd1b462a386d08f6733642c647178a620bc2387c4f70f911b4636390dc8d7711c4239844d09d519a67668f09046e375a280c5c30ba61b92246c4f90dc9113e30586b2886f18d421b40cd819a32a2200c83711110fbe268848c861712dc1854335a2120402180c669118d0b8e39e88428583129c61242118b12058a0e8c6c7080105c630b83008283472c5dc4103828222da051c0a302e20744108838b0306166c09485590582415426c81c105c61854186885b088e3134369811f0e1e06f445788b11172148463b8623000a14142838d6b0ada0f7c20c806b0c92040c4688c4485c730bc5f48c270dd60e1439d82e285830e2c0c182c1030a29f45f88c53188e1cec37582e3a30a2324434830d11290b062ac838b030606145f88c5300de182c30a8717185108460c1859b0252156463490550016308c61d86150dd60b8c5f587430d76055c08c830d0ffe22bc63b8211215e30ca108d0551846167427a81c110a2163424b8c31088621c20e8c171014607441c581830b3604a42ac82110612415426c876f18ae2fcc61581c10a5a1bac0a583850e7631248c284ef1192233441d821507fa05cc4cc8c4084231564094838b030611b40c28989189e29f45f88c53061a140426d873b0232042c860918483a331a40c1821082e3028c3688171167e) (ReplayFast.packedGroup 6 0x245ec83eb174e0e8c3638183152a10941b48b630b66049c09a8b550dde40f44368811103116ce1cd800907d611240c18c8f15290fce40b903c87d707e41cdc36f005a1dd41e8438786c606441c3877507362e943798f1a87370e1c1ce80090f0a41cc5d14387952a060c1b1d15500110ce637f85b2850b00bc39841f38036008c09c91b883bf060454a41cd87c20a120dfc58502cd01b61dd83bd16e500b6016806d039a10fc1d3839b0635066601e8124823b01141f9406d8eea01b43f181cc80db01b4016811d063600240c186f5152904760fc806d839a0c5403687b5023a01b43da8be300da1ed40c781cd005a0bcc3ba877d0dde04ac2a9831d030a0fac4e9836311222a241b9828b05a2207c0028199207201ac03b8a8d03be098c69e41998232047c3dc8a9280db2e9c03687b5152901b6036809987162d8a036c1cd062a2d541c3812b0dde0ebc381802d063a0bcc39d828b02960b4440c881f103a1ebc41182150ffa232419c8bf70ece083404c80af030219940cc8805100e1f54414826f0f1606fc34986970cd607cc03680b8839b073401683208fbf0c745c68077071d1f2e5468a910c36360a321cb910eee2e322f4cb850eee2e022dbcba10eee2e721c7c4970b6e0aca0e6c38f06de16dc1c78397039a190c44f45af812e1d5a0e6c1cd0ab217a41c787f3072e00b418e82f30eea16c43e584970da625242cd81290b5e2e1430d8077037a1f7c6b545af8252166c17987750eee1bac0de85af030228124a4c55915362a34375861b00ee1ef438947cb8eea16c424b91210ab200b418e82f317422df454987770c3601dc0948b9d133611845c9464387260e3a2f4c38f06de1fcc1cb81cd0eea1ac432187cb0bd225244a7915309c201f24a4c38f039a0e5c3f987750d6206142f4489f9122190a2f4ca9b0ef22a521c7c02d0649073601683250eea0e3c5d2818503990e3e2f48b9721be0e3a2f4c397175a0e3c36185e90cd62ea22f4d0d9224243545c18b9f05022e3a133c267028d16be4068b80871f28440c081cd8fe62a620b4c775101900b60e6802d02d20c4c18b8009071e227c2d7877b088e2a6a2d7c447153115de1a7829c871f05a41898183001105a60b4843500590d3e3c2877f17590a765d4877b175500b601681cd0eea1cf42d786ff087e05a64aa831e805b255400481cd05e62f6418b819100122f640eb8775129a25245d38b55074616643bf86ef06fa04ac5d1838f02d22d8c1aa903d05161cec40c881f107220440028577029a053c43682c52072200c2f4802d053a40920b4c7750012060c54a815d0e860da4397834f0dae05a24aac1cd0eea42fa3e5c94b0ef22552321c643175a2e943be8ba88c87190c3c1907e8c872e8c3bc8baa87d72e8c1e1c185152d0a0608f87ec839b073417081cd063200240fc8bc1039a0c5c18c800903f22d5409587750b321dfc3778ba30c660e3c1df818308922a5428880c50e6e2d8c08390ff0a621504097828b207a13445bf872d0502334c1db8b9507fa21221c7c55720c62dfc82286df07d61f2c1c743a38232047c3dc8b9a871f252c4a785450aae418c5bf86df0c8507e60c88008839b1dd45e68bdd039a00245ec87850f0e0e9c1d583a317462d5454a8b630cf60d5487790db015e1acc10681f904dd07361b983c306260b241cc839b071e2f944a7894b16aa2e9c54a8b63215604a4836814b21de1cec14588190f5e02bc41188c906721d9c3f7820d0cca07325f2c77917c7061454d4bdd974a2f740048399219d2f765d28bd90756062c54c4bd997b22eb43c38ba697b31dec3c08ba497a706345084bcd8eea2f440048bcd0ef62f4c0c18a9897a70e9418f4bd1a2420b225e6c3af063e0e941d38bc783062a6a5e0cba7075632f25d9c3b90b4d1a3e34785fd08ea02e433788670fad00e60f285f9083600bc2f28bed0b4e196c8974037807200da0e3c04f0bf207940e346218226419c0b1453d8a7a1cb2200c4010c410d0e1a186c50531296e5d9882505c2322a412c82515ca0ebc0c58187190a296c1848b1b191120965e08151061e1c0c1d78b3517220d6c4f580c50a2243845e8831f0e6e30241b9812b025e0a2c41283bb1c3220640b1881110460464198822f05892f060c68a5a976706446424b1b8f0a028a3f6c7ed13312a9e3d0836d0ea5287605e858b204d25963c2805492c732ac2a1494387fa129423e47ed90aa31dc41747058eea44821cfc39f169505be0b7870517b905be0b78bc10fda05bc5e0894317ca1c743c890d5154d250e4a1838b1765250e1708be30dd605bc5e0877b0ab20544182896312ca41f4464818d10d241dc50e8b6d1452415406386c717b22f1c5e9811b22f642a40e083fd02420f7c24b894306692a9e0c68a1c8fdb060c553470582de06445e046518ca211420b7c7b5154e05bc0c28bdc82df345c50e87b5154e1694167905517c62f1c2ac87a321aa448486f85b1179a2f640f18bd3092e164c02a83e109de2c6c30d807702de1c143f64d178f6a06045534cfd8aca427258cc94108e11cc62ef8b188b0f1dec37587648a7f0eac06a87310b0e162c24a853f02fd023e369830d011d304614f8fc0981f18543b644f989f20a62585c593011d2c1e48c8055130129a64ec80551469299e70880ed1aa1038e06b826e81bb038c06e8d0c94cb)) (q (ReplayFast.packedGroup 6 0x1ed400443bf85c200b40c68a111b0204ac376855902d244842d8853103861cdc27780af077e283c30a83fb098628242cb83fd131d0fee6c085310e6e16c435880d509cd0efe89081c309de16c424b816908c2427c5048a070b2e0ff4222852687331bbc3768bac8567091c159839900120efc0c689fe877f0b845ac8169005a0c240638b5716a20efc5ad83f98f22435438e43bf861e128c30a85550cd62c441da83ea8733091c15987a305c2198c5ad859916b21bac5ac912116a605a4358802d0da6047c1868a7d037a42ec752813b169e054445d8d6921aa14ca123c24705c20acc2d2802d07322a1c5ac80a30f46435402a8b4e8733091c1df8399061205a420882e1030600243d190df224216c486a8b97173e078c24b8b8f07fa35fc8c9439986120b840b485a5005a028c3d190df224243542018615025a166c01683f9170e2e241fe839887f300b402a43bf86120b840b4802d15322a5c37683bf00121e8c1fc43bf85c22a643768309152e05a401683bf15361e441fcd12121aa2a4c0818a8e877f04ac01686ed05fa1ffc457838918ee15541be83eb083e463c3328a9107f6124a123c2b305c205a42d2802d18d200243d18d81224216c42a283bf1422274c12389ff07f2070c37683030b3604a4261861509de40d41fe8a08877f1e8c1b782e10b62125c6c08545224205a4208802d00e606041df8a9915262a1c37684ef0256107466c909f0f9627b4547831d07c22f447ed441d89de2a6424b8411005a2a5c13281031b062a3c2618a9084371cf410d42b385661bd420e800923962f1a20fc3fd094619ac2bc90d285670acc0c18009083b1e8c1b7916e880700b420142b38b321bd40b482e10aae10742ad8a9309de0e2c544873b083e1a243cf830908c2427c1fc85b115222a3c0398497088a164c1f089f7056620f408c88610292058a159c7ed05661994227441f8dea10742ad838b15121cec54982e1153205a42088a9704ca1bac0b48557005a0c34369903f03d62a3c332866b0d962a4220ec6f505c22a643758169005a0ec48388009152e0c3c3ff88af071241f41c58a8888072ea402a8b8c87f316944e98247213e283a1f5c6eb061e477c2c343a3a1420d3a1ccc4ef131d0d3e095828b07f10a7608f86d30379091e0168a0700aa2842102d07d119221a41838a2882d3091c0b48b81040a00240c68309140905a6123820500120a74123816916f20814004802d0ede435445285310ac62df45c1830f16362a340638b7b0f222e14335834f070f23244348a28869f161c83e8373160a2d7a169c3ab21c105a61238205001205a414ec18d140909ee06a850c82d3091c1708b8308a616940168055151a1c745c28247005a14444f58168848f0a742d58561040a00242d29055232e16b424b82e10ed6063405bc02d140e28245088a1300aa1bac33589d3016e0e2423d8765015e0dcc12240b794261bac004830f005a22bc45091cd16da02dc39d838b140102de308860d0012284c335802d04f6274c375844511ba236c86990371192232c29184030f5e209c87280af0e6e091409a837313fe0b4c16886bd016e195c3fa81c4816f19ac22282470fea1fe443187d5016e193214ec205162e002482a818d141d081665485a5005a0b3c5c1829d140a0814546805516f21e8c86a4205859e2e0c0168204853b0b3c5c1802d03022a34102c6630fe60d845c28169969a2a2c5af402d8eea0e1c0b4802d053a1dec3bb8009040a202c3618a0506de10940c085b2840b0e1c0168169040a1dd435885e8853b0e1c01682050eea1ac45c2402d870e1dd4890802d02d208142d8829d17422e6426784c3099a284c1f58bab00e6047c8cd429d805a0e1c3ba81690ef61ddc0048399053a428c504836f084a0604548429d82d21dec00487770732283c1b7842503022a5a016c02d070e1dd4505402d870e00b414e834f08390e663ba83870b62448420881690e06081440690d50b6e0dbc0f18d7f0fbd0a760c083870eea448403983fd0b2e05a42aa8703040a0e6442690770842107c38386150c860e8c2db829d09de002441d87f3025605ba1d1c3870eea44840b48205005a0e8c1f085771741190e1c38775224210440b48703152609941f0909f151d0e661fe8169040a0e1c0168399153615de3bd841d88ce00221ccc775070e360429881690e0608147d48737015e11e422283a3073210721d1c169040a0e1c0168775213e2e443bd83a3001110762bb8008869f05a43818205070e0d3c3bd829d0612284a1f5c169040a190a0b4c3eb070e1dd41028169069e2ea44068bd282d300243da8168873704d437b88b282d30fac1c38775153205a48908b9e82d305a45d48205175a1dfc1cd800882d305a4508818702d228441c38775001236044058cd90b6215141f48b83172e125c5c7807307fa10741f08cf282d305a41c345bb90be21542dd4731a2321ec21dfd09b15310816102836284cb2a5c54c86151519081639e838707d61dd43988d8120aa20342978b31110a472c3408265167e1d3c0169041077e08243e48204877f00b46bf83bf1ed91cc61c38fab18d116ce54b8b1715190fae21a8386856315241f0849907fa0ac21e7c393079d0e8e1cc83ce870f0fac1cd8009070e2e9c3bf8ba3129e252c5ec802d0eea0e8c1d987dd0e7e1d3a1d1c3870736) (ReplayFast.packedGroup 6 0xdcc1d5899d0e761ddc59d444fa2d2113a287c29b11da06cc4cb89eb1232143c4ce87770145143e48c85cf0ba617542e585c30146472c14b44a98a1e1f648bd444f83fe06cc34484df131a129c2e7899722ae172c4ce86870f5a1cec33590d32032233426a85f5223e2602225c689053623b40d9899703fe0f641ed860b0c2a25fc26f8085131a455c21e84a70aba17444c2429b8a4e085602b85a107ba13dc39e858d0026006c14d4057889626540ff81b3132e26743bb866b0e76434c46490771196209c45383d312fe233410a84a9089e148c02b814b070a02c40b9405783fe06cc4cb899d0eee19ac39d90d3119241dc4658827114e0f4c4bf8919177e1bd42d5895b00ae2602227c8810b5626021e9c4a90aaa18541fe844e80af0e0c3bb86eb0952234c1ec83d3239225fc358874722f6015c4c245278026006c2258437030229748c1800912fe03641ec8013003641c4235855b1302022442080a70a4d112e0c7898c82231cec3ae811106e60e0c439895b0712072c83a875e886f0f641ed856109ba10da17dc79503022464048cd810a5e024214dc18114b907ce3f983bf12c106ce01182e1002606cc2bb84fd024a0b8417d898d21da45d449341b3831e07cc22582e10cae271c8bf83270026174c01185c3062a0c6414d8969127e06cc333895706de2eda333c36b02ce06140a889308caf1684011801b072e41948bf9169027245da0f9c44b05f626748b182fb03e625fc0ff83d9130241145a589850c1b199414041f38aca07ca28bc3d907ba3af20f9c6f30b4210fc8b483a703e5112e17082fb0e7618344c688ed0aa6195c48c89eb12b604ac377898d03fe004c00d8a5d22c626042cb83d9088a164428b8995208a2614277844b12fe0ff439a88008caf0bec30682e1030a2632306c0130046007c00d91750c1a195c8968911062a45fa32bc8e10fe62362306d1750cae0e0c37785530e760b840ff868f0f6a173c2e985d50b96170c49586670b1e1832347c7a72195199e14b90fc8caf45d417088fd225a249a1e7c315079d19361ee84f70c87057c2c6461183122462306c3d9208a248a2f4c58b0e9d11f63e088cf0fce209c33583850e6611f221ac18711f910561bc857885f7064417d84350aee174c2ea85c305f6173c2e581ff082a10d414b89c302a2165c277854d22d2271c2f489a107fa063447e917113520a0439a875b100204ac1ab45e9a12e13842dbc18d11f910560c1841488f706340c188d9124e0c24495444b89c2425a17dc18305f61056170841485f7112c17082fb119e41ac1abc19106ad0bee1ec904503fe0b848c0844b06f2165c395818d032223f42bb8b3509de253c17d89a107fa16cc1abc6f512c10bee1ab83d90aca11ec4b082fb0782466413989c3211e24ea2d9c12b206241aa2c3d06b0af205ba225c44b05c206444e3439b862e0e6a2bcc73b0cd61d8a2bbc3d9208a26ea225c18322d206441098926882b0644493440380e610520ffc1ff0af226e2159c1570e1d07fe20189830aee161c2018983092625cc1bc81ff0566257a0ffc5b3089622bc2c3840313060f6409a81ff136e0c3c37585590e221b1c8bd8a29136107fe37b81fe889716cc2c3840313060e242db8921092625cc39d837920fa41ac3b089b712be1b9c2b1844a89271d0c24945b78806060c4c145b3880616cc4c145878806260c2c385b3832226ca2c3c403130615e44dc877f0ef626d43d289b68af3100c4c191690aef060c490446b89ae11aa293c0731a2914460ab83ac8927168c0ae870e8807100c3a18bbf092514362ce916c880725cc28889b1080614344af4403880626dc8ba8921073a26e41df87750ef244844d945118046174c14c8973080626dc00985cb0b86006c27e86d30a0214344af82f905163ebc1648939033e06cc78c8ee903b23d92286c7f3092507fe2ce8563237106ee0ff81ba8807100c0118013024a45d48768920892745d4490447b8dee112e2d181352371020e041810a880b0ddc60f432f8dee1bfc3d642d18c8e1a3a01bc5dd083600da0e2c24d067e46ea0b8c1190da1015e3bb88c3119221a42a5817109de1ebc46588c70e76166409583030ee632bc59b82d110761b3c364860d00ae07143fa87f910c6195c202844b0cce1934197919c889f264c6b742678a92099c4cc441d9c0a371c1128dee882b0ff41f0844513ee40a423c440387b241121fdc73b08290e8e17b82de873319ac4f042b38dde0e8a0b4c0b702d20acc1fc839887470e8c83543f9805a0efe83588c90f5e0e0c377834e87330e2c05b81f916c50ace05b89eb03f22d52123c4d1220107e689681f882d32e9c212836f03f102de0168247056602dc184816905c20fe41cc83bf17522eac4a8895307ce32645c6830d025625148798b9d16ca0da43f743bf99320b841fc839902d2031c18484030f4600241fd83bf06fa2eb21fdc2fd0a2200b43ff88af102e43841b983fb069e2d9a201cc911b010fee2aa802d0ffe18544578b3b18ee0e2439d841f16c10efe0168bad17522e5c75d8b8e84f7185459d40b7848e0acc1df81690f4600243c8879f05c200b405b818d1422284c507837d07d6199433586cb141102de17087a302d21e443cf85a500120bec0168557031a28445098a0f140e0df430a84ad167602dc39d827b14010efe12382b3077e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e376812b10bd0c462498057031e44b447241b3810e015c24981b2810f021c1888057122a249c7f087a10607064448c408786ae07fc188892b0b9e01c48ab8057122a172c04389310d0e19ac181435780ae245418880710e06021c85887ac8623015c2868914856719ac3bf876480e301c41598057071625da038c2e100e10ace15983110322015c3da896a8623124c15943039a0645b2159c0570716061448a42158aca10f20d9c19112d5021e3a285a1056501c602b838b12f5015e0d9807100ae021c3da892c830f061c30a861b1279061e4d18617126d021e8ba805680e3015c8ba807080ef174c2e186e520c901c602b915500e2156403b805703fe24c439d86eb010e45c41848891123e249c1b985910ef22c8a043c8d9010e022e0c78926810f23643d0836f010e44541f484670b622474491891f17a201cc485861b071d01de02b87b5125606cc02b808b0f461ac41f8807717a2119a03bc7a30d62247430a80130036242c046831100ee36246b1877712620e5c190408b83fe01c4493892b094e1e0c2a8808b12621cec33590d31196233441385f523a216540c7891f0ada236428b8fc71239022e8aa805680e31ed402bc057031a06cc02b807101160c0c10a818703fe100c3c2835709be112c46c88e105fa0dd48b484df11c204ac2ac8bbf0e721ac42b083d907b624242c381651676232408c860b0f52051e801814686af100c3c2892711fa105424e9169138e41f433588cb114e14741ab4187830e10da225c4df0dea236221bc40312ca105426f85ab11e9105647e85171351100e48084df13850d5e0a884df2306253a181c0570322100c166807100ae0c0c0c18357124d100e045807100ae08541818961061e0dd40c688fd09c2100c0c189270ab20f641ed8e7f177e271c6478739167614c484c44038ef639fc4e34303a0aa021e1ec801307b6006c2b0843709ba021a045c1b300ae0c0c04543238efe1052181c057036601c458b84df064507a66c08747177d022e0c889c480e306cc02b807101160fc40c881e91cfe0c0a1e9c5cf0ba617542e585c3052e27243c389c28607174c2ea85c30b9e172c4e1829703fe271c34387ad0cd64082048c12b131d022e03880570116024418183d3036607fc4d289cf0efe10544658827117a458c4d643d3860606cc1f881ff0f0a2efc59a9163016e0f4c52d89a70cb618548d2901e87a709dc3c2907d0cd6232c45383d3133e127435343d389462082181c1b303fe165c1ec89a31392272c1fe85550ef641f437588c911962334434882722c626ac222849908f202bc37a873702de049c37e88030d8e13bc8bd89bc812301c402b8091030624aa048c05703660a6c2e780710b96022c34381b307e2015c0ff87850122247449884a30c2a41f433591c91192232c808891f20ee209c45384d907a62362048c18300ad022e0d9873d0f224484280874e80e3015c34480710b4a022c184830308f61e5404843038f3e0c0a191c18d12090c0e344909f0b4a11ec2ab81b303fe1bd46c085b1224214c424b8737015e0c0c4d68905080626fa181c55707fa165c18184790ae611144d7895d0ef616ca181c827119641f40c689088537060c496408b80e2022c18488f08117063402b407180ae06cc0ff8071011626944d08551030624748b489a720fa23342fa91d1133e45c40c988f08117022c10ac19100ad062e0c5819311b1022e04589a922e216dc02b408b836607fc038808b00ad044624c8a628117126422289c507fa060c493808b0e6e02bc23c8827119641f4088408b938a049c09a896122d243cc4e3407180ae06cc04580710f0e1dec088d169138d022e02b81b30116015c3c38e76811727140c5892c80e3112c4e24057836607fc1ec80130b96170c00d8997022224d414d88ed060601c43ba805712fe022c31f84a50c3601d46be8d75042a0c8c4c6844ba2d24592191c4d72242210210ac29b042a23b202bc30322d2015a043c0870871015e038829b11da06cc02b9165162e2632038c071131a0a6c17dc18f11d901c62258111126a0a6c47680710366265c188801b0026021c18185cb0b860bec0db89950c760c8c30b8d6288970a6c4768111126a06cc4cb83d90b96170c02b8b1720e225fc31f846b0f3e156c30d884120110c0e14d88ed0302246214dc11103660a6c4c683030f2224d44cb83d90026172c2e1801b21b24354890897f0c7e0234420861b00ee35d2181c1ff0366265c14d898d133a044449a80130b9e172c2e1801b0612265426f863b0d0e185c335897f011a01dc6c3429b8366265c0ff844f22ca112c14d846d0605112e253849b089511b62c8916313010c0e4cb899d0dd61cec8b285510eba0e0c181444f836645a44cb844f132a16948ab829a889f41cc8a7430393d6256a14dc0a31231044614d88ed036607fc181899502220c244c6444b88da2602088c99508da26048a78591132e15641ec908f12fe12844cb83270b9e007c8b48b35133a459411086eb02210c0e14d88ed0366265c0ff85cf0ba617542e585c30d120c0c48c80a30eea0a5c3bb84df133a25fc6c091210a5e43544c288850c1a2602181c1b3132e143c4ad830302561bb422586890ab20a6c47681ff0b2e113c1f8897f07fa03142918527206a0c7c67645278b9e174c2ea85cb0b861dd476382968a47) (q (ReplayFast.packedGroup 6 0x44ca015c6ad0d5e058400180011cda3e447ce84751c22038411183df08ae22dc015914104723b6c1a0833d04fa12440838a50805738447c884571cda3e7423a80e1020a35445288419085e290a000c0030d5a1abc0b08223000239ac706824b046e09247bc8f331dae0cf413e85ef2282086400384910076041474680db116e3e1c22d8a5103fe07f40a18e648003000c35686af02c2088c0008d97049608dc1248e671cc2397419e827d2282041469080f1007639a445b81ef03ae07fa000c0030d5a1abc34482230002384c125823704923df479c8edd067a09f48a08d5300563e2c01dd0810c6a098a015c0e1012a11642f284190f990006111802b0002376c12b8deb0462370c2f7914103ee42040dc8d0d1c16009c07381a8800311d422c803b01c2025422c84750172000402980931135014e323866f0b6a014a049c34b0155014e22c865d112e1f3c055403b8c8e1f443eb886b10ce19bc2da865c805711d432380530bfa02ec337889d110e42240e482cd00560384168402b83ae088c01585ef228242040dc8d0d1c16009c185402b83ae08e46e183c503b600ec70240038d5a1abc0b086890446067c12b80030126090411e802b047210546c98dd31b7e0f1419e80eb0c8e11d413e80bb092208d2015c6af0bde450401580071c6e086419e8db3028638a40fe81fe805745042f786af0d5a065c6cc8d951a0a368410c833d03c2013c58180fd1b2209f43fa87f9005620dc3e3830b00f2366c2088262832f1abc8a081050bde1ab407581971bca346c10c81e11b7207640fe81431c5d098e237909283b31ab484088b71c8611544f9419781d6191c0cb81d8835311540d441d988ea1abc8a081050d5a1a2405d8de1078a0cf413e8491146e27d431981fd14c20c1c6ef40bb8bfa44cc59e866e8127088c7248e531bc6367c075847500a6024c8a08d1903c22c0c3fc83b90faa202405d8183050d024e2fe8053044608e46e8833d03b244cc3fc87fb0faa219c05c866f012619141104003833e095c35686af02c2088c11d8243047e000c11c8ebf1cbe3bfc78283c5067a014c04a80e108ea09f405c84910fa6221c899823584e6041c51b40038bde08642f78003212903be11a913280071abc8a0810504ae1ab402388b701de000c6c58d771ada34940758457067a11d4528827d092103be077819783ae4242077c047004e03bc7398ead1fe6401480a8f21012a014c8998b2507aa065c3fa8fb9021a0a32077c0ef03de402c78f8e711606013c04a8475046b1fe43ea80b883df106422b89f30c6a290a0cfc6ad0d5e0584111826f044a18142f7914103ee041484081b9116e0034021819f05b2161c11a824304523cc47a68d451cc6115c07581ef13e508d62dd8143044a17d46db4161844609741318161044a17bc8a082350b6e16ec28685f5043236da113c2271c7117d6111822b043236a22ddcd0b04563462286c1e10a1916de6ec822b1bc514360158225044614341158df71bfa2c0c3fa8837061622a46fa450d809e00ac11282231c92394c07e8b030ff21f1c03c84191152390211ac22302c208948a085ef048608a47a68d451e1e3d4c0278b0303c208643fc8e850f8e143420c81431e62161c0fe908082c3088c11a8e111f3a3e4478983411db645046a8804f1152424479881d7083244c40b0850c846b088c2db8341046e3ce47608f0d1e6617bc8a082191a823a0c01582231152424411a8f308b6f088c7098deb1c1a376c1188dc30bde450410c8d0d1b5600ac45490911c1608d60eb830b116244c2119c2330b6e37ac11a8e068b6f092c11b8f2c8467384479b82331ef5161e489916104523d0a2bbc9131edd0896112823b048608a476542258a7e37441128dfa8a7f08ac11e8dc08a4f08ec1218ccc8a470ae460844bd8a1e30ea25cc4b9097a318228ec4f50b19145628a84b50962292228aca43097a317a287c8251915143601480f100f10b4602982d083530c2c20c908910a606a2168c09505a1019637d8064883b3dac705420f883a083c11d822f1e55137e18b829489bb13747cb86991f39137634686931f2912963c885b087cb106c1f2449b805e2fb2225c3fd089507fe12683e881f703ec0ff42b18b260ac2185c5e50615018628b8060838b2c940e241378f1e2232034c13700d1124e8bc805688f7457c02b446da10e015a235c5571335117e2c9845e8167152c059444f840246ba225c5490a2901fe2c9908480d301fc034443786fe184a1a0c249045e3cda08bc341022e0fda20aced704863732201cef30486371a1f8c5a30b1a14d40bc43eb9cfa39d46d28e7b048600b21f4c04b210616fc0078220871f36bc6dd82a31b590d767c98e4b0486405a0ffc0f901da38320d9c6850a7d059639e878f0de1051e2a584ef0b2e0ff42dd412780aa26a202bc38b00ad021e8ae898c80e314bc442405780ae021c038818312d5021e8ba8071810e2efc39e807100ae0e3c1f4896b061e021c0d98977177e1ce42ac81ff07b20f6c4be877b07e214c409381351b0241c44ac816512f20df41ae81190cd62cec46483eb0c161ea40a3896e87e3021c02b81b3071e25dc03883e912d60c3c4be877b177e1ce47d48373230a232443483d90ab21bac38886c722f628a44ba43e98f6a021a1c7c493010d0c4642688c9083d06ce04383110365) (ReplayFast.packedGroup 6 0x2a1456147c18b46258a3d4ccab0e6d1e9e8b289c7131a1dec4e24047808e11c2014c02900f11e565358a710ef229ca2fbc41109cd00ae20d802a8973088c841402b805e177c01590e70bed07b60f684b3896612e23c5c22311511d7e021816a83db1d7c25881ec8ecb176c22d8a648ebf295c25b8a428ebb0c1c82f4635810a423c31a91028eb72ce40b547478cd60a023a2c4ad14a91cce642805519491cc602a8a54845f2b8c1178af28e232b0c22e8abe8e1f276c4f3861513c91bf605185688df700cc2c646f3831a2772378c18114691b461bc89d6880b1bcc378840518ad0dde3688c3b06ee3022379cac915fe0de455c46f186fe0e145f946e5897a1b44558837915811b461bf838517d51b3e02a8ca08d97060c57b46c997ea028c55646c38eca1d8c375873b17e91afe89e8ac08af32cac174816e897f1114335849d097d08ce39d8233118e15e225fc59910ae212c46384bf08ed10be11d842e8d7b37441568e1e8d6f196c18541b18cd606c2354c36d128d1a9e3d591208cf309247d0467595fe09dc54d4427884e18e220fc4a30c2a107a248c443092115d63cf879115fd107e33586a9114231dc1c4841e8a93128c1fe82ff116a11da29fc73b0a9111663d08574869b0d3422c449b89360f96121853e874b177c1f241e3a22a078a038c79100e102ee1d280ba8ce319d4338867900ae175a052c029014911f639d847c82eb167c0ba45498706286222fc54908bd0d5e2ac8356811f047c04744a9915212a2347c16f179e2f545e48be70cfa2ed2342ca750efe29c233ec7eb064512561ed83dd092919be89081c28ccf0df41bc8bb48c33015c8844491815e12422b9c7990b161cfc0bb87dd0a3714c42a0872c8a330df41bc8a1487c70e941f1442387fa126463b8b1287531864211422f87c22b620b2c51902c906ce2618fa682fb1bfc1d4915882b30eac0be815900ae08ba0bec3ab036603542a0817c8a3319e402b43f3851621b4163880f0a3614641f944d395ae1fb457441b1893a439206fc4bb062241dc2ac8073126502f61d481350dfe168426980bd143a05f42c2858b0362037c2d48542879f1e741e7443b8ae610ec3bc8c4a8aeb0db41e64495892a015a2b9c781087731343c38c9e876310ec1d887b515b90ec61d8818518f110ee1d88c79032230ca1d8c3b115ba060c619843b230e31ea21dc3b115ba060c61987a3025219bc63f85990876070c86f82cf21b231d46c08c7d18ba19ac25183fd0a8a1bac3bb8311107615d42b9443b8762060456e43b18cce0c341d88c7b0612070c3da8684876319bc63f87770dd60ec433e81c2876319bc63f87770dd610ec62e856107621a160c68c328877185425d80730ffe06343de843b186519f6063905518ea317488983108cdf455461981830e3a2b72333c2e118f915ce2b990368af30e142bc4217842e1d5a32ece891ee60abc7ac46578d7e1c02291c6570c8a08f42914657853e0a8c893464785863d92322cdc51d9e090c773463b9caa0abc70f45eb8b0e17aa29ec04f0bf243a2296c52d0a79186e3bc83be8c2f1adc13081068c270684245c67d00ae4542119c5970915089e11986130c2e08a411346178c263d1411f8dfa8c270904121822b1be111067ac8ee3047a3eb2117c0cf08810896112822e8b2b15442ca460d88e21392303c03f22821ec41d9450d91521432302c0c90d0d17f61218f288bdb0a8c2db45eb9d0a16ee74182431b5116de79d8dff04863d522dac22b1ca9161e2c38229046e3a422c3cdab045636da2bbc2190b82044a2b8c419164a4252295c5870aed1436398860889f33ed47ea82a31ffd08be117849b89360924529449b9b8608c46f5447588ea32cc24d823d19ce0a7c678449b99ae0a7c66a4475a28611d4240cccf0486332223ac29f0492339a22cc73f0f7627e222bc45708b23a241558f5888b30adc14f8e8688af3b448308e7485b30b6470444558c4a085a201c4031da110be1218ef2883316fc2e087bb044110567eb8e9d05863bb21e2c3c51ed10fd636b86dd0c662cca1e2cf8305463d6a1a5c1f721210d0601f9082867b0a541dd85cd003a0882185c44500fd0be611e82431a11039607e80e510b50b6671e823d1b950b467c2823d0476395a038c0711b010a3617c881a850f054485442738ade07aa131c73d0f1a1d4a127c4c30b6108be1128edb1e6e08bc70841db83b6093c0c78181158d093e0c681da849702845904235846a092c76482371b95092e12482311be508d671e8efd045e3d1a0f7c1ef046a3d9414f8ede846b0ae41518ece83ff380c1518e1483df3dcc76882ad1eb1078609a83a516d107768bd887d0235076e0ed81910306278a0edca3b030a27620ecc1e5005212020e4c55f0a8506a616d8542833f392c0768d84832f096408041618abe0584370872c80a70bdc029417f8ae220e20b0c5ed0bd618220a1c24f045a00b2077c607081d02ee09a80c502fd02e627d84f881573fbc02b405385163e92026c4f509f6476201dc41b093500ae02680e500f1000e294852a80031abc356822302c2000c0008e111f3a3e44736809501c211d40158f890076014c11c8edb06820cf4049c27d08dd014e8a090811aa2075c0fb804d01de3c4a01dc09504460fd46a8804d01721f4c443803b1db6420431a909280770d0412b8f1303ba))) (q (q (ReplayFast.packedGroup 6 0x113c825813114060974414865b048920a6414882b10db09e4533486b844a09f42ce815f065a163411086f10b7e171c32d86390b560912414cfff1f6a0abc75446f199ba149c66046678cce03cc07c8d128ccf38240768d4a841f0dbc0608775041e1bc433387490f360da41b8815106e614746ac83879482288c51f81c3070e230a28ec0b70b3a147425488288ccf0dc433380b68edf1dbc07980f91a211bc61b4820f06de03043ba879b06e202dc33386f1148231640518acc8de30dc405b86670de1219e61c80a315811bc61b880b70f360dbc060877506a61bc2431ca69147d1bc61b9852b041a09740808a3f13b2288c141814b06031cec180466784f21dba122c6f11581083e1b48667048a3ea40a8874906e202dc5df83f104fa027c0a88163041e06740218caa90832fbc1df8bbc907710dc89b8bc490571ff4520480784fa14723f5ca3f0da6070a333c36f01821dd41b486670e061d341b880b71f9a20ac4038c4d159a1b4c05187eb148120ae1b880b70e921d342ce84f50ab6070425484690c12046c10786e5008a22fc7a48ffc900f1bac381860f112a1b4c45787eb1ee63fac1c487fd0d221b2439d90d288fb052c23e81728ffb201c4ec466786de03043cd8371016e31645658bf5070a199c7ea8a3f0cb6203c61c46678cce3da2307cac5070a2fba21bc4370c1d1fae6b380f91ee51dbe6a480ed1c091cd607681c28da312ec30a80730f7a1ffa347c55504f5199e07c8d5c8c1f44e454f45c595d608bc699444383062aea202cab10146301a1bfc37f0da10ebe0c187fc866b060c57042ff83062bfa16dc0cf033a0892084c8411601030606083af0f3e1dd43a687490f361e441b48371016e042416d8277080a0bfc37a902e85ff0da41a9841f18420bfc1e0837306ea111c5f342ffa0aa31cc0638c93094627345df8151105620b463b82ff19161cd464f90a90236048419a42ff82a21dbc26c80030fd6110c05782fe883f031c82a8c99056620ac1e08373088e199a159c3890dea1a3c33386ef20d60acc6064405831a29d451783bf0dea287a16dcca710423072084c3050eea1e7c3cd836903520b6c82a879103062aec5808ad906f24664407882b050e31dc45e810915d50b6e3cd87e6850f060c57141a983062bf2084c0c9099e0422060c60f0e060ebc3cf87750b3a1d343a4879106d20dc405b840502a22efc16d830f079241541f380c7083e20ec27a855b050e12a428e81dd04fa16f42e2820f081e030418f82dd035120ee32d830f0e060ebc2ce86f51075215e2ac89909077054418f8c8f1aca33bc09781250b1a010c414c27d041d107e13b8703075e12f42bf8bf9083e30021e4c30f05b605441b883690e060ebc2ce818d1076196c1e486d31052070a41dc703075e12f42bf8a26905312a428e827d100a083a1e4c8051fd50b6e5df815106e20da438183af0b3a0c3c414905507ce20ec14384a9023614740ee812104fa1714012820f01820f2416d831e907720ec37a9055061e27040b78857077e3ec464e4857982625145fe483b99122084602482986d206345398a2d10430efc40dc6f502dd10163cf837106d21e443a4874d0e060ebc3ba859d103641540518307080a208432d8829107613d42ad81c10952046c30481dd024622fc2df824b041e214e103832490770c1c41d884195ea180c56d483b8dd615fc5578103156920a61d7837b063e0eb47ea44058eea0ebc051830720aa1e4438184050aea2ae457085590dd61cec1df8fb1167605bc578860b0f7e12a4103481b86d21e443ba85a510360c3c4108055031a20964f4857f13ad20861878703075e12f42bf8183156120760c1881c903716943ba881b00aa20760c689e49037063452b457f86f215fa307c7910c1d1db6376812b2075183e3cf877506a61d341b48371016e11a430783070b56060c0c681d5193229cc51881c3149e09dc36986150eda0dcc1ba8447144107562d5880b15b615d457a84d90c2a1b4c4378b7102c611cc576804503aa128c809480b830627a2307c36906a616ac187818d1016326428cc1c30c1e289451686d30c2a09dc3b686f50a31202e0c68183061e16ac2ac880b101f1364085480b93ca275c4ed83790e7609ea234c7490e9a16742ad8609023616b4234815f0a3907362c981cc901301543784807870a288a402c6f5063d03d607d8d4d01ea3432400c11f03791ff60c689e881ef03ac07b8d0481e303c46cb47f5959a015461d47ed83062c023f5cb150b591f9e0c687dd8306279a3cacac3001630c23c1ca3f185a12bc61c43a5805e0e922f8c1530b190eee3ca83bb0f0617c21ddca3b0f0a29b208ac115077514460a8851088631f742188a3b0efe29ba3e9c7d3097a1dec3c08c828fbf005484547d180220eea3e7c7d10f9e1dec3c38a6e8f9f29d43c08a6c87a70a5c1e989948efb1df43e747dd886229aa3ebc42503b51e5651e8a710f0e29aa3bec7950efa1e0c53a47cfa1c629b23c4c7cf0fae1e143c48b428faf2d043c38b468ecb1d943eb87890efe2d123ebcb410f022d22200c41b08020a123eac41109d900a602780288fa730ec61a877918711f4651f8a410ef228ea3e7cb2b16521e0c596476596562ca43be8b2e8a2b12ec28a415982b2076a0e4c4f50391025604a80db0ec91f3600a800f01191f2e4548b188f93) (ReplayFast.packedGroup 6 0x46e11b8e1681bf00846c0855b06a629cc538877b061e0da41b88519141d01ae010811b031a01ac09780e3028a0b8425d80730302155c5658ac3089e2b1430a86d3023e037a02cc83d107e31dc3118058836730bc3bb8c2c828b06d48e2406b831a046c34480210b3a16c46c0815100d614a429785310ac605dc0bc81b3028a01cc1b8800904ba09e46a08d5104621a643468d311a9e354c2f785ff084d06ce010806b031a046c0a2807306e2002413c8d56828b00846c0853102a205e42b1855b0b62130c0c6811b036a30b46128c2701620eac617405980b211da097c021049d046e08d8093031a46da08ec37b1075046e01081b50b62360426b84c30ab6158c08d80bd02de04ac0c68c5518563104624820f0dda165c14e411b804236042b1855b0b62135c0da818d18aa315c6158c49041e1bac2cc811f0da606f4095881a81c7008489040df88d61ef4292871281630c3433587770289024e010909e80b315b4282402180b21e8c2ce80930e9a1d241b483710012008482a80df016213d42ad80e28163415402c87a306e200241b487910f3602c43ba85a501fe046c43382dd0d92196c08e80a3189630b41f080bb095a310c2679004823b1dd408e8abf0c062b1208dc12f0161037e01083690f221e6c3cf80590f461dd462a8c5717e6028c1df881b1591008602c87a30f221e6c3a680930f3e02c43ba85a50042218c8db82dd0302091408e844f0ab618240e0811b0dd610b408c86d1157d024e02c87a301be0da41b880930011037e3cf80590f4602c43ba806b0f361e441b484690b5606cc8db80df030211f441440df823a2b344ec8ac301be2afa035c5ab003101663cd8183045e41543cf8059016201ac3ba82330e9a1e441b8857516022b6c33a80b70ab218540ea8ae50212196c428857d15d907563c880d9114a0752119c22f0f4602c40a8874906d208ca117c791045d10160c189e4845f08bc02c83ae845f1e6c010c0b10032465c02b874d0e92008458440598f3e10a4202905500b202c425483690f360dc405b81a90a66214426780ff03062b64571822f095a196c80245338306147655d8ad915d619f457144a9880a0da41b88093016d10a63cd8371080a054402c87a301621d241b486f5025e40bc18f851c866f1cec19b440580b21e6c3a4874d0eb202c42ce84050c9a1f9c010c03d0b3a00642b091970b5616b421684290c120494196802109f643443e085c70b9a1bd4380440580b21e6c58487e6879314d439b427384923b520eecaaf1562251455a40598b3a09cc82a83690e9a1d241b880b700b213d42ad846901c7143407181dc80b31e8c02c827306d20dc405b879f0eea028c18390550dd6024c1e4857f15ae2bc44a28ae08793028c82a8703155e2ad44a2840481271364239809311520892139c0590eb21dd41b4879f06e202dc40e8307031a01760c1882480b7016c02e905280b30da43ac870302a21e8c05880590e9208ce1b886f5025e0c7c59f851c825f05446478163025e066202cc0b10eea006458b85ab0e9a1d241b883c9016d00660a88019003614ca00cc1510a661f7c006801900b21ea20a2c5590dd6023c369827281c716fc071411d8f362b2a071c24b044903062e28ae28177052c11940b18f3602c41b780e301821e7c10740b1816241541b780e301821e7c3ba859d0b4a1d343a4879b0f220dc4004857b023a13d4428811b03ba11fc0af85bd0a7e16cc827865b0175047682a8145099e031c433844f0cb6028c8eb905f18960474769414588fe16742d2853f0b66196c8eb814502be0cb42c68651017712a433580bb05b916ce1868c388af7203c058453f861a310a0a2c145195902c61b780e301621e6c37a847e816302c41b780e301821dd42d2879b0dca218a058c79b0161111e2cc85b2816302c418680e281630da41b780c10f3e315451f85ab185a12ec071877506a62fd43c881b318b2310c33583fd088e0dcc36188cb104e250c23b80b10af62b2c29f86f51785111e51f847f088e1b960c0844e8b5328bc1df8a1e895305146c5447f861a40ba23ec30d147d113e1868aca841f0c3462a40e38f22038a074c1811595038e1b480c106de1e7c07180e918ae1dd44108bf281d3038c1b780c10f3e2b24060836f0f3e038c62b87750b4a1e6c1b48c5517e601541418c37119211a44348a291891038e3cd80e281bb03a406e8a3881d303e407480f31a09038e071820f06de2012071c36f01821dd43cd836901c6113c3cd836f041e1d341b8831f0ab607042348609023612a409188bf10a5113e36485a50216040424b84cf09b202bc43382dd089e2b144608aca889f028c094838508fa310a16ec7f518b109160c08ac51596230456040f59872202456040e386e202dc1b487490e9a1674071811b0952057c403822481c71e7c1b7820f0e920da41b880b70eea03043a6879b063e113c454882910da196c07181630b1211c412240e386e202dc3ba80c106de1e6c1b4882910da196c13c820f0f3e1d243a6831f064a113c0fa819d0b3a04640af821920560cb445d80430aee19342de82210262049427d858d01ea16a4372866705ba150c23f868701c51b961b986e505e216ac0c086e7157e1b44565482990560e1a227c325040e02dc11281a1064a21ac0b18155014216fc2e385cf006618e42b085ab0b5a)) (q (ReplayFast.packedGroup 6 0xaa088c021175d02d601080b4821300843a840ff8f320fd207ac1e50a79038e2fa83e4819f035402b80ce81bf1dd486440bf87060e14552406b89c201ac05f40c183062b7a05ec24304e5020e1688f850cf2385a03fc191030a2b32035c4e1010501762af872c80b3076c010c36f004244840358371016e0da402e802100b202f4170871d0182037c07186b100fe28fc6258c2d18aa437c08f84ad0cb60c2c621407f82521ac42cd800b061a01fc07a90df0b622cc4038849706e6199407f8c3d184e2fbc417884d23961ebc3b68bbc81ff0c342ac81290b36047c369885710b2415c07f83e10c2a223c0de40ff8b262fa416f814081eb0c3451981c30fd612b430a8593023e464c290908c80ff0c3451e8c4900fe30ac86f86d3037a310438382b081c727645648acb158a415486f86d3157e2b0c30a82b081bf1c7451a8ac118720ec42d990550b3604a408f86d3184606f437687e081831c740608181014e2b245658ac5096a196c2ac811f0da6119443c84450e2102f60358371016e017402c871d0b4a0c244c58b1705c202f45198a35146e27640e188630fd628fc09480df056102f606080a7030203045618abf15962b1435f849f0aae02f2060c181158101ae010912100d502f6369904680d7063405e82e10306008402e806b043601641b880b70e3a03045798ad315e21e1430a82771f350306010805900ba1c741b880b700d60d4c0718305023e16c45988071092e0dcc33280f521be134c32d80c1105a212c451827707821a943c28ad908be2baa07ac9e713b627943c286028183164c422862310ae0302071c71d07620cd413b87e316620dcc0c1830515c62b3c3698785181d01ae02e80590e3a0084184898b038601ac170873d030613bc4f389df13b61b4c42b859707fa0fb442a83570cca261c4ea40df8e0e051a05ec0210d61024e0c08a32812306344ed407f823e312202ec0210fc60172035c18313b9017602c8021012201fc1b4836f00ba41544068d8121be4484298806b097a327c0498c7280d701ac625877f193501ae05e9055023e01ac3bf81b30896310a035d05518aa060c647806a817b30e43bf8c8680bb008402c805d01220dbc03f8a59147e1a1458b8a4d0cde1a1408f81d5133216c46c08855099a14c463b811114c1024e08f8ca70896324a03fc02106a60164048809320aa20346c090df224214c42d8849706d20dc41b780b700fe12f464f8c9318e6329c08f86b680ff415405e807f189631ac64d8c8d0cfa305203fd055017a047c06f865b01c6266403f8855088a310c0c182b30a39038e82a8c2d0eba09dc0c1841f0a39037e62a8c8f035102f661c8c87050e0c1413b841e812701740488a7506d20dbc2d48a3f03061bd44f3409186de017402c802101260da41b880b7012202f482a880d21be448406f84bd01c6313462b8c2f188a047c22540e38f0a0bfa06fc6eb0ef61ddc5648c49186e30ac62081290da6051a05ec02100b20174049836906e202dc0489121017a27a40c18a40817b070c2cc86eb0ef627643f5847d0d6204a408f81bd146502460489055101a437c89080a3017a12f40848afe817b02f43ca8ac501622b2205ec6eb060a077483e857f119215ac57840918b4a29a48908559061a070c405811f0da61bac5858090812700846c081510a6205dc06280211b0214c40a88177015e05e41b9856100b2156c2a285b100ba0d4c0e18369012612f45208a31060e164c08f86d307e61bd451040938386024c3bd8777146a28cc51e8857099a21542118a368127024c23e83868127070c04888c1038502461498a2680d7147457e405d86de0084890818d00ba00843588c2d00e6036402c87831872312c2a683e106e2002408f80a71332073442c8c43108e118c32d846118a9017601091210ab2063402c802100ba30ec626830d10ae047c42c90570d6230bc03984af07c2193c133405d831a0dc402e836900b20084375877700d61ac404884af01262fbc62481811b02428c5628531187a3ea439b844507fa0dcc0578479109a1bd43d7834f1779024e010805906d2063402e877700d60dc43588091095e01cc37585990ab20f8418688570da6047c42c81bd20ae193a048c0090ab2309c5f4830d0da6047c2c982df1772060437a8abe80d71bac2cc85b3076230dc369811f162e308c0de812b02522eec37a8ac080bb06341b480d900b200840358371224202446268d810ac2017461740918dd609147d886f51081017600480a700b901ae02c80210b4a12f45f586eb01ea36040a885310ab605e41d883731186232443485b31129017603983e11a3e03fc7234059804243541b780210fc601ac02e8021036a28cc2ab8a3f025e11f451b859707fa024407181c30fd6047c84f8a3d09461854038866500b2108409d81bd0dda472c50b4091836a28cc52086eb213e28f418887772225017601087e300d602f402e87dd0f0a024c202405d817a01ac3ee806b00ba038c0e184ef017a04bc01081b50126060c4ed89df0e1e165c1fe80912396275205ec05d004216c46c08151017a14c40bc873706e202dc59f831f04ba14aa02ec06b01be01740eac80b0ef61f7202ec371016e0da404984050fce0c3c02e40df80d600840da85b11b02054426b853102f21cdc06f837104ba02dc13b81450f0a1a120a2cf3d1f42) (ReplayFast.packedGroup 6 0x89c128806083173b3c76f82af1ce905a60b488d90326249a0b4c18b086902de4768611131902662e785d30baa172c2e183d280eb094c116806183e2002603a8009013201840c78a1280c30e74030407584620186030809903220d8a030c00917c60262016c21b020100260ef875902d2079c00490b10132061454480b715321bac486890f03ce002403a81d5005a0dbc8c387ef152e0c341df8a8700c22a3c2c881b503a62a32030c099030a02dc54c807503aa0c340f38009230e2a5c486890f06de1fbc375806102d62a341328119096e153c3de910b0b7102de0f380b70011077e04c818f030a079c004802d13a605441ca836103be27fa03ac07503e300240f3c191013105c63758898816f0f3c05b4075845e02dc03a87f302e2274a03ac0b70fe601d4546890d005a0dbc1e7820f1532230454740b7871602da0b8c18f013102de04c80b703e202dc3ac822f02d22a1a05bc3f901320dbc05b8a010312109454440b78eb202640b48185151101d6858807502e202642c7802d016e1f6c4398389048a41ac50087b503cd091604c81f193fe06243da8a8680eb1fcc0b880b709fa08bc1c98075063a0b245ae407593a602642c7802d0fb621dc83b84b70d1210442a385a500ea0f7c1f086bb151d079e0c48a8882e3079c04c858f005a02dc3ed875902d2433c1b788750c4613f404c802d0f3a0e2c1e882c9062a16bc0f882a902e20a920f3c0990b1e00b405b86eb036a0bcc1b783cb0132163c05b86eb06de079c363837311a21ce43aa40b7a30e02da117c185013102de04c87b50785026605b809883bf0efc50041d18042109204cc245152a060c004822f03a22d5401683bf013107461228a95030600241e78ba503a22d541228a95030600240ef8a0d005a01545c590b116c6252c1b79187072e2e8c5d3866d041e2dfa0e8c245152a060c004802d21622d8c09485590dda0e04879834f174e205c83288af03a109160ef8a0d04630b4c0b441df83be036422441df84621fcc0ef423196aa0e2c5b1802d077e2e9c1ce81de845f45545d341f9870a0c0446141e387ce1fba0eac1d5016e2e6a0eac1851526063c0fc81c2837b1a5c34e901a817f3c2c81182491cb501f68c380bf048a02fc133836503c601f41b680bf07a22cd43c983cb037a44fc0ea41e3817e1e8c8b9407d86da078c05f917f07a21e741b283cb04e644fc1b991e70eea2cd40de818500fa105c1df8aa880fb059c0a986eb061a01f4047822f221e1fbc10d910b020e1efc118407d82ce054c03e84970ba209fc117c293045e2a8a118c497046109fe88787ef04361782139c36d017e0f2c1b283d10f261e7489f83730eea2cd40de8553030a2c0457f8abd15562b948538a772239099e3ce9172848b1dd48b9421b81921862107c517041d07b61ec864900ad04ee09d81ed14921d1453541cf8c52073a0f8cc0b0fd20a520f1c36d03e21dd40f1408f8b1e023a0f8c36d017e291c05f846704360db4212836d017e44fc1b680bf0d5207c40f1879306be06f40ea421b831e086a118c6eb0aa21c342b78b3a8437086c05f823119d2119c4f14231848a086c05f86a906da44fc674835f07960f440de89d513ce27944f489d706e627743768551046109161b6879303c5086e1b6821b0f3a078a10dc0bf06da44fc05f8467043605b4852421b817e119c8aa816d017e1aa41b682450436104c1338273161a0d948d283450eaa2c645eb8bb102321b1c1ef854b050609fc283421b8312086a122c21b22aa0db405f818900aa0d941e583d1037a0914601421b86da086c3d181e28437455405f836d07960f440de86a902da086a0dec167234a0d143aa8b71163209541288333085a10ac0de8a4a827712cc09d423382ae0d4209dc13b18de12bc640422f8dda0efc0478ab483e302fc1e541e3817e0f420dec257041102fe1b580bf192a460c0a981bd0f3a1edc1e686df1f9506f605f91830b060dac8f38c95166a08cc164831303c61edc2849155221606f43f741e387160dac1198313017e0b2414381e3230e1dd43c98b3503aa443c8c1815323ce46fc88587ef030a24c448883bf122907560f882b10e662bea0decfc5095502fe1b5842506d607543d08aa70eae1cfc05f87210dba094430986b2817f0dac0ea8aa70f421d5c39c828f07160a741648313045e1b8c15982ff156e2bec57c8925124e2a9437580bf037a41ea17fc2ff031e279a17fc18f13ae27a430d89d4856706040c2836b03aa1e843ab829d05921b8c1178aa70e7e23e447e907b0c4e2cca14ec1d506420e4c22c42938b22163c1d841d583aa0c6411941d5a2aa0e2c11982c906260a1c88a8293053a3d9c0c78afb03aa0ac61df8266853b275c4f4877d077e2752149c18104350a1e1b582739632059c1a2850b20f1086e0c2821b14d908ce1b5816704660d12118c4b10461099e0b78aa517c22f7c5e5877700a9091687a873284371df439889e283e3305c0f8821a846741e452582548463164487d422f8f562f4210dcc19156e0154601420f89aa01f20f8cc190eee306a0dec627069e1acc3d781bc83bb153428241d595f2453457d407580ea0ea20bac05708f605d424a41cd89ca042a0dec8c9117106d625b86150e1905e624e8398828f1ddc2bf414186fe1ff2071c24301c504ee06c8514825f13ec2f8402b83e2)))) (q (q (ReplayFast.packedGroup 6 0x8820d4c25500c1068600481f100ef002417080770012068451e8021030610944f241a1801201dc0d08c5503a206a20d0c021034210940519055004215d44948ac9061e07e4578825315920e2c8858ab9064a1efc32083551f9107e6375830f02222b8482a894515ad0686051811120aa07440d08ad715922b8457f830f2351068689081d115e101de117800983420dbc2128af70012432c0d04009801232040d087750f3a1b3a00dcbdb04d900260d0807d00120dbc1528c1706b2037c03b87b51eea2bdc65183850296006c3ce8ca103f23ddc1148e3480ef06841b7807d00120a9460b835901be0dcc864879d0f26328465188c3118e208c1548077041a0cdc0a587b515ed01de1b7807d00ed0aa61b7807d0f950a9685881a1989e1b2c0d08074853b460c03041a183420a9414e428d86fa43c20d0c1a1054a109457b41a1834205bc60b828b189e0dd417a8353054a2bdc0a8812b051a328c377903d103220444118331041a06345358c8f022a058c08c82c5034a3b0a146cc4f02de068460b837504460bd41528af709820eac650831f051a0ef4605832b082906861528af7189e0e8487081a0854b060c627429d8dea2bda0d0c18d14d502f616c80bd034108b6111816b234a21c209bc13706de01f411c8008826f0dbc11641098556061c1248108824f04dc09341e38ca608c20e7c1cf020a131434340138026078a054c0130151033600980cc80d7004c035429b80260b6a14bc0130f510a560098572842f004c10b42938026115207fc01301fd0a3e009877083c3004c0f0406580260192143c013195509fe0098b3284f7004c2f342738026441a133c0130cb104c6009813084cb004c317425380261fba099c01302650946009839e849f004c83d424780261be2122c013209508c600985d6804b004c012422f804227c2116c07d0eb502fe05f9126844b0b046148c3f0946313a10dc34b04d9083e05c86fa840b14ac0f9822b046e07fa0f7c1ef0b6e026427f85ba83df08ac11b841c81c707bc0f982a101c63a0a0f9c5fd1bd907be2c3822b046e0a8470141ed83da14aa0dcc1b903de3eb41578fea83df06e415d82a11f8107b60f482a31f3e39541148f5483d33d8470f82291e81079e07981d9883607620e9c5871d0906e675b8e9905463a8a0d0cefd05b208ec7c041878c8a3d8411d8e1e82f743ac8d34175a28632ea05fc0bf04923e7c11d80be82d3160c0b141658c8605862408cb28287331c2938cb0826f08ec1248f9f055a3d82093c0bf0d7a0ab4084c23d1c0502fe72a823d1c2902de0f78523088210bc71882ad1b8d02ae78682431bb102667988df481173c4c7c4803b1f29022613e825d13f20fc2043c0130dbe157c02b8541026a2c3c0b0872d063618a45ba4075966a018202bc1a1033a008e03a8371044a018200fc0211025006e06f8ff08027170c009805700fa425400d80230156007c67a836f00ef08b4004405780ae022403b914e80af022403b80ab010e015c8b487b512d626741df895b026a140c17d408980ee02ac043808922d202dc4e3897703e62632044c0770112249c8ba898c811301dc044808708da022c58340778156022403b8057032202644bb82b508da02dc4bc897112ca245204cc089061e15640c8808700ae0f740c68183013245a45df8739016e23f44e38661048e0de44d0827b138502de03b83d90ab607a48bd409980ee015c493885111b1022603b81e707b202244e2855b22f6022c4cb81e9053502260f380890322265a044c1e7011245544e7408983ce02ac4bd809912ce1fcc0444099810e0efa044d1751259021e113808703ce172c2ea85d30b86173c04c82971392015c00983dd07b6006c4cb820f060a0fbc26481370dfe2414044831f0edd02663ba8098810f1dd40438099a24201da045d11500ed021e0f385cf0ba617542e585c3052e021c04c89c30ef245544e5408780ae0f742e984f70baa0f6c2e18143041e1cf41f7867102ca05d4045407780ee042405f8087030223b2043c18300ef0424055808700ee02dc0f3892d1232248c48a8205126104261b7801300fa00242e19095047102fe00985c3017e01f41b7917f059206e40e940bf83da021c05b8493024d021e59a801b004602ac00f801319ea01840a88bbf016e174c2e1816702c646943a5821905323b0c33482ad017d01de0848077016e45a404381ed024f05ec09340878e7a015c2cf84f707ba16348b4810900ee004c00d8169010e29720bdc17b01460c0a0bdc1e7030a24b2093c1e7138a049c493410983ce1404084407783ce01da05bc1870eea015c8518143041e45a40c38143041e015c0bd8169016d083e0f387a6828702ac0098023003e170c00d807d06de33d484a8142830f1dd40f38187041e26ac10d8099044f0dbc06f421b849e015a107c5cb0baa174c2e185cf052e07c63ba81f0830f1dd42e785d30baa172c2e18187052e07c601090c8830f07c43ba8057138626f422e89a307c2170c2e581e70c7227243ba805707b2004c00d90df120202240398d750e16061c6af8bd1031a26520f8c77503ce173c2e985d50b96170c2d28297013227243bc88311395079e0f380ab06e2004c011801f0b86006c030909519ea0892045c833011623620f3c3d9208a22ac0b541df8042059a0eac37100c1074e11c8060836b) (q (ReplayFast.packedGroup 6 0x152c09689070cc61e5c46b86b10b62166c1ab88ef092e20f4175412d91f60b3c48191150386152c09b88ff0dda13c41eb85990eee06b446b812d00aa217c47988af0b5604f447741ad859e240c09b88ff0eee44540e1854b09e20f5c1b0844711c506a607681d880fb08b403e41378f5600841e886a7059204da033c4b900960044033419d8f321d5c3a986dd0dae1d04149827e82e31dec0b8419b8eee1a3a0b7c4990615055e199830282730cf410640f1848a1632077c25d053503ae077877b0f3e20343d280ea81df06343cf880d0cde060c3cf86310f4a20340e889dd1182279a075c1d10fcd038611c81a881b7015c19682968093036c003804901c23482072c1af0351038e103831f0415036e06d80f0809303bc0728006808f011c02482b3007e09f48eb404781c604e4159800f038a0124179809703ae09f40ce80ff02ae0dbc02381f704b603ac17b83050af1011e02482f302720acc04b803f008d055e09c804905e60acc01f809704ae011e02382088273012409c836f08fd04e6159800f038a0bcc04b82e904ae04e2071c04904fa17cc071824d067608ca09cc2b3001e0714179836f06d207c487b830105da11fa023c74d0566003c1a381c50092025c13e85f3033a1b5c07f826503c61954023836f02720bdc0b7839b06c504e60ab82430d3a04e20abc2f305220e643468ce08273388c1508dbc8237169c3fd88650ff21f1c2fc804f0bbe106c01d861d110601e2045cf131f2a022c05381d8822f20dc1d2410d99b61eca07ece010456395a07bc52f0e2d03d612a858c81df039407b404980920d62055c22b015602646fc80391a1501261b7804901de045c2c585830b0a025c0a881570e9a03d405082a521ee1acc180831303fa14bc17691a30a2204747e640f58e9a054402480ef05661624023803f012e00842f9819d034a1b1c29581db03ea07f419b81010ad21acc88d8665091619ec33982690db603d43e980fd03061e1c3bd8afa81fb008464b8353115a029207ac1570e9a05442c58583023638fc05183b50f922b0455f82811589029621d8c4680930acc1b7815101de00fc3c58097004209f4024852b0142171c87b81ad20ba09641ce4049856609f405280490b12011c1b7809702a200fc01081db02020dec88b40a585661624023836f063e0b3404b81fd03ea054408b803f004e1e2c010827d21ee02843a681db01b20d8c0e981e90336043405280fd1a3239046f18e4d01ea395a07ec2291e623d3c7ab8f0f01ea3512052c09703ae0acc01f878b068a35447c48f131f2a013c3f885df08360292077c2b30b12011c01f8011001a025c0ce8391073e07d418c83170e321c7c391815101de0e840ab80fd087e04741b18f8081df054401086b30d72160c2c2813903b6150c1c6833701dd0e86159803f004e1e2c0ce815102ae03f421f811d0cce0d8c8008d711ff23fec78e80f58d3e03d21cfc2b3007e025c010852b041209641b78151073b04040ed4391804218cc31b836f02a20e440ed439986de0e642c68151073a0a841b18f60873b0dbc1b18e90873333141508cd483c717fc0f143458f16382c70885e5056600fc686827d1b56009c04b874d1c2e0e640fe81f51c1e376c20d8699068a222441b8b26873309f46d58e050542380c1b4824c872b1b1c0ff82bb062a36aa199c1fb06650e4e0c78c50868f0d1c16040fd84a20eb2075c0eb01fa3dbc7b082a11d2103f607e839305423a4c3458e8e87273db43458f7081fb3d8c3458f5e81d703ac348869b1d663ef41508fe481d73fa407582a11d621a5475a40eb9f761a547df40e78d221a6c7a840e181d6038468640db81ce036a078c85b01fa03c20c5c18b07263a1c1568e9487270aac323438d8b3e1212136c2d705aa09b21c3c33b07590ade15b8e791e020aec77742b7856e3abc15c8e9e856f0adc1618fde870300b40ed437f807a456c861437b871a13b21bac18915810dce0108a7f03062ca2112c021044a060c1b9800915ae1284574437380420dd41b984a315a90dd625b84a715a10dce0108ae7030630fa1b8c02115be060c61a436d8042278c0c18a3a86d746840e18ac50312311a17fc33f05fd0d8e010836303060daa1b1c36303222bdc32d8ade86d70d9432d8367830a00221b2c18518690d8e560865b15910d7e0c88aee82373e84671824b02363cf21acc27d02c50d460c88ab684df072c137434d8f1611c21a5c32d02c508ce3a1836904650d162ed85f903ca187206dc0e510b6036c706415d82ba0e8485b4211842211c2147c5b71f3e08dc70a41c9851e0722082c03f020903d62ef841b01e90d067118dbd055e396a111c24502cd006e111801a80c327f4030433d844615c2044c2230111086e111821a80fb01f40304337844618d219ac36700c10cce11183408657088c20c432184460d3218ec22310f50c5611185768627088c1a543038446181a180c2230a190bfe111833c8497088c12542fb84460fa216dc22307d50b661118b3885a7088c84840978446025a160c22313f10ad611188708567088c3d842b1844646ea154c22323590a961118f488523088c74b427d84461f6210cc22304310956111827c849b088c148422f84460caa110c223205506be0d78060843b088c84a40a184460282106c24d00c107e610e80608097088c02541f18446) (ReplayFast.packedGroup 6 0x11c3c58e5b03ca078c723821d0b8217bc1948e511c460a8c719833303ea347c01c8de882ff090c11f82291fea3d5c02390230352010c592817e8353090c11f8ff50f16403c023902304523d5c10e84b90b8217bc194901f1f860a8c7f6833303ea363c0d48f2683c7010c0f141e589720b640f1cb250681078616a8348830f061c82484030c8a090c15091a6830f08ec11e8e2d053e061a0eec645055e07268d382431cf506ce0d982bb05423d920d9ce9505463a1a0b7c52b03da07fc11585ed03e505960b28e21054238c20b2c2bb055e38620aece1b1bba00e4687402b8f16385472a8e211b7639141508e31066634740338e4f0072379c12d82591cb200ac6d14031814e06e40eb81fd03ea0594018815d1b1a4074792811b201905967588eab1a5a079c740415d80620abc7db8fbb1e2e046c6ad40a79f3e3a441578f6080cf07f416940358452090c01a4037883617e4053861e806b3d5401b8e850432170416c80350a560a8c7a08369022500d63c58f4b066600d46a240378f163d2c15d82af1e863d041998d45006a0b4c0338f4f059a0b5c01b8f0f106a17e40f283b9226900d601a81d703fa07d47a7811b1e1d03a6004836703222b22044c2510e7a022202cc0570e961d341b7805904a2022619c831e80b301640ea827d06de1d3401080890136020a044c0e903aa09f41b7815f06d21d2c36f8317065a008c05e82550b4602241e4864281d3016402b80e881ff29e429b40e983aa09f41b783690e9a1d2c01080830046095404781a70f1209443b2408f8286059202cc36f01d2023c02c80ff0dbe0c9207fc0e903aa09f4011874d0c2e03fc08088bb06fd03fe07481d504fa008c1b7874d04c2178c35940bd823a0eb405e40e983aa09f4011836900ae03fc07490f7065a07c2074c05701fe0dbc3a680210dc61b6c091812104fe0c7c0f082010701014608080dd00a2060c0ae408f8dea0c6a039c13105e1007e1b28ac08033015c36c86e10392103411840058d12026c0b78019003e316461c8111000a0744074401f80321a2404d816f0efe143c088807280331a2404d816f003e0062039c18d0d09007e3bf81d10fd90066344809b02de1dd462c91210d62312c0d98019011e437c3a38c4280331dd48908c4b07c23604298845300421ac44f685b10d1203640c0807309ce2b2c00f80190e6e046424387f70d2635e20b7c16f0d121c0c04d80210eea431c14e416f8d121c0c04d87850eee077425e865b03a22b348d886890e06026c01087850eee1dd482a90df224205ac0d98c45189a04640b741dd8e061e14344809b0eee074408891b282b709e413b80cf82b607742d281e913b2033c0f141dd83d2076a047c1f7147e023c2d281d103b907de51f808f019e07444ec41e385c2218a067c15b148218c42d58a3d14660b8451f86eb0aaa033c30a886908fa1c52067c59d02b629044648311050628dc511844d0d5614a48b5408f8e0628ec1dd80cf1482078c50b86ed011e070c0fb812311d205620fbcb0903b5078e06781e283d3014421241e3829a29020f0c15103c105060a0913b105507760ad8862835b060c56d415b800a2902065c15b019605da0d5c20f0495025e04b82d916dd05fe7e182af1d7105c631d8db680a30144520415d80a227a2053c41b1112222c41b87c7050a029c014414f8bbe17742ed900c819f033c0ed414d836e076a067c42500a30da40678051029a0dbc0c88a16829b053400283be829b01440c8836f144504b65418170819f1bd41b78051019e06444ec40cf830a0146010800506d228ac1b7836d0dea0efc50d40058eb204b43ba822702ba1f3c21880510f0223dc47c80cf14360df40a680df06da07541b482a705ea28ac0778005038503be36f87b90e9e048c090829501de04ca002c73b0dde1534095817f000905360a68355145505361ad8334819f089c028878101be0db40a883e306d90146113815d147623a43ac87cf0eea014436f87b9208a1d3c02281850b1627640438121019e05da028c22711d21d640ae84310f9e1dd4028814d076618ac312824f0e9d05360a682270386057451d858f0aa61dd4363814f1fc2075451181ab0dea285a0d5c11f0745053e113815d03b50536113815d0fad014611381c3023e057451d858f0aa61d643e780510d8e077442e881501be0bcc1a981d506d20b1c1658a230516069c50b831713dd01463ba822702ba070c17980df06a628ec2c7855311ce04b4397874f03aa288c39c858b030a276400283e3142d001608f84ef0b321bbc1c1828b02560b7c1a788390daa1b3440c881f0f5e05340a788111046001440188c9058a0cc481c87670356192c02885fb1189057617085a50eb206b40ae81a0835b089c3bf8777147d0576075822703a227640948a3f0dd62c5c5198599061a1c140e187eb100104b60ae8185025905760ae88eb032204b20cec1d5033905763da88d6825b23ec09682e1120504b647d812d11d6078c483877b0b3206b446f86ed05fa008427883d702561564223884911c60edc14682890306057446b41e391f6076601081af8f2221fa0d6c12d11d6060c37a88d6825b23ec1ea84f107ae04b446f82cf0fe6240c46b81370b3623fc3d190cd072e1ac424b8559120e23bc09486eb0c2a435a096c8fb07aa13c41eb82cf120604dc47f91150386))) (q (q (ReplayFast.packedGroup 6 0x40408582210086057c0108a8100061ca42418451220a159c0908036809b0814295816f0546090c147403780ae00b2014c0290456039a014c28f0052383c3458e1280531e2c11b8f3100523cd2017c0330b0a058c0268142805700cc018836f0e921d34000802b009e00bc6598143011e126a017c0010e9a1d241b78031006600ac01782210142010c1b480f2805f00043a6874906de00c4019802b05b21e2c0278037045602646fc802f01aa05ba017c1d7066607d46858dd901f200ba01bc03100021d343a4836f006600ac16c81d70f16013c7078e0b00f20ccc0fa8d0d006e376a03cce1512260da41ca404f80021d343a4836f006200cc0158243046e013c3c582d90432176403c828f1e6a0264014891305460354794402983ae0ccc0fa8d411e1a03b4014407984420284021878b048600841b48255056211c4086809d08b6022c1b88c6d03260dd2027c0010e9a1d241b78031006600ac0a1849b1992023a015c02b0486013c0a1849b199203d40c5404f84861e2c289804f009605fc199808100f204fc6aa4081848600847458d2708b603b40b1821102a231b203cc2af1eba351c27f8734809f1e2c11b824303de0a3c74181c3057603b429583331a8100ae010803b0f16144c01581ef16120daa015c369004f012c07e83330f160bec0b181d703ea00ac0aa82b1004e013c1578db51b4e36c408d8d06809f057470e404b867e04e201dcdd51966050c24d8da5055e03d46e240338e9a00cc0d2812680670da4018823d04921d2405c80330c4232e42e6824a806700c40d2849a806300c40118369006600c43a4803b0c4202e42e6824b198608ec66f403b8e9a340401d808f19fe0ab467240338062333c6668033011e008a019c36900621d3401d816300660284011403b8076012c7e082ab1d6d012e16182ad1d3100ee7838e7b055e3b9a017c04f083600bc03c8bb30f8500c602587490e9a000401d80310102395471682bb054636dc70f80d586d20c52040c05701aa020410e85c106d209cc310816303da03ce12a82b100060c0419640d5841204041b482590a5607b401a8315051e0aec0e9409f9bc6390468c8037805e046a014c41b006e00a436981170f8900c63a6878b01e600ec06c804b03f607d4080814f03ae0dbc1b480c500620b3418f87030f1a04741d68f1d1ae23fe401b8e3c8063075c3c58171013e00d409c809d0062010c158409f9bc639040ac8d1880770dbc01081db00762c240218057013e0c0406a832d050d03563a68b090076054404582190b820da43108fa904ba07b204fc2190b820da431085a30e9a14a404781ec8117010c045403b9612010c0a8803b0117036c0bb8531060100ee3a6836f00962c243a485a30f1605440fd804d011e16340fa822101e6075c000809f00760c7c381878d01aa1144229814d1f1238440458d50829b1e2c01a815b1c82100468c403b8e92163404f81f503f6075c3c5836f0e9a000401082cd062e05343d68161090611442298171006a378c720803b1a3105c67c48e111aa23c4c076815882c311cc24486b482b300bc20d804f032a071a079c74d0002012c726816102b203cc7ca41618002393467c8cfb0e9a3e54047803482b339343c59007203a144c75882bb09fe0abc7f181c31f7607ec7ca8101006a02740e2404b86d2012c2e082d90e9a0bec3108171006a029a08ac3511559044e1af8ac4820b0dcc0c2819114f503d619f82550355035e27a848c800300040ea40418042053418f4001800201040338047063a061a020c74d004601040008127017e07740c5408f82be1d241b480f4808300043a681270e920da400dc255011d003605c80bf001a044c3628643011e0ae40ba400d81ae100c15d81c91ce900061b783690002075439e85a10172010400081d50f1e00343a680230bde06ec033821d06260c74169822f002205f414c85c920ba006c2db828f0456359200dc1d50a56006c00681b300021e3c15d910506c6074a07fc5b7051e00d42da401b81b2006a020c2ff054a210a00dc00100ae00841b4814d0fa2056200bc9fb039900363c6800186d2005c00d80010e361c940dc802103aa1e6401185ef0376087418982d3002218a431b81db05321734006821b0c0a09aa006c01105321734010822f03b6003418a80b9022a0104082826f039e0e3427240418192103c0b482e6800300843d681d50d5a008c000821a8037005c0dc80210e4e1eb40ea86ad00ce09b408e83870469005e0ea80170066028200bc1d5002e01040dc813904aa1d243a680b90042163400d81a9017e058404782b9034e05d40f080fe802f005400b8b1d03e101062e385c90f7607c200dc7490172075412a858d0b3e14e4001832b05fe1d3409c81b90042006c0f187ad228e089431e82030082023c0ba82b9017d0106010865f056e010430641e38a7214ec0ea86af0f3218fc0e586e903c9058605f816101af0b0c0bd401b8b3e075419582ff0e9a04e40dc81e30d5a1e6431f81cb03ce078400d8271043e035a0f3c5390a76079600082ee83c7167c0109147044a13ac6758ccb057233da0dcc5a302a206e419f80b903aa1d2407a41b98046075418e8b0883670c1423e41a98c6e2c7a08ac2e50229061e0dc80fd048605fe0d9865c82cb061c22b40fd82ca0e3a01cc2d102fe03f472b82411c76) (ReplayFast.packedGroup 6 0x21c03c855b20e207041708017149a00e418381470106018401d806b01a20a5a043c191002d020e00b80910067060c00b4023831a005e014801700362afa00bc02302da005a011c2e10052020c61181d1157e30b400587750302360489085b1146614bc2718c2b010e01c4449825f0066008a043c0290106308c0e88abf185a001400540838052074455f81110125020600d8ad880fb064403cc07900362b5203cc029030630a2035c1d109d5019e0148c2500ce063452240678052019c6318c2502220b841848c5b18ce31944b281d115a1019e0148191184901260248067012e0042033c0570339012602b80670cee19cc02440678c661aca00bc029002e30a2018c02903b50006000803080bb0004072405980020ad2029c001237d004e000801280a300041e3404f80022502026c0010151012e00090788093000410b40478002014a021c001037d01060008b18807f0004712403b8002094a01cc001221d00a60008028806f162c01ac00102cd00be0008262804f04dc00081d1035e033c07583ae804300040da401d8002088a00dc0010849005e0c28abe802b00043aa401180020382007c00101bd00360008756800f00043af400382d60006010800100ae007401d801500360dbc04d81d5008e1d3c39f8741000609941694003800e046400a8021003a006c1b7803b03aa011c000874f0e7e0da404d800d0766000c26f8010800f0754006800f0bd60054010801d00360dbc01d81d5008e00043a7809b02ae1e2c18e851b0a5a40b46478215027613b421880fb000d003e00a8021003a006c1b7803b03aa011c000874f0136055c3c58027063a14b481681db042a03a400b800e804f075400685ea8037075439e803b008e00043a7401583aa00bc013836f003600d40208014806b00ec023801b00ce0dbc013803502a20004359851b04d205da01ac001006e00e2017c0270076006c1998d58804f000401d801b00ce00341b7804706661e2c34480350e9e2dbc1b4873d05b2075c0fa8317075a0474013802e806b0034000803b00360dbc01081db008e00fc199801d00ae15a4369874f16de1cf4021802d024200d201fc5b7051e08a42da4035807e0292013c03b008e1e2c00680350156027c726401b8076011c006802701aa006a013c027007500fe0c1801d00422bbc3c08af480770034011401d803a075201ccfa9026a0c7a01bc51b1f51005600a801d801a000401c8144802b00843e7818d00421f3c00a830d072500560ea815107c6003418f852a801b00340ea400f89ba1a7c0de400d801a011c00781a3009609543a580150c86016423a40158de2050c124823d196d003e006804706de015c00080150b42003c0448164802b00047f0800d008e00040b4800f002a0b6c0a1816501060dbc01082550e9616341528151017a007404d86b3064a080409f8d3105f234e200ec00100421c8418b86b3020a00dc0744015821205ea007c00d067e0fdc3a58255025d0036000836f06d2095402b80210e9e17a439e82c106420054007801d013a012401f8083001a02fc0938645055e0b6c027805100ba076c035804d007615a43848dcf1e06090c76c405d80ae000409983e301de31c2028c0570002008402880dd020203bc3e7404f8332036c028403f80920dbc1b480010e9e0b0404e800f06420bec01f821d0c5a1acc12f825b009e0174000874f0e7a17a41ff8301011603dc18f847f023a0f1471384f880bb0da4000874f058217a41a5404f80021e2c2f49045069501261b7836900021d3c160809d003a003c190873d04aa015c010804f007e08742f7805d0136055c016804880bb1e2c00080391c2e3e841488e6f1f363e3c19980951aad01263c580010042055c29682bd042a01242478a5f08620d72027c0010e9e1cf40108083001a02fc093809b0c8a0abc16d832d009a076c04380ca809b45f400e800f002a00043a7873d00ae041c016842d0f9a00ec18b805d017a1504065404b80023f82006c00d016d00fe12a834c80770804046403784ea1372019c0210ebe00c615f816a805300a48644011800212e41548011068500be7c08e091efe02b4797402b8db61b8c118402980020384000807c804f011c0c3804b008e14ac01385ea800300040ea4027857603fa001c5eb0006029c01a863a800717ac01382370456000a013c5b7055e07ca00dc04d03d9000e7018e15055e36aa000c74d00621d24019802f00060dbc0b4801b0f1600040f782110a2600ac58480210eea0d8c08987990df900063a68031000600041b783690e9200cc01781690036009c121816302aa0ac401f802b032e1e2c17d820903ae08442898b0901b200843ba83630f3215a418f80a3059a044c3698f991e2a3e340ac8d548037126c01d80f50486062a001c369006600c43a480030036126a001c36902be00c43a4874d062a010c001833301e60132001c04306d200ac0808029018a000a014c09d0561000e3a4836f006200ac1b4831505b2042c10c85d90b7a0884021878b02be00bc3a68001004201340018301024a22ec087804f06c603a401b886f08e200a43c68581209d013e344908f09b6134420790d1009e08ac1218cb4809f14e465f8cb9015a334201bc0010e9a00c4026836f063e07d4010832f01d21eb417887690051000e3a6803106d20c5402687490056)) (q (ReplayFast.packedGroup 6 0x156c0e0800d000e0074030803100d2156c02c80c50031007602b8003024600d40a980cd00b601a2004c01f0eb2001400e8009033e013402480d300d9016e020805700a60034822801b0052000c08c826701721d6400281c122f6016c36386e7030201e405580a701d2036405880908083015c029800304ce010403d80968083014c02b80030106099a00fc01b003e010403181d9013d018e0208063019e0b8404d8029003601bc04e406380c60744020809880c7018c020c01b0322060c061804105c2031a020c1830322030c187818d019e00a40ec80cb0082039e39d80e681b7009403440a580ee004a012c1df0006025c0aa8153004902660c7809880c7060404e40078c1245ec00380c0802f036c00b402b818200ac304404186f2018c0654007808202940034089800e01040444061800e010403040498092001a00fc041003d0016002800681db12fc003406f80de001a075c179000d03a636880068153010405440e78336001a031c04100c502ee05d800681cb06c400340e38a92001a070c323000d037e09e8006816702cc00340dd8206001a06cc66b000d032e0208ae4813f010404f409d80820272063c04115c5030e0208ade8137010404d409980820262042c49d000d017e2588006803b12d4003400980be001e00e8009010a001c00d80b9831e02d2042c18d000d007601b8084800f004402b80070172020c00e40b9812e001c02b807b0039009e0138096816b01d402ac041001e026402a8038815b060403a4031817200c2053c3270195029634480e481131a2454e40618d120362024c68900c100260248008810b02d40044081864e02b2032c327014d018e19380a480530e2c014405f8d12020200cc4f500be00640318601048e019432b4045808a000a030c0e300830104006c003001a142c022c0450001009e04280268027031c06d80128053018401481910185018617080610112064403080c30113076401440878302037a030c0610052039c061406181ce022406e8009000a021c0e88060810f06042d2801b00c2013c02a80e1010d03760e8879f00c2060406e40e7801e039a06ec0dd0b61039e0c8802901ce063400d84430006013c0708119019e006c0758009061e1bac0c187ff156221a40598311156a2acc06f81c081cf006c0c18abc8187006c0c280608107030c03440738dfe0e9c13d81cb0d8201ca014c01b0052020a012c03d00f60092070c0e108dd002600d800881b303642fb40e581b21f52071c0d909d1009e085802681b7036c0134085810a009a070c4d9004d037e267802681bb138c01340c98192009a03dc07b004d030e06180268047163c01140138872004a06dc4cb0025021604280128183157400940b98812004a03bc565002500260048077017206140d040b983b202e203bc0d9018101b62058682801301dc004819100d901de0ec800f00da06340c8807681ab1b1c00a40cf8026415401340cb80c2156439d81ea818b07e4010400d801a469400a405980b20042060c027103a06040364059800600dc02c40b78fca0e243b187610cca149428f817309222182058c4c7002501263cc80488053060c0144031887a004a00fc01f0061025e00180350b160044525801480d3040406e80268063030404c401f8b4a064400f40278716006c01881d9004e006c01840278162060c05880cf0196009c00d89d4804f006c06a80b105c2025c18785590b4a009c0d08005016e23544eb80c520fa1cec46588cf03362cec413872b00260f048cb85ab0d2a1a844ef86f321ca04b405781c300d200ea06ac0b100360d544eb40d1a32e004a065c0b10196033e00d83ae8197006c09582e1012e169401381a1000a43cc4eb40c7880e004a062c0b10f0a27444f483fb13ad02fe67e8012817b15840094097817a025c0e889e6812f060c04b40bd80364292014c029022902e601480e8803f00a400f40b780520502058c029019d0016014800480ff00a403f40ad805210da055c029089d02a601482dc814f00a430740a580520dda005c0290015028e0148916814300a44c4409f805230ea04ec0291581026e0148c38813300a461a4097805228fa04ac0291885024e0148c44812300a4561408f805230fa046c029188d022e0148c4a811300a45fa408780522faa041c02917e1020601487ac80fb00a42b4407980522b2a03ac029158d01b60148ac880d700a454f406780522b12030c0291559011e0148acc807300a462840338052314a016c029063d008e2a38d36802f2ddc009c013006600b41c58aae802700a419380390026008c00b808700f2084c18f806d06aa011a01cc01700fa008c01981d11541004e00b8013035a00b604381d100f1008e00980230066006c56d4023a396021c03c40138052005c01180d90eb2021c03c830903421dfc170838b005a25b45ff80a3155e031c009806701622fea016c029010e01e4011801701b21d6418481a10efe0b8401c86eb014641f4464886900c2246c18791cd028e182c3df829d02a609cc016800701c5018601c808700f2008c06c87590612068400b8075060e051a01cc08700f20b8401980808047021c03c82e10072008c52640398716005c03080390ab2005c011812d038500e604380790eb2005c2ad9071007206340d040398716005c01c8061831a289201cc02300ae) (ReplayFast.packedGroup 5 0x6c0078007001a00140678003023200a4000801d00460764004892f15ea00ec0128082801300240734001801a0764006800505c22c0400682e10052002c00880af15d6007c4278000801b006c00380290032003457d800500262b9c00088cb104e00ac00f4013800a0046064800a801b025c014801100260032008c0590b421cf40178011002a17cc06b802120b6017402b8073005900360068017004d00ae057800b806a160c2c2804f006e000c02b8097001601a2012c0570049007e072801e800303840004027807e007a011c0b3003d0076187800080330644000401786aa0002009c305000100261bc8000800f060c0004005831a0006000802f0009000600282e1000200cc000801b00fd00160018009000e167c04b8005009e00dc01a858500ae062400580c900d1002e03d803d01e10016004816d000e000405a84f300090026004801b00f1002600f8009001e001c000801b016a011c2c8805f0b2a1cf443b88690ba2019c351806b0ee6037c36380c1001a1822004c0010b4a076400d8004800f001c0e880070b4a00040028b310ed6129403880bd04d2018402b80da800b001405440078002006c05a8007030a011a003c01b00fa006c05a80070032007c00d80b500be003c2c8859510ee21a439e80d50ee5001e003818500a9001e0008007012606dc0484007803e003c042801b00ea01e40c78007011200340518001008e0b8c33f86810ba200ac0334007803e021400780750b2216544398c770002011c22283a7004e038c04b4001803e1d642cc800700020014004801b006a00a4001801302921cec08c84ef0b2603b40058079012a0e14068899910aa021c05b400b803e1d640008005000e002400d80130b2613bc01a814900521cec076800b0dd6024406e80d08027007c045800b00cd002600f8759000200140038009007223040464009803e1d64000800500be001c64b911f10ea188c00d80350006012c0c281190d8e10cc0334001803e001c02982e1001e006c014873b003a010c0008081070a019437b80750a9a047c02f911f00462dac43983df00ee03ac04880bf0262000c01e8009002500061708017000e023400d802900ea047c09480030002011401e8009003e003c05d808f006221544cc80a48063052c3f28173015e01a200bc01f05c2006c00380290e76003c02f8553223e06144398067023e0e240758b6b0ec60244332804f0012005a00ec0a1030a028a00cc18500d500260c780ac800f010400382e1031e060400d8074800f016c020805700a600d401b804f0006160c02882670012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27815 : (runProg 6 (evenMask 217) (s27815,get4 s27815 0) p27815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h118 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7814 u118 118),(R u1 Z3 1)⟩,⟨Z1035,Z4802,Z1035,Z1035⟩,⟨(R u43 Z1793 43),Z5725,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),(R Z6970 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3767,Z179,Z179⟩,⟨(R Z1223 u23 23),Z5204,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2025,Z5828,Z2025,Z2025⟩,⟨(R u87 Z2831 87),(R Z7211 u118 118),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4036,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1422,Z5311,Z1422,Z1422⟩,⟨Z2176,(R Z6696 u118 118),Z2176,Z2176⟩,⟨Z3047,Z7477,Z3047,Z3047⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4560,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1584,Z5477,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3274,(R (R Z7663 u88 88) u118 118),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7847,(R u65 Z31 65)⟩,⟨Z1093,Z4848,Z1093,Z1093⟩,⟨Z1862,Z5751,Z1862,Z1862⟩,⟨Z2653,(R Z6990 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1310 26),Z5249,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,Z5863,Z2054,Z2054⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z492 78),Z4228,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5368,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2222 43),(R Z6736 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3093,(R Z7553 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1612 87),Z5498,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6898 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3305 126),(R (R Z7684 u88 88) u118 118),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z4867,Z1110,Z1110⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨Z2679,(R (R Z7018 u70 70) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨(R u26 Z1326 26),Z5269,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2076,(R (R Z6086 u70 70) u118 118),Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R Z7411 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4330,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1498,Z5408,Z1498,Z1498⟩,⟨(R u107 Z2240 107),(R Z6806 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7584 u118 118),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4694,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1647,Z5668,Z1647,Z1647⟩,⟨(R u113 Z2508 113),(R Z6933 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7728 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),Z4886,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1965,Z5792,Z1965,Z1965⟩,⟨Z2757,(R Z7095 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z357,Z4004,Z357,Z357⟩,⟨Z1395,Z5288,Z1395,Z1395⟩,⟨Z2094,(R Z6482 u88 88),Z2094,Z2094⟩,⟨Z2986,(R Z7433 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4496,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),Z5457,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2273 107),Z6842,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3234,(R (R Z7639 u88 88) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z995,Z4778,Z995,Z995⟩,⟨Z1742,Z5701,Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6950 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,Z7758,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7826,(R u1 Z14 1)⟩,⟨(R Z1040 u88 88),Z4806,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1819 107),Z5731,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3794,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1254,Z5211,Z1254,Z1254⟩,⟨Z2038,Z5834,Z2038,Z2038⟩,⟨Z2840,(R Z7228 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4048,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5318,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2197,(R Z6716 u70 70),Z2197,Z2197⟩,⟨Z3063,(R Z7485 u118 118),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z786 16),Z4570,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1596 u23 23),Z5482,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2326 109),Z6877,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3284,(R (R Z7669 u88 88) u118 118),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z4853,Z1098,Z1098⟩,⟨Z1870,Z5756,Z1870,Z1870⟩,⟨Z2663,(R Z6995 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1314 26),Z5255,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2059,Z6006,Z2059,Z2059⟩,⟨Z2865,(R Z7268 u118 118),Z2865,Z2865⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4238,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1467,Z5377,Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z6754,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3097,(R Z7567 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u26 Z898 26),Z4632,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1617,Z5503,Z1617,Z1617⟩,⟨Z2478,(R Z6904 u70 70),Z2478,Z2478⟩,⟨Z3309,Z7691,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3680,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1114,Z4871,Z1114,Z1114⟩,⟨(R u45 Z1899 45),Z5775,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z7023 u70 70) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3883,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1331 26),Z5273,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2081,(R Z6304 u88 88),Z2081,Z2081⟩,⟨Z2949,Z7415,Z2949,Z2949⟩⟩,⟨⟨Z618,Z4349,Z618,Z618⟩,⟨Z1503,Z5414,Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R Z6819 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3188 126),Z7611,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R Z962 u23 23),Z4712,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1664,Z5677,Z1664,Z1664⟩,⟨(R u113 Z2512 113),(R Z6937 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7736,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,⟨(R u87 Z1194 87),Z4893,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1970,Z5803,Z1970,Z1970⟩,⟨Z2793,(R Z7111 u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u16 Z361 16),Z4010,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1407,Z5294,Z1407,Z1407⟩,⟨Z2099,Z6537,Z2099,Z2099⟩,⟨(R u43 Z3002 43),Z7442,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4512,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5464,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u45 Z2297 45),Z6847,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,(R Z7644 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z1001,Z4783,Z1001,Z1001⟩,⟨Z1768,Z5708,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z6958 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z7763 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7834,(R u65 Z21 65)⟩,⟨Z1051,Z4810,Z1051,Z1051⟩,⟨Z1837,Z5738,Z1837,Z1837⟩,⟨Z2639,(R (R (R Z6978 u70 70) u88 88) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R Z193 u76 76),Z3810,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1261 26),Z5215,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2046,Z5843,Z2046,Z2046⟩,⟨Z2844,(R (R Z7234 u88 88) u118 118),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1433 12),Z5322,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2204 u110 110),(R Z6721 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3075,(R Z7507 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4574,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1602,Z5487,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6884 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3293 126),(R (R Z7674 u88 88) u118 118),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z4858,Z1102,Z1102⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨Z2671,(R Z6999 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨(R u26 Z1318 26),Z5260,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2063,(R Z6042 u70 70),Z2063,Z2063⟩,⟨(R Z2887 u118 118),(R Z7283 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1487,Z5382,Z1487,Z1487⟩,⟨(R u107 Z2230 107),(R Z6781 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3101,(R Z7571 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z922,Z4652,Z922,Z922⟩,⟨Z1627,Z5658,Z1627,Z1627⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6910 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3318,Z7696,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u118 118),Z4876,(R (R (R Z1145 u70 70) u88 88) u118 118),(R (R (R Z1145 u70 70) u88 88) u118 118)⟩,⟨Z1939,Z5780,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R Z7030 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z3892,Z344,Z344⟩,⟨Z1383,Z5278,Z1383,Z1383⟩,⟨Z2085,(R Z6404 u88 88),Z2085,Z2085⟩,⟨(R u26 Z2961 26),(R Z7424 u88 88),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4354,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1516,Z5447,Z1516,Z1516⟩,⟨(R u43 Z2248 43),(R (R Z6825 u88 88) u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R Z3207 u110 110) 126),Z7624,(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨Z970,Z4768,Z970,Z970⟩,⟨(R (R Z1677 u80 80) u88 88),Z5686,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z6942 u70 70) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,Z7742,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3756,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4898,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R (R Z1994 u70 70) u110 110) u118 118),Z5813,(R (R (R Z1994 u70 70) u110 110) u118 118),(R (R (R Z1994 u70 70) u110 110) u118 118)⟩,⟨Z2815,(R Z7154 u118 118),Z2815,Z2815⟩⟩,⟨⟨Z366,Z4016,Z366,Z366⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6556 u118 118),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u107 Z3028 107),Z7448,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4524,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5468,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u45 Z2301 45),(R Z6859 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3262,(R Z7649 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z1008,Z4790,Z1008,Z1008⟩,⟨Z1778,Z5712,Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z6962 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z7775,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7841,(R u65 Z26 65)⟩,⟨Z1067,Z4843,Z1067,Z1067⟩,⟨Z1850,Z5744,Z1850,Z1850⟩,⟨Z2647,(R Z6982 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1305 u90 90),Z5219,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨Z2851,(R Z7244 u118 118),Z2851,Z2851⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨Z1457,Z5353,Z1457,Z1457⟩,⟨(R u43 Z2213 43),(R (R Z6727 u70 70) u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3082,Z7520,Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4585,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),Z5493,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6892 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3301 126),(R Z7680 u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z4862,Z1106,Z1106⟩,⟨Z1885,Z5765,Z1885,Z1885⟩,⟨Z2675,(R (R Z7005 u70 70) u118 118),Z2675,Z2675⟩⟩,⟨⟨(R Z323 u23 23),Z3863,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1322 26),Z5264,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2067,(R (R Z6056 u70 70) u88 88),Z2067,Z2067⟩,⟨(R (R Z2892 u88 88) u118 118),(R Z7289 u118 118),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R Z559 u76 76),Z4288,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1492,Z5393,Z1492,Z1492⟩,⟨(R u107 Z2236 107),(R Z6789 u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R Z7575 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z932,Z4672,Z932,Z932⟩,⟨Z1636,Z5663,Z1636,Z1636⟩,⟨(R u49 Z2495 49),(R Z6914 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R Z7719 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),Z4880,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1959,Z5787,Z1959,Z1959⟩,⟨Z2746,(R Z7034 u70 70),Z2746,Z2746⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨Z1391,Z5282,Z1391,Z1391⟩,⟨Z2090,(R Z6466 u88 88),Z2090,Z2090⟩,⟨Z2975,(R Z7429 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z657 109),Z4472,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1524 26),Z5451,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6833,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3211,(R Z7633 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z990,Z4774,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5694,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z6946 u70 70),Z2522,Z2522⟩,⟨Z3432,Z7749,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨Z1217,Z5197,Z1217,Z1217⟩,⟨Z2018,Z5823,Z2018,Z2018⟩,⟨Z2821,Z7196,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z370 16),Z4030,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1417 26),Z5304,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6674 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7457 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z773 u80 80),Z4540,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1576,Z5473,Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z6866,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3270,(R Z7654 u88 88),Z3270,Z3270⟩⟩,⟨⟨Z1024,Z4794,Z1024,Z1024⟩,⟨Z1782,Z5717,Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z6966 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R Z7799 u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7818,(R u1 Z4 1)⟩,⟨(R Z1036 u88 88),Z4803,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z1802 43),Z5727,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,⟨(R Z1224 u23 23),Z5205,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2026,Z5829,Z2026,Z2026⟩,⟨(R u87 Z2832 87),(R Z7215 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4039,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u12 Z1423 12),Z5315,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,⟨Z3052,(R Z7479 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4564,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1585,Z5478,Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6872,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3281,(R Z7665 u88 88),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7851 u118 118),(R u65 Z32 65)⟩,⟨Z1095,Z4849,Z1095,Z1095⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨Z2654,(R Z6991 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1311 26),Z5252,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2055,Z5865,Z2055,Z2055⟩,⟨Z2861,(R Z7253 u118 118),Z2861,Z2861⟩⟩,⟨⟨(R u78 Z503 78),Z4232,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1464 u76 76),Z5372,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2223 43),Z6742,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3094,(R Z7557 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1613 87),Z5499,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6899 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3306 126),(R Z7687 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z4868,Z1111,Z1111⟩,⟨Z1890,Z5771,Z1890,Z1890⟩,⟨Z2680,(R Z7019 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u87 Z332 87),Z3880,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1327 26),Z5270,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2077,(R (R Z6088 u70 70) u118 118),Z2077,Z2077⟩,⟨(R u113 Z2934 113),Z7412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4332,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1499,Z5409,Z1499,Z1499⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7593 u118 118),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z958 u23 23),Z4696,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1652,Z5669,Z1652,Z1652⟩,⟨(R u113 Z2509 113),(R (R Z6934 u70 70) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7729 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1191 87),Z4889,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R Z2760 u62 62),(R Z7103 u118 118),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z358 16),Z4007,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,Z5289,Z1397,Z1397⟩,⟨Z2095,(R Z6490 u88 88),Z2095,Z2095⟩,⟨(R u126 Z2989 126),Z7434,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4498,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),Z5459,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2274 107),Z6843,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3235,(R Z7640 u88 88),Z3235,Z3235⟩⟩,⟨⟨Z996,Z4779,Z996,Z996⟩,⟨Z1754,Z5702,Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z6955 u70 70) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3439,(R Z7759 u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7827 u118 118),(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),Z4807,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z1827 107),Z5732,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R (R Z6975 u70 70) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z190,Z3799,Z190,Z190⟩,⟨(R u26 Z1255 26),Z5212,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2041,Z5836,Z2041,Z2041⟩,⟨Z2841,(R Z7231 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4192,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1428 26),Z5319,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R Z6718 u70 70),Z2201,Z2201⟩,⟨Z3070,Z7488,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z787 16),Z4571,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1597 u23 23),Z5483,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2327 109),(R Z6878 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3290 u62 62),(R Z7670 u88 88),(R Z3290 u62 62),(R Z3290 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,Z4854,Z1099,Z1099⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨Z2665,(R Z6996 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u14 14),Z3831,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1315 26),Z5257,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2060,Z6008,Z2060,Z2060⟩,⟨Z2866,(R Z7274 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4240,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1471,Z5378,Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z6758,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3098,(R Z7568 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u26 Z900 26),Z4636,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u87 Z1618 87),Z5505,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2482 u110 110),(R (R Z6905 u70 70) u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3310,Z7692,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨Z1115,Z4872,Z1115,Z1115⟩,⟨(R u45 Z1904 45),Z5776,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R Z7026 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1333 26),Z5274,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2082,Z6328,Z2082,Z2082⟩,⟨(R u26 Z2950 26),(R Z7419 u118 118),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4350,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,Z5444,Z1509,Z1509⟩,⟨(R u43 Z2245 43),(R Z6821 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3191 126),(R Z7614 u118 118),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u87 Z967 87),Z4720,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5682,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6938 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R Z7737 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R (R u87 Z1195 87) u88 88),Z4894,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R Z1990 u110 110) u118 118),Z5804,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2795,(R Z7112 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z363,Z4011,Z363,Z363⟩,⟨Z1408,Z5295,Z1408,Z1408⟩,⟨Z2100,Z6548,Z2100,Z2100⟩,⟨(R u43 Z3005 43),Z7443,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4516,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1559 78),Z5465,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2298 45),Z6850,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3258,(R Z7646 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z1002,Z4784,Z1002,Z1002⟩,⟨Z1771,Z5709,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R Z7764 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7835,(R u65 Z23 65)⟩,⟨(R Z1063 u23 23),Z4812,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1840,Z5739,Z1840,Z1840⟩,⟨Z2642,(R (R Z6979 u70 70) u88 88),Z2642,Z2642⟩⟩,⟨⟨Z194,Z3811,Z194,Z194⟩,⟨(R Z1301 u90 90),Z5216,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2047,Z5851,Z2047,Z2047⟩,⟨Z2845,(R Z7235 u88 88),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,Z5323,Z1444,Z1444⟩,⟨(R Z2206 u110 110),(R Z6723 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3076,(R (R Z7508 u88 88) u118 118),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z797 16),Z4575,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1603 87),Z5488,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),(R Z6886 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3294 126),(R Z7677 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z4859,Z1103,Z1103⟩,⟨Z1880,Z5762,Z1880,Z1880⟩,⟨Z2672,(R Z7000 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,⟨(R u26 Z1319 26),Z5261,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2064,(R Z6044 u70 70),Z2064,Z2064⟩,⟨(R (R Z2888 u88 88) u118 118),Z7284,(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4256,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1488,Z5383,Z1488,Z1488⟩,⟨(R u107 Z2233 107),Z6783,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3102,(R Z7572 u88 88),Z3102,Z3102⟩⟩,⟨⟨Z925,Z4656,Z925,Z925⟩,⟨Z1630,Z5659,Z1630,Z1630⟩,⟨(R Z2486 u80 80),(R Z6911 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3319,Z7704,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1146 u70 70) u118 118),Z4877,(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1943,Z5782,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z7031 u70 70) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3934,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨Z2086,(R Z6449 u88 88),Z2086,Z2086⟩,⟨(R u26 Z2962 26),(R Z7425 u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4356,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,Z5448,Z1519,Z1519⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6826 u88 88),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u126 (R (R Z3208 u110 110) u118 118) 126),(R Z7627 u118 118),(R u126 (R (R Z3208 u110 110) u118 118) 126),(R u126 (R (R Z3208 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4769,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1678,Z5689,Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z6943 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,Z7743,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3758,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1212,Z4900,Z1212,Z1212⟩,⟨(R (R (R Z1995 u70 70) u110 110) u118 118),Z5815,(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R (R Z1995 u70 70) u110 110) u118 118)⟩,⟨(R u87 Z2817 87),(R Z7159 u118 118),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u16 Z367 16),Z4019,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1413,Z5300,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6568,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3031 107),(R Z7449 u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,Z4528,Z750,Z750⟩,⟨Z1572,Z5469,Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z6863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R Z7650 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z1014,Z4791,Z1014,Z1014⟩,⟨Z1779,Z5713,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z6963 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z7783 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7843 u118 118),(R u65 Z27 65)⟩,⟨(R u87 Z1070 87),Z4844,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨Z2648,(R Z6985 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z3820,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1306,Z5221,Z1306,Z1306⟩,⟨Z2051,Z5857,Z2051,Z2051⟩,⟨Z2853,Z7247,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z463 12),Z4218,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5359,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2214 43),(R Z6728 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3083,Z7530,Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4587,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1607 87),Z5494,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6894 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3302 126),(R Z7681 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z4863,Z1107,Z1107⟩,⟨Z1886,Z5767,Z1886,Z1886⟩,⟨Z2676,(R Z7008 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R Z325 u23 23),Z3864,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u26 Z1323 26),Z5265,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2068,(R Z6064 u70 70),Z2068,Z2068⟩,⟨Z2893,(R Z7399 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4296,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1493,Z5403,Z1493,Z1493⟩,⟨(R u107 Z2237 107),(R Z6794 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),(R Z7576 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z933 u90 90),Z4676,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1639 16),Z5664,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2505 49),(R Z6915 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7723 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),Z4882,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨Z2750,(R Z7036 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z354,Z3989,Z354,Z354⟩,⟨Z1392,Z5284,Z1392,Z1392⟩,⟨Z2091,(R Z6468 u88 88),Z2091,Z2091⟩,⟨(R u126 Z2978 126),(R (R Z7430 u88 88) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4476,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1530 26),Z5453,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2269 107),(R Z6835 u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3216,(R Z7635 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z991,Z4775,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5697,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,Z7753,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,⟨Z1219,Z5198,Z1219,Z1219⟩,⟨Z2020,Z5824,Z2020,Z2020⟩,⟨(R u87 Z2822 87),(R Z7198 u118 118),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u16 Z371 16),Z4031,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u12 Z1419 12),Z5306,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6676 u118 118),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),Z7460,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z774 u80 80),Z4544,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1578,Z5474,Z1578,Z1578⟩,⟨(R u45 Z2310 45),Z6868,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3271,(R (R Z7656 u88 88) u118 118),Z3271,Z3271⟩⟩,⟨⟨Z1029,Z4795,Z1029,Z1029⟩,⟨Z1784,Z5719,Z1784,Z1784⟩,⟨(R u49 Z2587 49),(R (R Z6967 u70 70) u118 118),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,(R Z7808 u118 118),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7819 u118 118),(R u1 Z8 1)⟩,⟨(R Z1037 u88 88),Z4804,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1807,Z5728,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,⟨(R Z1225 u23 23),Z5207,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2028,Z5831,Z2028,Z2028⟩,⟨(R u87 Z2833 87),(R Z7223 u118 118),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4040,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5316,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2178,(R Z6713 u70 70),Z2178,Z2178⟩,⟨Z3053,(R Z7483 u118 118),Z3053,Z3053⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4568,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1588,Z5480,Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z6873,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3282,(R Z7666 u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3599,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z4850,Z1096,Z1096⟩,⟨Z1866,Z5754,Z1866,Z1866⟩,⟨Z2659,(R Z6992 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z251,Z3828,Z251,Z251⟩,⟨(R u26 Z1312 26),Z5253,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2056,Z5867,Z2056,Z2056⟩,⟨Z2863,Z7256,Z2863,Z2863⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4234,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5373,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2224 43),(R Z6744 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3095,(R Z7562 u118 118),Z3095,Z3095⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u87 Z1615 87),Z5500,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z6902 u70 70),Z2435,Z2435⟩,⟨Z3307,Z7688,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z4869,Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z5773,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7020 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z334 87),Z3881,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1328 26),Z5271,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2079,(R Z6188 u88 88),Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7413,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4337,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1500,Z5411,Z1500,Z1500⟩,⟨Z2242,(R Z6814 u118 118),Z2242,Z2242⟩,⟨(R u109 Z3147 109),(R Z7601 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z959 u23 23),Z4700,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1655,Z5671,Z1655,Z1655⟩,⟨(R u113 Z2510 113),(R Z6935 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z7732,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1192 87),Z4890,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨Z2787,(R Z7108 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z359,Z4008,Z359,Z359⟩,⟨Z1398,Z5291,Z1398,Z1398⟩,⟨Z2096,(R Z6518 u118 118),Z2096,Z2096⟩,⟨(R Z2996 u90 90),Z7435,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4500,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u78 Z1553 78),Z5460,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2276 107),(R Z6844 u118 118),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3236,(R Z7641 u88 88),Z3236,Z3236⟩⟩,⟨⟨Z999,Z4780,Z999,Z999⟩,⟨Z1755,Z5704,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6956 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,Z7760,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7828 u118 118),(R u65 Z19 65)⟩,⟨Z1042,Z4808,Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z5735,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R (R Z6976 u70 70) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R Z191 u76 76),Z3800,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1258 26),Z5213,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2043,Z5840,Z2043,Z2043⟩,⟨Z2842,(R Z7232 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z5320,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R Z2202 u110 110),(R (R Z6719 u70 70) u88 88),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3073,(R Z7489 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4572,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1599,Z5484,Z1599,Z1599⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6879 u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3291 126),(R Z7671 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z4855,Z1100,Z1100⟩,⟨Z1876,Z5758,Z1876,Z1876⟩,⟨Z2667,(R (R Z6997 u70 70) u118 118),Z2667,Z2667⟩⟩,⟨⟨(R Z272 u14 14),Z3854,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1316 26),Z5258,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,(R Z6014 u118 118),Z2061,Z2061⟩,⟨Z2871,(R Z7279 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z531 43),Z4244,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,Z5379,Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R Z6760 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3099,(R Z7569 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z906,Z4640,Z906,Z906⟩,⟨Z1621,Z5507,Z1621,Z1621⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6906 u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3315,(R Z7693 u118 118),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1126,Z4873,Z1126,Z1126⟩,⟨(R u109 Z1918 109),Z5778,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2705,(R (R Z7027 u70 70) u118 118),Z2705,Z2705⟩⟩,⟨⟨(R u87 Z342 87),Z3885,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨Z2083,(R Z6334 u118 118),Z2083,Z2083⟩,⟨(R u26 Z2956 26),Z7422,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u45 Z637 45),Z4351,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1510,Z5445,Z1510,Z1510⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6823 u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u126 Z3197 126),(R Z7619 u118 118),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u87 Z968 87),Z4726,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5683,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6940 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7739,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3735,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4895,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5806,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2801,(R (R Z7114 u88 88) u118 118),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z364 16),Z4012,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1410,Z5297,Z1410,Z1410⟩,⟨Z2101,Z6549,Z2101,Z2101⟩,⟨(R u43 Z3009 43),Z7445,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨(R u126 Z1560 126),Z5466,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2299 45),(R Z6852 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,(R Z7647 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z1005,Z4788,Z1005,Z1005⟩,⟨Z1772,Z5710,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z6960 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,(R Z7765 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7837 u118 118),(R u65 Z24 65)⟩,⟨(R Z1064 u23 23),Z4838,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1841,Z5740,Z1841,Z1841⟩,⟨Z2645,(R (R Z6980 u70 70) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1302 u90 90),Z5217,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2048,Z5853,Z2048,Z2048⟩,⟨Z2847,(R Z7236 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4212,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,Z5324,Z1446,Z1446⟩,⟨(R u43 Z2211 43),(R Z6724 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3077,(R Z7510 u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4576,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5489,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6887 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3298,(R (R Z7678 u88 88) u118 118),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z4860,Z1104,Z1104⟩,⟨Z1882,Z5763,Z1882,Z1882⟩,⟨Z2673,(R Z7001 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,⟨(R u26 Z1320 26),Z5262,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2065,(R Z6052 u70 70),Z2065,Z2065⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z7287 u118 118),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u107 Z557 107),Z4276,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,Z5384,Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z6787,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3103,(R Z7573 u88 88),Z3103,Z3103⟩⟩,⟨⟨(R Z930 u90 90),Z4660,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1633 16),Z5660,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2490 49),(R Z6912 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R Z7708 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),Z4878,(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,⟨Z1955,Z5783,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3982,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1387,Z5280,Z1387,Z1387⟩,⟨Z2088,(R Z6452 u88 88),Z2088,Z2088⟩,⟨(R u26 Z2966 26),(R Z7426 u88 88),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4366,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1520 26),Z5449,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2250 43),(R Z6827 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R Z7628 u118 118),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩,⟨⟨Z986,Z4772,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5690,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6944 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3388,(R Z7744 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1214,Z4902,Z1214,Z1214⟩,⟨Z2006,Z5817,Z2006,Z2006⟩,⟨Z2818,(R Z7190 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z368 16),Z4020,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1414 26),Z5302,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6616 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3033 107),Z7452,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z764,Z4532,Z764,Z764⟩,⟨Z1573,Z5470,Z1573,Z1573⟩,⟨(R u45 Z2307 45),Z6864,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3264,(R Z7651 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z1017,Z4792,Z1017,Z1017⟩,⟨Z1780,Z5714,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z6964 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,(R Z7793 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,(R Z7844 u118 118),(R u65 Z28 65)⟩,⟨(R u87 Z1072 87),Z4845,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,Z5747,Z1858,Z1858⟩,⟨Z2651,(R Z6987 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1308 26),Z5247,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,⟨Z2855,Z7249,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z474 12),Z4220,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1461 u90 90),Z5363,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2216 43),(R Z6729 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3089,(R Z7542 u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,Z5495,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6895 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3303 126),(R (R Z7682 u88 88) u118 118),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z4864,Z1108,Z1108⟩,⟨Z1887,Z5768,Z1887,Z1887⟩,⟨Z2677,(R (R Z7012 u70 70) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨(R u26 Z1324 26),Z5267,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2069,(R Z6070 u70 70),Z2069,Z2069⟩,⟨(R u49 Z2902 49),Z7406,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4300,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1494,Z5404,Z1494,Z1494⟩,⟨(R u107 Z2238 107),Z6800,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7577 u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4680,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1643,Z5666,Z1643,Z1643⟩,⟨(R u113 Z2506 113),(R Z6916 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1188 87),Z4883,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1963,Z5790,Z1963,Z1963⟩,⟨(R Z2755 u62 62),(R Z7070 u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z355 16),Z3991,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨Z2092,(R (R Z6478 u88 88) u118 118),Z2092,Z2092⟩,⟨(R u126 Z2983 126),(R Z7431 u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4484,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5454,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2270 107),Z6840,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3220,(R Z7636 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z992,Z4776,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5698,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6948 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7754,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z174,Z3763,Z174,Z174⟩,⟨Z1220,Z5199,Z1220,Z1220⟩,⟨Z2021,Z5825,Z2021,Z2021⟩,⟨(R u87 Z2823 87),Z7201,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z372,Z4032,Z372,Z372⟩,⟨Z1420,Z5307,Z1420,Z1420⟩,⟨Z2155,Z6685,Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7464 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4552,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1579,Z5475,Z1579,Z1579⟩,⟨(R u45 Z2311 45),Z6869,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3272,(R Z7657 u88 88),Z3272,Z3272⟩⟩,⟨⟨Z1030,Z4798,Z1030,Z1030⟩,⟨(R u43 Z1789 43),Z5721,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z6968 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3512,Z7810,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R Z7823 u118 118),(R u1 Z11 1)⟩,⟨(R Z1038 u88 88),Z4805,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1815 107),Z5729,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z6973 u70 70) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3774,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1226 u23 23),Z5210,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2032,Z5832,Z2032,Z2032⟩,⟨Z2834,(R Z7227 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4047,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1426 26),Z5317,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2179,(R Z6714 u70 70),Z2179,Z2179⟩,⟨Z3057,(R Z7484 u118 118),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z785 16),Z4569,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1591,Z5481,Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6875,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3283,(R Z7667 u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨Z1097,Z4851,Z1097,Z1097⟩,⟨Z1869,Z5755,Z1869,Z1869⟩,⟨Z2661,(R Z6993 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨(R u26 Z1313 26),Z5254,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2057,Z5870,Z2057,Z2057⟩,⟨Z2864,Z7264,Z2864,Z2864⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1466,Z5374,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6752 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3096,(R Z7563 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u26 Z894 26),Z4620,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1616 87),Z5502,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2456,(R Z6903 u70 70),Z2456,Z2456⟩,⟨Z3308,Z7689,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z4870,Z1113,Z1113⟩,⟨(R u45 Z1898 45),Z5774,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z7021 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨(R u26 Z1330 26),Z5272,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2080,(R Z6302 u88 88),Z2080,Z2080⟩,⟨Z2946,Z7414,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z589 12),Z4338,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1501,Z5412,Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R Z6818 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3185 126),(R Z7608 u118 118),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z960,Z4708,Z960,Z960⟩,⟨Z1658,Z5676,Z1658,Z1658⟩,⟨(R u113 Z2511 113),(R Z6936 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7734,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1193 87),Z4891,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,Z5799,Z1969,Z1969⟩,⟨Z2790,(R Z7109 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,⟨Z1399,Z5293,Z1399,Z1399⟩,⟨Z2098,(R Z6520 u118 118),Z2098,Z2098⟩,⟨Z2999,(R Z7440 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4504,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1554 126),Z5463,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2294 u76 76),Z6846,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3237,(R Z7642 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1000,Z4781,Z1000,Z1000⟩,⟨Z1756,Z5706,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6957 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z7762,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7829 u118 118),(R u65 Z20 65)⟩,⟨Z1050,Z4809,Z1050,Z1050⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨Z2636,(R (R Z6977 u70 70) u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z192 u76 76),Z3806,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1260 26),Z5214,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨Z2843,(R Z7233 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1432 12),Z5321,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2203 u110 110),(R Z6720 u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3074,(R Z7497 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4573,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u87 Z1600 87),Z5485,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R Z6880 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3292 126),(R Z7672 u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z4856,Z1101,Z1101⟩,⟨Z1877,Z5760,Z1877,Z1877⟩,⟨Z2669,(R Z6998 u70 70),Z2669,Z2669⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u26 Z1317 26),Z5259,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2062,Z6027,Z2062,Z2062⟩,⟨Z2883,Z7281,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z551 107),Z4250,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1483,Z5381,Z1483,Z1483⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3100,(R Z7570 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1625,Z5653,Z1625,Z1625⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6907 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3317,Z7695,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4875,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z1925 109),Z5779,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7029 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,Z5277,Z1371,Z1371⟩,⟨Z2084,(R Z6336 u118 118),Z2084,Z2084⟩,⟨Z2960,(R Z7423 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z638 45),Z4352,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1515,Z5446,Z1515,Z1515⟩,⟨(R u43 Z2247 43),(R Z6824 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u118 118) 126),(R Z7623 u118 118),(R u126 (R (R Z3205 u110 110) u118 118) 126),(R u126 (R (R Z3205 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u87 Z969 87),Z4728,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1676 u80 80) u88 88),Z5684,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6941 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,Z7740,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3739,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4897,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R (R Z1993 u70 70) u110 110) u118 118),Z5807,(R (R (R Z1993 u70 70) u110 110) u118 118),(R (R (R Z1993 u70 70) u110 110) u118 118)⟩,⟨(R Z2810 u23 23),(R Z7117 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z365,Z4015,Z365,Z365⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6554 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z7447,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z729 16),Z4520,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5467,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3261,(R (R Z7648 u88 88) u118 118),Z3261,Z3261⟩⟩,⟨⟨Z1006,Z4789,Z1006,Z1006⟩,⟨Z1775,Z5711,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z6961 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z7772 u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7839 u118 118),(R u65 Z25 65)⟩,⟨(R Z1065 u23 23),Z4839,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨Z2646,(R (R Z6981 u70 70) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1304 u90 90),Z5218,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2049,Z5854,Z2049,Z2049⟩,⟨Z2849,(R Z7237 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z449 65),Z4214,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1448,Z5326,Z1448,Z1448⟩,⟨(R u43 Z2212 43),(R Z6725 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3078,(R Z7518 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4580,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z5491,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6889 u70 70) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3300,(R Z7679 u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z4861,Z1105,Z1105⟩,⟨Z1884,Z5764,Z1884,Z1884⟩,⟨Z2674,(R Z7003 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R Z321 u23 23),Z3862,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1321 26),Z5263,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,(R (R Z6054 u70 70) u88 88),Z2066,Z2066⟩,⟨(R (R Z2890 u88 88) u118 118),(R Z7288 u118 118),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R u107 Z558 107),Z4280,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,Z5389,Z1490,Z1490⟩,⟨(R u107 Z2235 107),Z6788,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3104,(R (R Z7574 u88 88) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R Z931 u90 90),Z4664,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1634,Z5662,Z1634,Z1634⟩,⟨(R u49 Z2493 49),(R (R Z6913 u70 70) u118 118),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3322,(R Z7714 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1185 87),Z4879,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1956,Z5785,Z1956,Z1956⟩,⟨Z2737,(R (R Z7033 u70 70) u118 118),Z2737,Z2737⟩⟩,⟨⟨Z348,Z3983,Z348,Z348⟩,⟨Z1388,Z5281,Z1388,Z1388⟩,⟨Z2089,(R Z6456 u88 88),Z2089,Z2089⟩,⟨(R u126 Z2973 126),(R Z7428 u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4368,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1521,Z5450,Z1521,Z1521⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6828 u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z7629 u118 118),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨Z989,Z4773,Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5693,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6945 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,Z7746,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3760,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,Z5193,Z1216,Z1216⟩,⟨Z2017,Z5819,Z2017,Z2017⟩,⟨(R u87 Z2820 87),Z7191,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z369,Z4029,Z369,Z369⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5303,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6668,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3035 107),Z7453,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,Z5472,Z1575,Z1575⟩,⟨(R u45 Z2308 45),(R Z6865 u118 118),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3269,(R Z7652 u88 88),Z3269,Z3269⟩⟩,⟨⟨Z1019,Z4793,Z1019,Z1019⟩,⟨Z1781,Z5716,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6965 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,Z7796,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7845 u118 118),(R u65 Z30 65)⟩,⟨(R u87 Z1084 87),Z4846,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1859,Z5749,Z1859,Z1859⟩,⟨Z2652,(R (R Z6988 u70 70) u118 118),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1309 26),Z5248,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2053,Z5861,Z2053,Z2053⟩,⟨Z2858,Z7251,Z2858,Z2858⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4224,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5364,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u43 Z2217 43),(R Z6730 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3091,(R Z7548 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4592,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5496,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6897 u70 70) u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3304 126),(R (R Z7683 u88 88) u118 118),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z4865,Z1109,Z1109⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨Z2678,(R Z7015 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z329 87),Z3868,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1325 26),Z5268,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2072,(R Z6072 u70 70),Z2072,Z2072⟩,⟨(R u113 Z2921 113),(R Z7407 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4312,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1497,Z5407,Z1497,Z1497⟩,⟨(R u107 Z2239 107),Z6801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7578,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨(R u16 Z1645 16),Z5667,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2507 113),(R Z6932 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7727 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1189 87),Z4885,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1964,Z5791,Z1964,Z1964⟩,⟨(R Z2756 u62 62),(R Z7078 u118 118),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z356,Z4003,Z356,Z356⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2093,(R (R Z6480 u88 88) u118 118),Z2093,Z2093⟩,⟨(R u126 Z2984 126),(R Z7432 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4488,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1547,Z5455,Z1547,Z1547⟩,⟨(R u107 Z2271 107),Z6841,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3232,(R Z7638 u88 88),Z3232,Z3232⟩⟩,⟨⟨Z993,Z4777,Z993,Z993⟩,⟨Z1731,Z5699,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6949 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,Z7757,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z177,Z3765,Z177,Z177⟩,⟨(R Z1222 u23 23),Z5203,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2023,Z5827,Z2023,Z2023⟩,⟨(R u87 Z2828 87),Z7204,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4035,Z386,Z386⟩,⟨(R u12 Z1421 12),Z5309,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2175,(R Z6694 u118 118),Z2175,Z2175⟩,⟨(R u107 Z3044 107),(R Z7475 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨Z1582,Z5476,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R Z6870 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3273,(R Z7660 u88 88),Z3273,Z3273⟩⟩,⟨⟨Z1031,Z4801,Z1031,Z1031⟩,⟨(R u43 Z1792 43),Z5722,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R Z6969 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R Z7813 u118 118),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27815 ok27815)
