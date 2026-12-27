import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s22279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 94566322274348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866527) (lf 8707601870102859120652) (lf 140200551866527) (lf 140200551866527)) (lf 1876069)) (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059301) (lf 109959484866624) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 9002803822876323872788) (lf 15772262603) (lf 15772262603)) (lf 110016824881924623630630988)) (node (node (lf 44531361882121) (lf 113262784675918) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 1080980467123880020) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192721) (lf 8707628904894762926116) (lf 62128917192721) (lf 62128917192721)) (lf 64329148440629)) (node (node (lf 6789122479188201341064) (lf 774702702281457688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 1004417078058942514) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 7674692308155511570480) (lf 8120901657) (lf 8120901657)) (lf 8523817057))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 136347495694388) (lf 1515687) (lf 1515687)) (node (lf 565315) (lf 6936777489418304241676) (lf 565315) (lf 565315)) (lf 1892455)) (node (node (lf 10403045515) (lf 107212048171024) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 116556554731584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 765702107344224292) (lf 130305886871693) (lf 130305886871693)) (lf 1080994217999302828)) (node (node (lf 6493974569610265067656) (lf 1144046259834699888) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538661834773) (lf 1004417075240370184) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823225868432) (lf 9002839860469435924516) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121147447)) (node (node (lf 12684845205) (lf 1143997876692058136) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 738678308946083848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810587) (lf 9003074055346641010738) (lf 1810587) (lf 1810587)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 1144014369366736950) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7822338331541218279556) (lf 6936768483318561112078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892553)) (node (node (lf 11611021453) (lf 10939531316) (lf 11611021453) (lf 11611021453)) (node (lf 12819193999) (lf 927851480844189768) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465414) (lf 936842191719497770) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718443)) (node (node (lf 10182981059645284720644) (lf 927820693310537744) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593337380) (lf 116010423418930) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 7674692302657953431590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521802424)) (node (node (lf 990895282853150860) (lf 927828389891932190) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 138001260109995) (lf 7231970428395444469768) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 8781587031169715273788) (lf 1810645) (lf 1810645)) (lf 3162383))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 954865383906115642) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101460473106039095304) (lf 6493992585651732906004) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 7181262891)) (node (node (lf 10671497359) (lf 10939531328) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446929) (lf 1144026463994642508) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 882808891795603516) (lf 44535523155985) (lf 44535523155985)) (lf 16175194289)) (node (node (lf 12282175639) (lf 8855364976076177129488) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 950357389318963242) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 7674692304856976687146) (lf 2023647) (lf 2023647)) (lf 68727329366077)) (node (node (lf 303139) (lf 1080950779504492574) (lf 303139) (lf 303139)) (node (lf 11658900736126696718380) (lf 6567707499954620760076) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 106994141370981130044981282) (lf 3195173)))) (node (node (node (node (lf 155655) (lf 3162419) (lf 155655) (lf 155655)) (node (lf 1324114369164140578) (lf 1144008871808827436) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 17114325151) (lf 6567806579146423091212) (lf 17114325151) (lf 17114325151)) (lf 7852564517)) (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884139) (lf 1117004865827602496) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772246155) (lf 8707664924895688933396) (lf 15772246155) (lf 15772246155)) (lf 110016824868412175078228012)) (node (node (lf 10035389090457605750792) (lf 116561319788628) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 1117024657037197408) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858316945) (lf 6936768495413189017636) (lf 114912858316945) (lf 114912858316945)) (lf 68727329169461)) (node (node (lf 7969822190145161576584) (lf 954846689523826712) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11511056563710617616408) (lf 1062952873400983612) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16711885001) (lf 8707718983484380266544) (lf 16711885001) (lf 16711885001)) (lf 8523620417))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 139646433460276) (lf 12416491657) (lf 12416491657)) (node (lf 1663171) (lf 8707691942095406694412) (lf 1663171) (lf 1663171)) (lf 2023655)) (node (node (lf 7453250302387237781643) (lf 107212585271320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879669927) (lf 8322285632) (lf 11879669927) (lf 11879669927)) (node (lf 121510062301325) (lf 846766900637040676) (lf 121510062301325) (lf 121510062301325)) (lf 110621361578709332567834702)) (node (node (lf 7674638256168252833928) (lf 139651063988348) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412501) (lf 1004396184787566604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 8707709969688055742500) (lf 1990867) (lf 1990867)) (lf 17114800375)) (node (node (lf 14832378005) (lf 1080947480969609240) (lf 14832378005) (lf 14832378005)) (node (lf 105016045559979) (lf 936836692550746120) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 8781496956978144444472) (lf 2056395) (lf 2056395)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 900822184887844922) (lf 11611234443) (lf 11611234443)) (node (lf 5302198343) (lf 7231970431693979353102) (lf 5302198343) (lf 5302198343)) (lf 16711983305)) (node (node (lf 13758472325) (lf 139651063988276) (lf 13758472325) (lf 13758472325)) (node (lf 16040583335) (lf 1117002666804510792) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644899552838074382) (lf 882802294725836848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9372026984762366017742)) (node (node (lf 10268876933) (lf 1116971880478670864) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 1004396186398179364) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 6567833617236861780010) (lf 679959) (lf 679959)) (lf 8523833403)) (node (node (lf 10551960982613777399822) (lf 1144001175226941470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 9002857859474782650376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 8781713142954398154832) (lf 1040479) (lf 1040479)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 102262903668794) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 7674584206371291693076) (lf 13490512009) (lf 13490512009)) (lf 15906726059)) (node (node (lf 10671480967) (lf 136350381572160) (lf 10671480967) (lf 10671480967)) (node (lf 1369155863667154960) (lf 1144026463994871884) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62128917192783) (lf 1098981673909780540) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 1080943082923098128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 950363986388828202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 8707800044979138199594) (lf 2023575) (lf 2023575)) (lf 140204578824383)) (node (node (lf 1351843) (lf 1080950780309930014) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 738678309214519308) (lf 35738356244535) (lf 35738356244535)) (lf 1876163) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 1499303) (lf 102258876825652) (lf 1499303) (lf 1499303)) (node (lf 35738356228145) (lf 9002776796880513089548) (lf 35738356228145) (lf 35738356228145)) (lf 1876165)) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 113256140750912) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 8707691946493453205524) (lf 59928820162573) (lf 59928820162573)) (lf 132507057823949)) (node (node (lf 114908697059469) (lf 136350381572192) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 1144050653250650208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912724066449) (lf 6789203550022498926628) (lf 114912724066449) (lf 114912724066449)) (lf 136905641205973)) (node (node (lf 1302683) (lf 83571205636120) (lf 1302683) (lf 1302683)) (node (lf 16711622839) (lf 6493884492663606050824) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 7674674294856513683506) (lf 761883) (lf 761883)) (lf 8389533793))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1450121) (lf 100062001102902) (lf 1450121) (lf 1450121)) (node (lf 97926681115941660810297348) (lf 8781496932788888633356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015)) (node (node (lf 9887797105876965343236) (lf 107212987695134) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879637135) (lf 1144046255204073536) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629901) (lf 1062939682751217700) (lf 130306960629901) (lf 130306960629901)) (lf 13503584177088541540430)) (node (node (lf 12013707411) (lf 711647912404434960) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 116009215361044) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 8707800041680603316260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 12684796045) (lf 1080947481775046680) (lf 12684796045) (lf 12684796045)) (node (lf 138001394393267) (lf 7674593206973476683784) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 7231979464182001549372) (lf 1810525) (lf 1810525)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1080966172667019322) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 738678309751390228) (lf 13893165191) (lf 13893165191)) (lf 2040049)) (node (node (lf 17043571204107) (lf 1116999922454822970) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176731369638) (lf 1117002667073142856) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191291231262545068174) (lf 828760198708920370) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946225)) (node (node (lf 954846693886673028) (lf 7600959357463881646096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170161703) (lf 1004406082002976804) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038938879508502) (lf 8707655929791062081578) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315707)) (node (node (lf 105014166282383) (lf 918821191845249054) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 8781587002582412951560) (lf 33539064504365) (lf 33539064504365)) (lf 1826975) (lf 3424537))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 9372062984415078187066) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 6567806583544469602324) (lf 13490495625) (lf 13490495625)) (lf 16846250155)) (node (node (lf 1187857) (lf 8322048064) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 1080977168588996686) (lf 1450129) (lf 1450129)) (node (lf 62127843418185) (lf 1098992669026058320) (lf 62127843418185) (lf 62127843418185)) (lf 16577896691)) (node (node (lf 10330573028832560988180) (lf 9150666003643397701648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 1071972721200316458) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 8707664940288851722288) (lf 5973385289) (lf 5973385289)) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 94564442964012) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 936836692819181580) (lf 34638576148511) (lf 34638576148511)) (lf 1892547) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 136347495432244) (lf 11208532105) (lf 11208532105)) (node (lf 4362575929) (lf 7674638245168773726220) (lf 4362575929) (lf 4362575929)) (lf 15906676901)) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1144027563506122816) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 9002857866071852417044) (lf 130306155323595) (lf 130306155323595)) (lf 1080994218402152652)) (node (node (lf 114908697043081) (lf 139651063988320) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 1144046255204171888) (lf 31339638579237) (lf 31339638579237)) (node (lf 941365585509941392) (lf 9002812838871671652388) (lf 941365585509941392) (lf 941365585509941392)) (lf 1117027414004498644)) (node (node (lf 10671579283) (lf 83569326686232) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 6936615357632695353352) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 8707709977384637136946) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8121098305))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 32438613270539) (lf 1144014369366474806) (lf 32438613270539) (lf 32438613270539)) (node (lf 117111478853765) (lf 846764700405825550) (lf 117111478853765) (lf 117111478853765)) (lf 16175128777)) (node (node (lf 9731940491) (lf 94568939520044) (lf 9731940491) (lf 9731940491)) (node (lf 16040468623) (lf 7600977402648716738632) (lf 16040468623) (lf 16040468623)) (node (lf 8707854107422429315212) (lf 792727003643379754) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735759)) (node (node (lf 1220629) (lf 819734301314039824) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 122606553661476) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 6936768496512700645414) (lf 134704470204565) (lf 134704470204565)) (lf 8121131065)) (node (node (lf 990879889287708812) (lf 86869740519454) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 138001528610995) (lf 7674638242969750470664) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820749) (lf 8707746011679214305340) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 900822188377571386) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453641) (lf 846764700808478740) (lf 44535120453641) (lf 44535120453641)) (lf 1925227)) (node (node (lf 9731956875) (lf 112163272884288) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 8855365009061525962828) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 846777895753318456) (lf 1712209) (lf 1712209)) (lf 7584194609)) (node (node (lf 3691241495) (lf 7600977371862391160848) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 1062972118612672548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 9002812842170206535722) (lf 1777815) (lf 1777815)) (lf 8389566573)) (node (node (lf 10805829785) (lf 8855364983772758523934) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311925) (lf 7674485122781442850828) (lf 68723839311925) (lf 68723839311925)) (lf 876647) (lf 3440927))) (node (node (node (lf 9731907719) (lf 3195245) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723149) (lf 954873077803057216) (lf 59927477723149) (lf 59927477723149)) (node (lf 7181295691) (lf 6567833605142233874452) (lf 7181295691) (lf 7181295691)) (lf 68727060930637)) (node (node (lf 26939175854089) (lf 1080973874818842696) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686381) (lf 1144027563506499662) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418129) (lf 6567806592340562624548) (lf 62127843418129) (lf 62127843418129)) (lf 16846315699)) (node (node (lf 88520954912905) (lf 9372062961325334003728) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136309) (lf 846773493344731184) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 8707691961886615994416) (lf 8120967257) (lf 8120967257)) (lf 8523849841)) (node (node (lf 10773348927598900822020) (lf 918828888426643500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11732696719620923932726) (lf 6493992581253686394892) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1990851) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1144008871808598060) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 9002749775282748817420) (lf 12819292319) (lf 12819292319)) (lf 7315693637)) (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1144024264971190336) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 6789203541226405904404) (lf 13758980235) (lf 13758980235)) (lf 110016824881924623630630956)) (node (node (lf 44533509398541) (lf 113262784905294) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284424723) (lf 1117009264142909524) (lf 32439284424723) (lf 32439284424723)) (node (lf 101553901283135817486237712) (lf 9002776810074652622884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 68727597867093)) (node (node (lf 7969714099905612644488) (lf 819738698689445912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023605) (lf 1004417078461595704) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564368585) (lf 8707709976285125509168) (lf 14564368585) (lf 14564368585)) (lf 8523817025))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 8322285620) (lf 1368201) (lf 1368201)) (node (lf 614467) (lf 8707664920497642422284) (lf 614467) (lf 614467)) (lf 7449927719)) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1144030862041055296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 792723705108496420) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 136350381604984) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325524299827) (lf 950349690724188172) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 7010609514903689986084) (lf 696403) (lf 696403)) (lf 8523800631)) (node (node (lf 12684845197) (lf 900803494800850968) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 765699906710355976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 7231970454783723536440) (lf 1728715) (lf 1728715)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 1080963974449463350) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412634141899923931268) (lf 7674638246268285353998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712081637)) (node (node (lf 13758505101) (lf 136350381572148) (lf 13758505101) (lf 13758505101)) (node (lf 16040583339) (lf 8855365006862502707272) (lf 16040583339) (lf 16040583339)) (node (lf 100948774286038799349235726) (lf 1062942981286101034) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773452495)) (node (node (lf 10268876947) (lf 954842291477413904) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 122607493185586) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729159) (lf 8707709970787567370278) (lf 729159) (lf 729159)) (lf 2056315)) (node (node (lf 1302559) (lf 86867861569566) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 7674692286165279014920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810637) (lf 8781713131959281877052) (lf 1810637) (lf 1810637)) (lf 3375377))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723179) (lf 9371900854828492554298) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101460473106039078920) (lf 6567779561946705330196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040960235)) (node (node (lf 13892722831) (lf 13087014976) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414416) (lf 1080976069077368908) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750412361) (lf 936852087324147772) (lf 53331750412361) (lf 53331750412361)) (lf 16175177937)) (node (node (lf 10671546515) (lf 927820696397660176) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 950360687853895722) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 8707709972986590625834) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 319523) (lf 1116979577060327454) (lf 319523) (lf 319523)) (node (lf 12685107373) (lf 6789068428839538032652) (lf 12685107373) (lf 12685107373)) (lf 1892581) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3195187) (lf 548871) (lf 548871)) (node (lf 1324114368157466630) (lf 100059853537332) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1144019321196298398) (lf 6789167508031340363788) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 6778560549)) (node (node (lf 13490069641) (lf 3391859) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 112158508154944) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 9002812830075578630164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057873101)) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 131949717749856) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 7010555471708161441828) (lf 132505178595529) (lf 132505178595529)) (lf 112434676557187077582389300)) (node (node (lf 7969822190145161560200) (lf 83569326587928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11511308769138242404404) (lf 1062972120223285308) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14564270233) (lf 8707800048277673082928) (lf 14564270233) (lf 14564270233)) (lf 8389599345))) (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (node (lf 1515685) (lf 837769590544482358) (lf 1515685) (lf 1515685)) (node (lf 1613893) (lf 9002839847275296391180) (lf 1613893) (lf 1613893)) (lf 1892551)) (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 12819243179) (lf 139646433230912) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323533) (lf 855774099891798052) (lf 130306155323533) (lf 130306155323533)) (lf 13503584177088541573222)) (node (node (lf 1204243) (lf 684626312492679184) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 1004399483322499084) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 8781496945983028166692) (lf 1728659) (lf 1728659)) (lf 16712130791)) (node (node (lf 12684894349) (lf 1116976278525444120) (lf 12684894349) (lf 12684894349)) (node (lf 138001528627387) (lf 6936714436824497684488) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 9002857885863061717048) (lf 1663131) (lf 1663131)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 927843783054721082) (lf 15772000427) (lf 15772000427)) (node (lf 13893181639) (lf 7674692289463813898254) (lf 13893181639) (lf 13893181639)) (lf 2040037)) (node (node (lf 13758734477) (lf 107214598045750) (lf 13758734477) (lf 13758734477)) (node (lf 16040386703) (lf 109959485063240) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967695) (lf 936845490254381104) (lf 131405666967695) (lf 131405666967695)) (lf 1974385)) (node (node (lf 14295441557) (lf 79173159223312) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930791) (lf 950356289404665892) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 6789194546121779052586) (lf 974919) (lf 974919)) (lf 17114816755)) (node (node (lf 10551960982613777367054) (lf 900806793335734302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 7674701293364533772296) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3277077))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 1144016568389992506) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 8707601874500905631764) (lf 14027399365) (lf 14027399365)) (lf 16846282987)) (node (node (lf 13892706439) (lf 136352529055808) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333661712) (lf 1080977167783559246) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750412305) (lf 936856485370658884) (lf 53331750412305) (lf 53331750412305)) (lf 1990771)) (node (node (lf 1253401) (lf 1116971880478933008) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 950367284923760682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 9003074050948594499626) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140204310388927)) (node (node (lf 1368227) (lf 1116979577328959518) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 765699906978791436) (lf 35738356244511) (lf 35738356244511)) (lf 1876131) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 1368199) (lf 116553870213172) (lf 1368199) (lf 1368199)) (node (lf 4362592313) (lf 6567833600744187363340) (lf 4362592313) (lf 4362592313)) (lf 1876133)) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1080977167783411776) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 9002839851673342902292) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823917)) (node (node (lf 114909770817679) (lf 136352529055840) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089973376418857106) (lf 139646433460320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178579089) (lf 6936777502612443775012) (lf 132505178579089) (lf 132505178579089)) (lf 1117027414004498644)) (node (node (lf 1269907) (lf 819738699360550936) (lf 1269907) (lf 1269907)) (node (lf 136901614297241) (lf 6936606350433440595976) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007691) (lf 8707691962986127622194) (lf 1007691) (lf 1007691)) (lf 8389533761))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1515657) (lf 1080963973643763766) (lf 1515657) (lf 1515657)) (node (lf 97926681115943859833552900) (lf 9002857861673805905932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927)) (node (node (lf 9887797121270329483274) (lf 107212987924510) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040468647) (lf 136347764326464) (lf 16040468647) (lf 16040468647)) (node (lf 8117504253868195217548) (lf 1098968479770247204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203907735787)) (node (node (lf 12013723795) (lf 8855148803294062952464) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 122606285127700) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 9002947946860493013028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783927)) (node (node (lf 14832607381) (lf 1143997876692549656) (lf 14832607381) (lf 14832607381)) (node (lf 138001394393259) (lf 6936741458422261956616) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 8707718990081450033212) (lf 6510321749) (lf 6510321749)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1116994970222854202) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 765699907515662356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974473)) (node (node (lf 43431850270731) (lf 107214866972730) (lf 43431850270731) (lf 43431850270731)) (node (lf 1071953479747289230) (lf 9372062992111659581512) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297806) (lf 846774597218435122) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584211025)) (node (node (lf 1237015) (lf 900799096754339856) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 950373881590972452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 9002803834970951778346) (lf 1777875) (lf 1777875)) (lf 16846250171)) (node (node (lf 8191075032088930599054) (lf 8855355976573503766558) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860085) (lf 9002947931467330224136) (lf 68723570860085) (lf 68723570860085)) (lf 12986944728738600517712) (lf 3522841))) (node (node (node (lf 9740205143287027277830) (lf 3228003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124849165) (lf 1144016568390221882) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 6789167512429386874900) (lf 14027399305) (lf 14027399305)) (lf 15772246187)) (node (node (lf 9346855575561) (lf 13087244352) (lf 9346855575561) (lf 9346855575561)) (node (lf 1974449) (lf 9372026966613175435342) (lf 1974449) (lf 1974449)) (node (lf 44535388905489) (lf 1099008062188847212) (lf 44535388905489) (lf 44535388905489)) (lf 16846332147)) (node (node (lf 10330573028832560988168) (lf 1080943083728535568) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 1098994318964588586) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 9002812845468741419056) (lf 8120901717) (lf 8120901717)) (lf 1148553160883421374)) (node (node (lf 10773132750418740527108) (lf 1080958476085624876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823216705591) (lf 1062937482385784844) (lf 69823216705591) (lf 69823216705591)) (lf 1990891) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 1368229) (lf 8322023476) (lf 1368229) (lf 1368229)) (node (lf 4362575921) (lf 8707655913298387664908) (lf 4362575921) (lf 4362575921)) (lf 16443547845)) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 116554675683392) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 9002947938064399990804) (lf 114912724082829) (lf 114912724082829)) (lf 1080994218402152620)) (node (node (lf 97317584773261) (lf 1117024662070427760) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638579221) (lf 1144050653250683000) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 6936804524210208047140) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 134706416615636)) (node (node (lf 10805797013) (lf 1080947480969347096) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399019) (lf 7674485120582419595272) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 9002857882564526833714) (lf 1810643) (lf 1810643)) (lf 8120967233))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 58827831861259) (lf 1080963973644025910) (lf 58827831861259) (lf 58827831861259)) (node (lf 125908377247941) (lf 936836692953399310) (lf 125908377247941) (lf 125908377247941)) (lf 1974503)) (node (node (lf 11610988683) (lf 107213927219244) (lf 11610988683) (lf 11610988683)) (node (lf 12819194023) (lf 918844281589432392) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898083468) (lf 828755800662409258) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114734831)) (node (node (lf 46732801155093) (lf 837748699823554576) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299797) (lf 116009886548010) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 6936804525309719674918) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130805)) (node (node (lf 990895282853200020) (lf 837756396404949022) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911211163) (lf 7674647250169005228040) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 8781532987974186729532) (lf 8389369941) (lf 8389369941)) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898341) (lf 9371846811632964010042) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 1062937482922655764) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 113809185431691) (lf 113262784528448) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 1080976068271931468) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 936849888300892216) (lf 44535523156041) (lf 44535523156041)) (lf 7583965233)) (node (node (lf 10268893331) (lf 918813495263854608) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 950352991003951142) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 6936804527508742930474) (lf 1728711) (lf 1728711)) (lf 8389566525)) (node (node (lf 10805829777) (lf 927828392979054622) (lf 10805829777) (lf 10805829777)) (node (lf 68723570810925) (lf 6051198665889813790732) (lf 68723570810925) (lf 68723570810925)) (lf 942183) (lf 3473695))) (node (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511147) (lf 109957605818432) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214667) (lf 6789194534027151147028) (lf 5302214667) (lf 5302214667)) (lf 68727060930605)) (node (node (lf 44531361898505) (lf 109964250021960) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833297) (lf 1080980466318442580) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 6789167521225479897124) (lf 62128917192777) (lf 62128917192777)) (lf 9224480056519836713138)) (node (node (lf 101715631349909) (lf 1143993478646038544) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558553) (lf 1004406082808283184) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 9002839867066505691184) (lf 6510288921) (lf 6510288921)) (lf 8523849825)) (node (node (lf 88255274414894044026257412) (lf 8855392013067104190508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11732696719620923932702) (lf 6567779557548658819084) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 1990819) (lf 3244331))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 56628540137479) (lf 1080958476891324460) (lf 56628540137479) (lf 56628540137479)) (node (lf 17114325175) (lf 6936723446222775697420) (lf 17114325175) (lf 17114325175)) (lf 7315693605)) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125925) (lf 112156629106752) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 6936777493816350752788) (lf 15772278987) (lf 15772278987)) (lf 110016382146554406048989228)) (node (node (lf 44533509398537) (lf 116561319559252) (lf 44533509398537) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 9372062998708729348180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 6567833613938326896676) (lf 114912858317001) (lf 114912858317001)) (lf 68727597867061)) (node (node (lf 7969822190145161576596) (lf 83567179104280) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119897) (lf 1062952873400885308) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885013) (lf 8781496952580097933360) (lf 16711885013) (lf 16711885013)) (lf 8523751521))) (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 131949717749812) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 9002812825677532119052) (lf 1614019) (lf 1614019)) (lf 6912794663)) (node (node (lf 13624270987) (lf 107212048400400) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 131948912312384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 801730904363253796) (lf 114912724033677) (lf 114912724033677)) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 136352529088632) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 1004392886252634124) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 7231970443788607258660) (lf 1745107) (lf 1745107)) (lf 7986798647)) (node (node (lf 10805747853) (lf 954846690329395224) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 792721504474628104) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 7674692312553558081592) (lf 2056403) (lf 2056403)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 1116992771468492854) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670170696942895236) (lf 6936804512115580141582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175112393)) (node (node (lf 112711552868493) (lf 136352529055796) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419471) (lf 927851482723237960) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465358) (lf 1098971778305130538) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 117108257235091) (lf 79171280175120) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593222676) (lf 129757338665068) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729111) (lf 8781496947082539794470) (lf 729111) (lf 729111)) (lf 8523849851)) (node (node (lf 10551960965571011592206) (lf 1080950779504230430) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150619963546) (lf 8707709954294892953608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 9003074060844199149628) (lf 794719) (lf 794719)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 1080966172667281466) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512069) (lf 6789140490831622602772) (lf 13490512069) (lf 13490512069)) (lf 16846266603)) (node (node (lf 10671480971) (lf 131952334995520) (lf 10671480971) (lf 10671480971)) (node (lf 1369155863667154988) (lf 1117004866096398412) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434569) (lf 1062952876890751036) (lf 62127843434569) (lf 62127843434569)) (lf 16175177905)) (node (node (lf 10671546503) (lf 954842292282884112) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 950362886877184042) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 8781496949281563050026) (lf 2023623) (lf 2023623)) (lf 8523735103)) (node (node (lf 352291) (lf 86869740879902) (lf 352291) (lf 352291)) (node (lf 12685099180) (lf 8707529812508821061644) (lf 12685099180) (lf 12685099180)) (lf 1925349) (lf 3260709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1116992771199516724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260921) (lf 6936741460621285212172) (lf 35738356260921) (lf 35738356260921)) (lf 1941733)) (node (node (lf 13490135177) (lf 3277173) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511141) (lf 1144026463994478656) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 6936804515414115024916) (lf 1679437) (lf 1679437)) (lf 132507057873069)) (node (node (lf 88520417992845) (lf 131952334995552) (lf 88520417992845) (lf 88520417992845)) (node (lf 837769598262853778) (lf 1144046255204073568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595473) (lf 8707655926492527198244) (lf 132505178595473) (lf 132505178595473)) (lf 112434676543674628493180980)) (node (node (lf 1269787) (lf 1080947480969248792) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404376) (lf 1062965524495695952) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16711884953) (lf 9003074054247129382960) (lf 16711884953) (lf 16711884953)) (lf 8389599329))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 1351817) (lf 9371783759039157452854) (lf 1351817) (lf 1351817)) (node (lf 46734412161093) (lf 7674692288364302270476) (lf 46734412161093) (lf 46734412161093)) (lf 1892519)) (node (node (lf 42334217707533) (lf 89620801290270) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468651) (lf 1117024657037197376) (lf 16040468651) (lf 16040468651)) (node (lf 130306960629957) (lf 882795697656070180) (lf 130306960629957) (lf 130306960629957)) (lf 13503521126143666995278)) (node (node (lf 3422724115) (lf 7379409277394614468624) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 122606285078542) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 9002857874867945439268) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 14832377997) (lf 83571205996568) (lf 14832377997) (lf 14832377997)) (node (lf 103916399648939) (lf 7674584199774221926408) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 9002947957855609290808) (lf 2056347) (lf 2056347)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 954865381221597242) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 8707709957593427836942) (lf 13490512007) (lf 13490512007)) (lf 1876169)) (node (node (lf 7527046280383705464964) (lf 107214866481210) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583311) (lf 1144024264971386952) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717255) (lf 1062946279820984368) (lf 131405532717255) (lf 131405532717255)) (lf 7584211053)) (node (node (lf 117108257235077) (lf 1143993478645547024) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 1004399484933111844) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 6936768498711723900970) (lf 581655) (lf 581655)) (lf 17114816747)) (node (node (lf 86441664369572064459407374) (lf 8855337962174994251806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026805) (lf 7674728314962298044424) (lf 35738222026805) (lf 35738222026805)) (lf 1827023) (lf 3375385))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 1080966173472718906) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 9002749779680795328532) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819)) (node (node (lf 13892837519) (lf 8322023459) (lf 13892837519) (lf 13892837519)) (node (lf 1450157) (lf 113258019946574) (lf 1450157) (lf 1450157)) (node (lf 62127843434513) (lf 1062957274937262148) (lf 62127843434513) (lf 62127843434513)) (lf 7852679219)) (node (node (lf 31337759285257) (lf 79173159485456) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 950373881993625642) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 6789203556619568693296) (lf 1777753) (lf 1777753)) (lf 1148555360443678942)) (node (node (lf 1400995) (lf 819749693805723692) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 792721504743063564) (lf 35738356211743) (lf 35738356211743)) (lf 1925351) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 1892519) (lf 6442975284) (lf 1892519) (lf 1892519)) (node (lf 4362592305) (lf 6789194529629104635916) (lf 4362592305) (lf 4362592305)) (lf 16443613413)) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 1117005965339246656) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 7231970434992514236436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057627309)) (node (node (lf 88520417976457) (lf 10939760736) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 1117024657305698416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178546321) (lf 7674647265562168016932) (lf 132505178546321) (lf 132505178546321)) (lf 136355885498596)) (node (node (lf 1269899) (lf 9150404799263056248856) (lf 1269899) (lf 1269899)) (node (lf 16711622809) (lf 7674476113383164837896) (lf 16711622809) (lf 16711622809)) (node (lf 614427) (lf 8781478939281100046386) (lf 614427) (lf 614427)) (lf 8389402689))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 1116992771199598646) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747322053) (lf 9003074034455920082956) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959)) (node (node (lf 9887797121270128132100) (lf 1144021518340046878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819243151) (lf 1144050653250650176) (lf 12819243151) (lf 12819243151)) (node (lf 8707800064226900869260) (lf 765703206855852070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192090831)) (node (node (lf 12013756563) (lf 774698304234946576) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 950352989795991572) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 9003074047650059616292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 14832607373) (lf 954849988058710046) (lf 14832607373) (lf 14832607373)) (node (lf 105015911276715) (lf 7674611221371986198536) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 8781505966376422457404) (lf 6510321741) (lf 6510321741)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350187) (lf 102262903406650) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 801728704534691860) (lf 1646665) (lf 1646665)) (lf 2040009)) (node (node (lf 43432789811215) (lf 109962102112320) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369614) (lf 1144024264971616328) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125265038) (lf 936846589766008882) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584210993)) (node (node (lf 2080579607) (lf 8855337954478412857360) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 1004417077119418404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 6789203553321033809962) (lf 1777863) (lf 1777863)) (lf 1144052310303654074)) (node (node (lf 8191210140627843104918) (lf 918821193724297246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 6493893502061884063756) (lf 68723570860077) (lf 68723570860077)) (lf 843877) (lf 3359007))) (node (node (node (lf 9740205143287027277828) (lf 3342691) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59927477723173) (lf 918844280247222336) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 8707628896098669903892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224444023324234301610)) (node (node (lf 26939175854093) (lf 139651063988288) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 1117005965608026190) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192781) (lf 6936723459416915230756) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515)) (node (node (lf 101715094462613) (lf 9372026932528314974224) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 846773492539424816) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 6936804530807277813808) (lf 5973385241) (lf 5973385241)) (lf 9408965512754617893054)) (node (node (lf 10773348927599370608674) (lf 1116987273641459756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 69823216705567) (lf 1098966279404814348) (lf 69823216705567) (lf 69823216705567)) (lf 1925315) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 1450151) (lf 139646432968756) (lf 1450151) (lf 1450151)) (node (lf 4362543153) (lf 9002803818478277361676) (lf 4362543153) (lf 4362543153)) (lf 16443547813)) (node (node (lf 11476770955) (lf 79168327147536) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1080980466318344256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 9003074038853966594068) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218401956012)) (node (node (lf 114909770817677) (lf 131952335093872) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864371) (lf 950352988990685192) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360118928) (lf 7674674287159932289060) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 136355885383892)) (node (node (lf 10805797005) (lf 1116976278525181976) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487979) (lf 6936642379230459625480) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 8707800049377184710706) (lf 1810635) (lf 1810635)) (lf 7584096321))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 1116992771199860790) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 117111747289221) (lf 6936714440123032567822) (lf 117111747289221) (lf 117111747289221)) (lf 16711999689)) (node (node (lf 13758472331) (lf 100066497314868) (lf 13758472331) (lf 13758472331)) (node (lf 11476983951) (lf 8855355999663247949896) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 846770199171924010) (lf 1695823) (lf 1695823)) (lf 16175194319)) (node (node (lf 10182836929063844724740) (lf 900799095143661584) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 122606956314666) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 7010609516003201613862) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712114361)) (node (node (lf 990895282853200012) (lf 900806791725056030) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 138001528610987) (lf 6936804508817045258248) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 9002893916859104002108) (lf 8389369933) (lf 8389369933)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 927843786141843514) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 1098966279941685268) (lf 48933166948361) (lf 48933166948361)) (lf 7315742763)) (node (node (lf 87420906365063) (lf 116559171977280) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446957) (lf 1117004865827766348) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 1062950677867495480) (lf 53331750412365) (lf 53331750412365)) (lf 16175194349)) (node (node (lf 10671562903) (lf 8855355968876922372112) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 950356289807319082) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 8707691958588081111082) (lf 2023635) (lf 2023635)) (lf 8389500989)) (node (node (lf 10805780625) (lf 9150539910550412492830) (lf 10805780625) (lf 10805780625)) (node (lf 11658630518499585720364) (lf 6272559594774731063308) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 843843) (lf 3490079))) (node (node (node (lf 10268778631) (lf 3342701) (lf 10268778631) (lf 10268778631)) (node (lf 97318390292621) (lf 1080973869248479296) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 6936768486617095995412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129722466349)) (node (node (lf 44533509398543) (lf 112163273048140) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686353) (lf 1117009263874277460) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 6936741473815424745508) (lf 53331750363153) (lf 53331750363153)) (lf 2007157)) (node (node (lf 119309428007061) (lf 711652310450946072) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023607) (lf 950373882396278832) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 7010609521500759752752) (lf 8120901705) (lf 8120901705)) (lf 8523849793)) (node (node (lf 11611185285) (lf 1080958476085887020) (lf 11611185285) (lf 11611185285)) (node (lf 140200551866551) (lf 6789140486433576091660) (lf 140200551866551) (lf 140200551866551)) (lf 1597603) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 1324087979878400006) (lf 1116987273910353964) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 140200551833759) (lf 6494019602851450667020) (lf 140200551833759) (lf 140200551833759)) (lf 7852564549)) (node (node (lf 10268844169) (lf 3342703) (lf 10268844169) (lf 10268844169)) (node (lf 103915460059277) (lf 1080976068271767616) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 7674647256766074994708) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630434348)) (node (node (lf 10035389090457605750796) (lf 116559172304980) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 1144030862041382996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595533) (lf 6789194542823244169252) (lf 132505178595533) (lf 132505178595533)) (lf 66528305913909)) (node (node (lf 7969822186296669536392) (lf 918817891967991832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 1062965523153518652) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 9002857881465015205936) (lf 14564368537) (lf 14564368537)) (lf 8523751489))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450149) (lf 136347764326452) (lf 1450149) (lf 1450149)) (node (lf 1630403) (lf 6936804511016068513804) (lf 1630403) (lf 1630403)) (lf 1958119)) (node (node (lf 13624500363) (lf 107212584779800) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 136347495694400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 828752502127525924) (lf 130306960662733) (lf 130306960662733)) (lf 69826438324303)) (node (node (lf 7674638256168252850312) (lf 1144050657881211000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 950352989259120652) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 7674692301558441803812) (lf 1728707) (lf 1728707)) (lf 16712130803)) (node (node (lf 12684894357) (lf 9150539907251877609496) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559987) (lf 846764700003172360) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728667) (lf 8707709980683172020280) (lf 1728667) (lf 1728667)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 1144014369366966326) (lf 12550774955) (lf 12550774955)) (node (lf 8412670172895966150788) (lf 7010609502809062080526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974501)) (node (node (lf 11610988677) (lf 10939760692) (lf 11610988677) (lf 11610988677)) (node (lf 12819161231) (lf 1080973869248675912) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929432590) (lf 846773497706807344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114718415)) (node (node (lf 14295408787) (lf 1080943082922835984) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 950352990869733412) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 9002857875967457067046) (lf 680007) (lf 680007)) (lf 8389615675)) (node (node (lf 10551960982613777399830) (lf 86869740617758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224218816401005428890) (lf 8781496930589865377800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778319) (lf 9003083068043453907004) (lf 778319) (lf 778319)) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 1116994970223116346) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 6936714443421567451156) (lf 110514274869385) (lf 110514274869385)) (lf 15906726091)) (node (node (lf 13892706443) (lf 131954482479168) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660481040) (lf 9372062994310682837068) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 44535523123217) (lf 1071960076145508412) (lf 44535523123217) (lf 44535523123217)) (lf 16174948529)) (node (node (lf 12282224791) (lf 954842294161932304) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 1004406082405629994) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 9002857878166480322602) (lf 1630359) (lf 1630359)) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 1144001175227203614) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 9002677717688710758412) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 100063880069172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260913) (lf 8707628891700623392780) (lf 35738356260913) (lf 35738356260913)) (lf 2007269)) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 954876376337989696) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 7674674278363839266836) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 97316511015053) (lf 131954482479200) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089973376620322978) (lf 136347764326496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178579145) (lf 9002803831672416895012) (lf 132505178579145) (lf 132505178579145)) (lf 136905641320661)) (node (node (lf 3959676955) (lf 1116976278525083672) (lf 3959676955) (lf 3959676955)) (node (lf 12416639129) (lf 5239505895649074839560) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 6936804531906789441586) (lf 761931) (lf 761931)) (lf 8389599297))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 1515697) (lf 927841584031465526) (lf 1515697) (lf 1515697)) (node (lf 97926681079912863791333380) (lf 8707709956493916209164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047)) (node (node (lf 9887652990688889487364) (lf 107212987432990) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243175) (lf 131949717749824) (lf 12819243175) (lf 12819243175)) (node (lf 130305886822541) (lf 936838893184614436) (lf 130305886822541) (lf 130305886822541)) (lf 13503584177088541573198)) (node (node (lf 10134659219) (lf 7526983229984559317008) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 950352989393338382) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 8707718976887310499876) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987)) (node (node (lf 14832607393) (lf 1143997876692320280) (lf 14832607393) (lf 14832607393)) (node (lf 103916399648923) (lf 6936723444023752441864) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 9003074058645175894072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 102261024358458) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 8781496933888400261134) (lf 15503843527) (lf 15503843527)) (lf 16712081609)) (node (node (lf 1171471) (lf 107214866743354) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 1080973870054113352) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297862) (lf 1098975076840013872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946257)) (node (node (lf 14295408773) (lf 7527172381168909221904) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 950362886474530852) (lf 34638307581975) (lf 34638307581975)) (node (lf 974871) (lf 7674638261661448142890) (lf 974871) (lf 974871)) (lf 17114816699)) (node (node (lf 88521357582479) (lf 900806795214782494) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 8707800026287440527368) (lf 35738222026797) (lf 35738222026797)) (lf 2089183) (lf 3408153))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477755949) (lf 1116994970491748410) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564270277) (lf 6494019607249497178132) (lf 14564270277) (lf 14564270277)) (lf 16040943787)) (node (node (lf 7600770206283894702214) (lf 10939760704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 1144027563506270286) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1062963872007028816) (lf 53331750395977) (lf 53331750395977)) (lf 111830139851395719213236274)) (node (node (lf 10330573011789929414664) (lf 1143993478645809168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 1062965521945559082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 6936777509209513541680) (lf 6510288981) (lf 6510288981)) (lf 1148555360443547838)) (node (node (lf 1466531) (lf 94562295382060) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 801728703997820940) (lf 69823350956063) (lf 69823350956063)) (lf 1990887) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 131948912050228) (lf 12416508069) (lf 12416508069)) (node (lf 35738222010417) (lf 6936768482219049484300) (lf 35738222010417) (lf 35738222010417)) (lf 15906676933)) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884133) (lf 113258019799104) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 8707709960891962720276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307497500845)) (node (node (lf 97316510998665) (lf 13087244384) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538930286643) (lf 9372063014101892137072) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080978823360118984) (lf 8707664933691781955620) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 136355885498580)) (node (node (lf 1532059) (lf 819738703387082776) (lf 1532059) (lf 1532059)) (node (lf 136351858475160) (lf 6493893499862860808200) (lf 136351858475160) (lf 136351858475160)) (node (lf 1007643) (lf 9002839868166017318962) (lf 1007643) (lf 1007643)) (lf 8121098337))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 100063880151094) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 738678309348737038) (lf 125907840344261) (lf 125907840344261)) (lf 16712081639)) (node (node (lf 9887797121270329483268) (lf 94562496708652) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583345) (lf 139646433460288) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132620) (lf 846768000148668454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 79169132593168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 116009483894820) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 6936741474914936373286) (lf 134705007206549) (lf 134705007206549)) (lf 2039929)) (node (node (lf 846764701211852940) (lf 1116979577059967006) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276699) (lf 6936768480020026228744) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402717) (lf 7674728343549600366652) (lf 8389402717) (lf 8389402717)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 1144016568389730362) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 828750302298963988) (lf 40136939708425) (lf 40136939708425)) (lf 1117024664420122824)) (node (node (lf 9961593089371192508422) (lf 109964249595968) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731336846) (lf 927853679867445324) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092016033906830) (lf 1098976176351641650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584194641)) (node (node (lf 3691192343) (lf 900799098633388048) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 1062965521542905892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 8707664936990316838954) (lf 2023641) (lf 2023641)) (lf 8389615725)) (node (node (lf 8191210140077751713934) (lf 927828391100006430) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977645) (lf 6936615359831718608908) (lf 35738221977645) (lf 35738221977645)) (lf 876645) (lf 3408159))) (node (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 927851479636181056) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9002776801278559600660) (lf 5302231115) (lf 5302231115)) (lf 1941613)) (node (node (lf 44531361898509) (lf 109964249792584) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 9372062995410194464846) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 6494019616045590200356) (lf 53331750395921) (lf 53331750395921)) (lf 16577880243)) (node (node (lf 101715631349911) (lf 1116971880747565072) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339772813337) (lf 950362887279837232) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 7674674293757002055728) (lf 6510288969) (lf 6510288969)) (lf 8523849849)) (node (node (lf 10773348923200854310916) (lf 94566322012204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216672799) (lf 6272631652368769122316) (lf 69823216672799) (lf 69823216672799)) (lf 1925283) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 131948912312372) (lf 12416508041) (lf 12416508041)) (node (lf 11806208975238779568176) (lf 6789203536828359393292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15369543845)) (node (node (lf 13624254603) (lf 107212047908880) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1117009263874179136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 747687708834709540) (lf 112713566560397) (lf 112713566560397)) (lf 1067481769849749676)) (node (node (lf 114910844690577) (lf 131954482577520) (lf 114910844690577) (lf 114910844690577)) (node (lf 33538661834789) (lf 950373879711924232) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360086160) (lf 8707691955289546227748) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023543)) (node (node (lf 10403094669) (lf 83571205734424) (lf 10403094669) (lf 10403094669)) (node (lf 94902964506261946789871642) (lf 7674512142180183867400) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056413) (lf 9002947954557074407474) (lf 2056413) (lf 2056413)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 100063880413238) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412670172896167502018) (lf 6936723447322287325198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2040039)) (node (node (lf 9731940485) (lf 13086752820) (lf 9731940485) (lf 9731940485)) (node (lf 16040419495) (lf 918844283468480584) (lf 16040419495) (lf 16040419495)) (node (lf 61028331806735) (lf 882798996190953514) (lf 61028331806735) (lf 61028331806735)) (lf 140203773485263)) (node (node (lf 10182981059645083369476) (lf 918813493921579024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93089501971846011145191444) (lf 122607358967856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 7231970444888118886438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16711884985)) (node (node (lf 990895282450497676) (lf 918821190502973470) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 102816351084699) (lf 7674674271766769500168) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 8707800054874742849596) (lf 14832804045) (lf 14832804045)) (lf 3326221))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 9371873833230728282170) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460473106039095364) (lf 6272631656766815633428) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 7449960491)) (node (node (lf 113809185431687) (lf 116561319460928) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695672337) (lf 112158508318796) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1098979474886524984) (lf 62127843434573) (lf 62127843434573)) (lf 16175194321)) (node (node (lf 10268893319) (lf 927820694518611984) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 1004399485335765034) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 9002839863767970807850) (lf 1728663) (lf 1728663)) (lf 8389369917)) (node (node (lf 88521290481808) (lf 954849990743326750) (lf 88521290481808) (lf 88521290481808)) (node (lf 95509714830349899919687724) (lf 6493920523659648335884) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 942187) (lf 3178789))) (node (node (node (lf 110511187370119) (lf 3162479) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 1117002666804314176) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 8707655917696434176020) (lf 13893214411) (lf 13893214411)) (lf 68726792233005)) (node (node (lf 26939175837705) (lf 112163273277516) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 116556554829908) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 7674611236765148987428) (lf 62127843385361) (lf 62127843385361)) (lf 68727329415221)) (node (node (lf 119309428072601) (lf 711652312329994264) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279136281) (lf 1062972119417978928) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 7231970450385677025328) (lf 5973286937) (lf 5973286937)) (lf 8523817073)) (node (node (lf 15369347237) (lf 1116987273641721900) (lf 15369347237) (lf 15369347237)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (lf 8929278100447367282850) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p22279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c1138bb903d2095c5da86690f922f4c1008e390d3e38bc127848d17760e641d481e7025a2f2c04980b101ea2e6c16282bd17a22ec4311834d1c4102c66e78b9f048602c2049c1e7000e024c5cd82c5057a2f445d88623069a384c10740b1825a079c05884ad0f6e14b43d0871b10121bac1844dcf83d2373a3e4c251044e2ee412b8bb503d219a47128200895b04fc05887c9111e1eea24ec4ad093a16ba712c2271772095c5da8251048607a400880511c5e093c5e68bbb073214bc0f386ed025a389418447d3912620223d6c7ad0fa537ee386848d1bf538b61648bca9bf714b42978447179921f6212844680cb01942b547b9910a223229bc7b9077f22544004243877e090c1cc81e910fa08ac5df8537177637e45e983351bf537e60f48df89c0b0f945e14dfb973e013409882010bce0c4a43ece331c5a2eec1df8243073207a443e8bcf052e2f0c196832f173e2f4c6fbc1311c0921f643e8bb504a238b45dd8dfb17860a545ca80950cba0efc1138df69c5b0efc128887d04862ed41ce8bc3052a2e5404a8297179e08ac5df82271c5939263d087f7048138b65da865d1bef38b4120487d85022f0c6fd8bbb1bee38ca3d5c7ab10f937ee72481311bf62e7a724c3bf04860e640f48e0517a60cbc7194dfd91261faa1dfc1e903c607940f38bb1176a2eec10b8bbf077e0a045e1832d065e2e7c5e98131048e38121dfc1e31762085c5df81e7177607945da81e9077e2e7c02681310402179c30e831317a60eb41978bc28487089c5dc8243177608ac5df831706360c746fb853717862e7c5e98bb504a207f414a82971c622e545e787f70ff219743d087a50ffe21dc3f68dfd1c920b9434283750baa08247144e49844e1b645dc4e478dd61c62721c7a90fdd21d62f087ab10e938e61288227177207a4008809d04022e5430c8271179d14de0f4831b063a2e7c29b8bd29bfb12342498ddf179937de0f4831706360c745e18b9f17a60a0429bc04d0c3a0802121c1e91bee2e7c026824309750e366fe8bb48617197411f42439c66090c6fb8b9f03d20c2c6e686f517a60cbc1f18bc28617090c71c8bb503fe09446fb8b9f026201341138bb9163e2c841a3830b1c621fdc3d087b70ffe2074721829705322f0c5ca832f082e02545e982e50d961c5439b838d02d6054429c8537032e2f3401b80b5091a1a64722c6650cce16ba721ce39176a089c71887f70f421ffc121825117722f3c7218bc3074e38fe5e584111c7d390e5e78251044e2ee4720c4171c7f1b641724e3d88622f32718c251044e38c45dc42439c722ed41288df7173e04c40f48e0517a608ac5df832f17860a5414b8b95179e025432e82430ff21e943f6813103d20c4c37c85f9061a013410d8347163e2c845d8820700a601640138b9b014a028471dc1b30b5d38e66fb8b9f0262089c5dc81e905020a145e18bcf048e38141868bd3065e1d845df835b1796103c52a4e3785ca38d63f588930ffd37de6fb8bb5077e0a045e18dfb865a38ca1dfc1e9077e17942f3861d17a60cec5e183ad0626007c12743bf83d208040088013077e0c4c2f9824e877f07a410080491bf62efc09c83ad077e2f0c19d8bd31c6a0e446f285c1037d38be0248b950022089c5dc81e904da09c45e18bcf1c2f0eb470b4df79bee0d1c7178e3517a60cd47194e3583d2187437a820100260c426fbcdf71c5f38bc719c22b177d38c6715823f172a197414c8bce9c5f0944113832d17860a5414b8b95179e025432e82431c5b1fdc3d087ff17721b6420e82e49bef08ac5df83351bee2f4a715c09504ae08f26fbc227177207a430e86f50402005c014804900a22e545e6809504ae08f43fb87f90f421e943f68df71c53086c5d84df7841218843118df70bfe2f442498663179d389e44a87f89c4b20243d087c7027d384e70983049c4707a41004e21860a202c3d287ed0411387e5ca80490401387621280510c3e110a70dc5f30d35386621280510c3e111270bc669049d385644987f69c271fb4708c8951015046e08d8ba89c1f00241834e0d83d212ee3098200896b12ec2ce84b49c1737740df47bd90ca1ef2704c5831c0f170429f483d911e20f2702c6f50625380e43d8e01911e1f8a6ffc673014e093a6fec3ad178537ee196831b066a2f0c5dd8bd3075a37e630e86f50626004c1004df78f6e02d26fac7a910e61782350c29b0d3b1a742f286a09be7079402c820a9be3035454a47c38f8637be44c87d49bdb37a45574de58dea1c626f1cbad17860cdc5cf4ac3958637946f184f109b62582561cac31bc6255426f8950958737b455e84e1158537b627c84ed157137ae5e18419177d37a63c587770f1e2ac26f3c1ef0326065c1894de589fe13cc2738ad89bc725644ae84e5129d378611a86130cad037606e81d38322074a237c5cd1bad119623784650ad51d4e3a987510bfd377e21285390c36111a336c66d0cd616ba6eec193032a009a6edc8691bb3225c42b4dd7889613526eac74f0ee11f363ea88990f99374e1c9858d0311062e33985ae8303062c2ac81809ba319743414a0d86ea0fa4462c30106ad230e46288c30bfd26560c881d4931f263c5068a3506ee28624c7c99d132a0dd44c74a0d87020dec506409f97a22f3c3688bb88137026c04f85ae9b9f01341004dcd82620c426e5c1e103ed) (ReplayFast.packedGroup 6 0x2eb430086090c162f4c5e686f50e2a1c6c39e8539177e0cc45cf40af80162eb4050c1e103e5024e3ef800b175a00d40f081f300162eb418c8221177d00ce0278dde8017086c005400d85962e6a005c22b050a2ec45da81e5177e184c005800d17760d2410487ed0f4a1fe44058033050a2ed40f28093048607a46e78b9f025a0c1c2ef8241012a387a019c285176a079471880a1073a02545e18295172900360058bbf050a2ec45da81e5012600345e5834b04121fb43d287f9006638c41cd8bc3052a0a5c5ca8bcf012a19741204033977e2ec40068bcb0696090c1138bb908220a145da81e5001608243f587a1103a0e2c39b80930ffe0b9436587ed0f4a1fe441c861303d222dc10082d100520124028804d0c4e2e545e68b9f1bc20254715845504820e642eb8df9086214bc5e9400d8c2607a4006803304020b34024893480672f441138bb9050a2efc0198093176a2ec4005865f01221e843ff8052812307943f587f70416001c1204033844e10745dc400d80162efc142822717622ed40f28093177200345e8865f006608241058df3068e001c5cd82410fee1fe43d087a50ffe2204048841717862ea414b83a703a2027c20587630d5502465e8822701262ee4029c6d505c900ce1428bb517a2197c0f28093044e2ee43f587ed0f421e943ff87f9048202545ca829505322f0c04f841705c900360058227177e0a145d88bb503ca024c1218bb9001a0d1c10487ed0f4a1fe41668b9b012e090432e8bcf052e0a645e18b950246105c07a8936801b0a145da81e5001a38c4019823b012100ce0f48285044e2ed40f2800d1c620e641868131173e2efc0498bb9048219745e7829705322f0c5ca8033082e014c1718537015d014e1138bb901ea181a006c00b050a2ec45da87f90f4a1fb46f986068017089c5df828517622ed40f28bb90bb217743118bd10976002c1a38349040a0d2c5dd8bcb01221fdc3fd87a10f521ffc3d38053082e2f0c14a8e2f172a04ac0988095001a00cc5cf4091850a2ed40f280930482025c3034053977e2ec4005834b179612ec3118bd1044e024c5dc82e505c60b345cd80f5172a0a6436c8bce801712ec5d88227177e0a145da81e501262ee40058007012a081c5ca87eb052a0a643d08bc3179e1ffc720400b897607f45d8862317a218842ee85d90baa2efc0058285044e2ed40f2809304862ee40f4809104822eec3fb87f90f421e943ff881d10721fb4103800100a601645cd82cd1796104405882e507160e245cf86cb0e6e05ac09881511bc2009c2968455084a38f2058cbb1050a089c5da81e50126176412087f90f4a1fb4103800900021fdc3d0881d0f8e02445dd8613177e090c5dc841107161ce439b8bd30dea02c438c44bb9762188c5e886210bba17642ea82270c262efc1428bb503ca024c1218bb91c1a00a40248051009a2e5449a8bcd173e0254166809104822f2c5dd87f708220d2c3d087ff103a20e4172838b0d961cdc6f08455086214b42978de517a5002e00881e9001612ea303c2cd173502461428bb1176a079404982430bb2176c12087f90ff608ac3d287a9177e1fb44068750801702441428bb1176a0794121800b177602843fc87fb0f4a1ea43f6880d0c0e176c1158bbf0ea30d2470782068c0f0a14048800b177602843fc87a50fda2ec45da81e504120d2471940a1850a2ed40f280931c6209041ce865d17860a5c5e7400b81220a141138bb1176a07940498e391052002c5e782a30cba02641208b9b0ff6390c6f9400b905238e45e181ff0122007c1428bb1176a079404981e9163e2c8414c8b95113a08241058df3068e002c5cd830d062202841cc8751078a17cc37586f5047a0b345e987fb17a21ea432f88730bc2181c5e6849d1c3a194c34c489d850a2ed40f28093044e2ee40f487eb0fda1e843d287ff0ff238c412083990736197c1868bcb17a20d6c1668bbf1736105c44e48299c722f0c0488285044e2ec45da81e501262ee42ec86210c4609045e887f70ff208ac3d087a5177e1ffc414841705ca0b8c3658e3f179e0a643318b9501ea2e6c07382cd0d922f2c3b1839b06960fe271fc285044e2ed40f280930122176412087f70f421ffc5dc8e39178608ac7208bbe9c73024400f8285044e2ec45da81e501262ee414b8bcf0cba09043fb87f90f421e943ff87ed1c5e0d1c1158209040e2efc311805917a22e6c1668e3e9c5f089c5d88243177207a418683a7179608ac5df84110696282a714c65f17a11e7e3cf800c87bf1d6c1ef489d81ea0b8a142c285044e07a43098201009224d416282c117962274365809f0cd21a6a49acb950126090c1138bb91736048c07a8934913b086c5d8822b177e024c1138bb9082238a2142c227177208ac5df82811786105c1428093113a0b1415e82c1013e2ec45e58e2985ca38d4712489d844e2ee41158bbf05022f0c20b8283172a024c1218b9b024603d444e82e30ffe1e843f58e291c4a01645e58e2f04151e8e3d1800c8127184c1288227177207a40498bc304da387a717c62305862f42712c1e306960824103862300b22f441628b9a812709440f4809300520802049c251044e2ee40f48093179e09c470f4e219c6a0ba2049c0931c272e54404c1ab17511f26296852f179a12b62128309895e111a058c52d027d024e1288dcf173e)) (q (ReplayFast.packedGroup 6 0x46c0f9409383de024c5e1823b02561f7c44982a905262ed2154c2ab0051024e04983e4841f07bc10782a904760e6a154c02905562ed4154839b90122f0a154c20f051e04ac3ef889305271fdc01482b71c52002c5d681e1056a090404b8b9a841f00a40488bbf00162eb41cc83b5074e2ed45e1832b04b604ac08dc7df11261fdc1ce4029841e0a4c1c68b9500162eb458f8b21032e20245e1827504b62f3c5da83c10712046c1078293071a2e540498091177e002c5d681e1075a02745e180cd065600a40258bcd0c1611341544293841e0e640488bbf00162eb40f08b1f16420a4c5da821d176202d444987df06be0cc4199832b173e2f4c5e1830907620ebc0fb83618c1618145e68bcf009e12746ef435f80162eb40f0812b03e60c245e14293841e2f2c0498091177e002c5d683ad17860cac20689ee841f2f2c049821d176238140f78091177e0d2c147800b175a078411d812b0fbe224c3f5820f1c4a2ed211dc00b04762eb2147c091177e002c5d6833106662e7c5e981fb83de37da09acbd11736197c13d409583de0c32049c09517620ac45cd81fb176a025c04a8bb101222efc0058bad026a2f0c19582af012504ae0058bad03c204aa049c25100162eb40f08bcb073608f43fd87f7111e224c3f1809303ea2e543028293179d04d60fd8bb504a2002c5d681e105220a3c5e78b950c0a197401a8361048102560fd8bb504a202445df800b175a025415a8b9b012e016409a833106660cac5cf8bd317861bd41af413580b2078409a820b0baa17640fa844704f504d60f087eb0fda224c44a87df0ff207d42eb827a812b002c5d6825103c22f2c1a5809517860cac10788930fbe04ae0fa812b03e618145e98135179d0256128800b175a0784148828f179e02545ca427f910a209a13dc097048107ee13e8b9504f62f0c128827f179e1d740058bad03c2181401a8091177e2f0c19581fb0fc6223c4128deb07c10aa615482ab176238945e5444d8fd6224c3ef81f8841f1fac3fb820e888f38543ef440f83de1bd418843f390ca20fa1c6c00b175a0974139838c87d3183434c43df9bfa1f7a1cec00b175a078415b838b9c5208fa1c4c4a1096216ba1b0c7fb111e1f8c0fb40958cba025472480928487127c2d74091845e024211dc27304b609d45ca8bb5179e0274334823a841f0e6c11f823d0bb2001c107423b84fa093a100c44d004d02be04b80ae8123088404840af80162eb413381e10482090c32f839b1c5a2f42048cbb900162eb40f0809111261f7c0578bc306ba080411d81f686bf04c40f7800b175a07846e68313068e0e641d68207176a1fb4713823c8403002c5d6860917a61bd4100435d83de002c5d6825104d2094c1358b95176a2f3c04e8e1684031804100430980162eb411dc039006a2e7c0d88b94815f07bc0058bad03c20f2c133812b17a61bd4057823b179e18140fa81f71bc600a401e80351b9a04c45e68b950c3614e40a88719034a374a11dc1ef0dea02bc0058bad03c22c7c5908615026a07cc0fb8de30c1637345e68361084a013c29c839c826b18540058bad005200f401c8035179a2e7c5ca84250a720c22095c1e10c120ce40fa409197622ee404887f70fd6002c5d681e1068e08ec10385d90c46001c02c8bd1173604d4120812a826b002c5d6825302570b145da409197622ee40f7800b175a024418683110dea2f4c1af800b175a18241cc81e1016a2ed41da83ad17962f0c207833903ea1f8c447882507bd02d63fb87eb047e08f42ec8007041502463fb8bb1177207bc0058bad03c2007c0098025025604d40998131173e00e405a835d061e179c2f986eb0df21bdc37a8bd30c120cf40fc87e30fca223c442887b0f9622341c48091049e0e2c5e18289179e0fa43ac870c87d32c7c590852d0a5e2f341cec46508890e2e0058bad067a18241c58bcf0ec237ec344438b80162eb419e8039163e2c8409f852d0a5e2f3424e84468123002c5d6803903c20cf430481f90fca22143e587f70fd62ee45da8091047e09043118007012a025c5e88207172a2e6c1c5839d053e1f2409f439d80162eb401c81e1067a18240fc87e3111e21ec14d8bcf0db21d646e8438b859a2f2c1f489ee8713002c5d6825104a6093c5da435d80162eb41ae835f84ce094c1c6435d8732002c5d68b9f0072078411f8bb5076a0eb45e58bc31bc6103c14281f2816b002c5d68131173e00e43fb87eb17622ee40f085d70bb20824105800700b22e6c05a839904862ed41da83ad17962f0c6f18267081e07e4142c7e3111e20941ee424383c2094c11e40b582622e7c00f8bb903de0c3c2f386f90dee1bd45e98243179e002c5d6833d00162eb401c81e10bae07e43f1888f0f761f8444a88010cb22c8405a8bb50cbe094c5e8823d059a2f2c1f483f30ede287205ac00b175a00e4160824f05162f2c1288289172a2f0c20780b505ca123436586988487197432d8bb5058a2f4211dc00b175a07841a3835d04122ec2049c09500162eb401a81e10fbe024c12085d71b9502be1af81330621024e0498bb10ff21e943f687df00162eb401a8bcb015e2f3c102c6051b9502be0058bad03c202bc5e986151b961754104834d06962eec5df86f504031cf438a40b18b0615aa057c00b175a18246e540938fbe002c5d6803501262eec0578dcb0016) (q (ReplayFast.packedGroup 6 0x10ba218c421086110ce210843283eb07840fa44c38b8e130a29ac5230a6914c62918530839b172c0e641c58b9607120e5c5cb039517262e487668993171c26444c78b8e131a260c5c7098113162e384c483f307840fc4815906e20523d9c88f0f65178644a85e08f4722543d1483b912a20ea3f0c8950fc1217644a88788f8b22243e2455191221542408c89110211bbe44b86ee9097225c42e482d912e212a2ccc8990b31207e44c881e88fb20b423e4861905a221a420c82d10811ed643287b49057221441547cb910a1f2a3cfc8930f3d217e449887e8f83224c3e046ef91161bba2f0c8710bc11666430859890bb218c2cc455190be1542423c85d0aa111f6423847c841b078c1064b2182b2071e2e581c6963f15ec2e9c5c50ba527d600f83128977160c2df84ba93e706440ec815d03a90a3e2e7828e850b0e4c142430d83de0c3209ac525026927be2e78dd4887f109421f4445884a111237dc5290df504de29581368a8314942a0453d8a4a14f2245c4290915110621284408887109422144d18b9a1342229c42708a5093e0f6824e89a7173426944cf8b9a133a26ac5cd09a9135e2e684d68eeb173c3ba476d8b9e1db23b8c5cf0ee100360068bba862707bc189431583de0c52188c1ef06210c3e0f7830e932b07bc6e6493582c2374a0eac5d103a91dbe2e7876e8ee7173c3b9453f8e5e14fa05ac1ed016923160f68dfe916f009c1af815b0305227609c81b883af030c0de41d38ba2075a06ec5d101ba02e4085802702c6074a44dc5c3018606e22eec1550bb9111e2e78407088d0a3e398828e906b04ec41a4845908a27d2446c5c1017e053c0dc48738172009a437c5cd089615aa42cc335067a346a42bc729082121463c889f2909b0c2c22f484593ee1e344f848438b9605540e347dd912221121c5c7dd0716107a40bc409102d20fe2e786b90eda15940718760907317440768dd68a67148c29948358e0e0afa419c72d07261d02414c7290e81209e0aa8170815f173c05746078896181a412c86f10b1208644c884c903b14fc14548178b9e205a40cc635106512ee29284ba8257149409548178d761dc2406c5590ad21d02405c5cf0e521dba1b5c47f0b5d0da61b4856906d520260aa82be8ff3030c09447f7810201dc01347eb831e1faa3f7c5251c111fae1ab83a3102e1f8e44b88208fab148c21685308fa31b043e6c72f0e6217fa3e4c5251c0d1ea644d87a7911221423d2c06b02e51e86390837911891d8628684d48ea315340b7472b80d605ba386c57709fa174a35bccd919d20ccc65446a191222062344c86b0c6b22443e846338e561c9c2ff46078d72133a2efc15707e217721c6c38d0fa917762bd85c5031e11940e345d78e9a1d2c2ff453f8a521d2c37d453b8a4a16fc29f45378a4a14fa25dc4350a7512c606185c30a1211fc25944a182b20d72223c167088d127e292853a861b04c418644658f9a05c2226c15506b9111e0ed89948823173c20486bb0ee50a2e321828a87c31b0436285fe877f183c38d439d8d661adc2ff439b8b1a06121c6c89910cd0a162c6828481bb059406e42bf8aea148c15f438b90de20d2057c3fd015d0d860c787470b96056418083f10746208444b87d7038d0d7e0a48143004d0d762e583eb031e071a1a1c30106850c2e42b889710850c2618083a2857f14d40b882a990ae225c3e7429382ba0612147c6270ed90a2e39485cf0c6e17fc3a686b30ed90a160b08184847f1494388866d0bfd08f643787dc84771f5444c882e841f16143a041f7807a07da09ac5830b8214f2095c5bf086a14f208dc6350c6615aa057c74f0e661dba04fc5d50bae1aaa049c2510d3502463f78765111e220c355402984a20f92006c091001600a411a809317960034147809f06be1f7c44987f700162eb40f082bb05920b1c09a8bb4813f00a45dc800b175a099c1ae8bc2812702445df802917721044006828f00162eb40f781e1015e2ed415e82bf1736024c5ca80b5179e027c302826b05ca014c0fa4093801a0a3c0058bad0052024c5dc40b58cd20274145824e815f02445df802917721044006828f00162eb4129835f0fbe1f8444988950fee200417282e3016a0b2c5cd80af01ea384c5e140b597721b545e8409384d203d41af82e300a70efc3f0400d81222efc0058bad00522ee41cc8093179610440068bb5075a2f0c1958267050a046a006c02917720e640058bad03c2094c029812b1786046c3ef88930fee02d411e8bb1012e0032095c093179600a45dc800b175a094c0488bbf08220e640f08b1f16420ec41d7812b06be1f7c3f08893112a1fdc4008e2b06160b945ca8bcf0d960e24350412b80522ee40058bad04a602445df81e1163e2c841988333173e2f4c184812b03ee1f7c44987f71c560c2c11f8b95179e19641c4829b03e7185434f412b80162eb458f8b2106c1014e0498bcb00522ee40058bad04a602445df8411073207845e8865f047e1fe444a880100a5046e0488bbf00162eb4195812a81270e640488bbf00162eb40148bb903c20ed41d38bb51786094c195812b0fbe224c3fb838b01222efc0058bad00522ee45e1832b176a094c09587df1126078416480b5176100a60488bbf00162eb4014809306560a3c1d38bc28127002c5d6820f172a00d401481e101260e641da838d176a) (ReplayFast.packedGroup 6 0x3a9616080669ceb1dec54b4b8b80b239d25a8c25316a12cfe5c58b7b04d62d4259ecb39167e094c59e4b4596722d141358b3e941328043c48a089d47063c4214ea18fce1ed40364e9f96321e245854e9d897e258274dc8f31d331dec4714e9780be01741694e958efa2c42596c0d5165928ae1fa8a2a9d2319741204e878b9e3a447438b1b0f122c3a748c5cf156e2aa43c08ab29d07173c74a8e911d061e545864e918b9e1e4c7484e958ef21df47414e938cb61a12748c79115553a3e079805500d91c2e1ef88468ddb1824376870a9d1b015c7404e8b8f3a1e1c3c98b129d13015c1064e878b9e1e0c742c79b0f1e2c4a423c0591d011bbe37788469d07173c5588aaf0ef62a92740c623041539fe34785fe9cfb219c704c56f1c1139ee01a80a086ab0cb41988d2c86a70d542a783529cf300bc6e54e779c061a1273ac2e71c6a082a739c0c1036d39c622484e3098539be2b4876d05921dba735ce6b191e34741928d909cdb0cc418d8d049cd739ac64383311a2939ae18c831b18d139a673483310636345a734cd1f064a364a733c6630d3111c62388611008a111244dc5430a9a174c1c681c6911b170c06581be8887052c2e085870a7a14dc30d888d0372226c05c8443011222dc0c14e65982e342413b8d829cc701143088471088539860a5853c9cbf398472f8c0d04be2ffa72fc2651cbd39866178d2904ba358a697cd2f04c209cc6804d2f981e096c6004d0b9a163984697826f1a453986133826b1b65342e6858d8904ea35f25d6c56f175938b62b78e2c9cbf09dc67e481584a6096412b8d111b26070460f434590b620541a24e5d980634d41388d0e99f333e472e825f04ba308a72ecd1704ca2fea67ccd5719f209dc6044c839906397468c833518c5397619983311915320e6cb8c83067a344272dce5b17f6094c6094e5b84ba095c6824e59981235241348cf89caf131472ac58f0ba5394e3b887730e62175a728c04d00a214f2727c5c1093d39361f386a313dd39262838e489c971b1c4f74e318dea185438a4879861e1be437b876e8acf1c5430d853c89ab135426985670b56074a095c583025516862e0814f10f1020e3e6877280f306540c9808300f2009a0e0c0491c6106de0db85a103811fe628887f89c931ae423f84cf0c76191c2b28dfa9bcb175c3e8c76f0fa21dc206ec125024e02fc06e40df88a2037c268436187a60d82439c0bf10e521966f2842e8333066443247a18996147211ec7a1047a2e6a0b2c5a90ee1058e0b281629c831a8c3b647a182b21e8215fc13b057d38a60c9848b0b5d206e0c98094847b08f440d41cd9c5207323d0c3f10f41204e60e825d1aa50d0e40983429c7338e47248e411a9a09cc6034e4984a609a41338c0c9c83096c12e8c169c7338e46848bf904c233da71cce3917ee09b467e4e3f84a609ac1338d629c7b096c12f8d829c73095c12a8bfe9c67094c1348c10825f04bc0b44e2f809a269630e8e22901316cc40445738af215ca2c0c0cb054d11960aa8465108515ce2b9858113492bf62dc85348c5318ac314856a934715bc2ba85711345269e4d3857b15f9334e30e8718904b38bc412832319a538c630c82991c4505c60ab81709c5f33a47178cd68a6710b429945bb8dea265215fc5bb057d38be18f8cb299a70ce4652482599a60c9c6544247848e0f12409c82510250d0e1e983429c4f389c40044398a22030c09141358872053c09a4e2d871a382215fc1570e120afa715c6550a4138a644784c6857f0ddc15f4e258276387e1bb81709c2f10a42d74e138d761dca707c6bb13dd38262d985d29c0f1ae42674e059bde2e6a6ffc6270bad37ee2eb876c9bf3012471146418c8219342ff4df78cc617fa5cac0d5172a13126f5c0d50389379642087e89bc7114c2b54de18e8e16625d4cba90389120e24184b89bbf1bcc38a4dd78e9e1dd26eac44b099d374e0af81829ba301f40af8bca8df71c9c37d4dcd8aae15a40c14bd381aa0722074c0df004d03960e980e501d2009a5e8c395010e06025e7c7290ed92f3632585fe979716341ca8186977f187c43e4bbb8d461dca5dcc569031121b63d3886c976b05740c44bad975a14d25d8c533175b376443485d2975315342614b9f89ba21625cdc3f1031e2c8245bc15f116d2e562ca81c493ef159426b41d5880e07523a8c04b0885118e2b481d482df04ec0b789f088c3118c230852f0ea127c62dd813b0e1214d244cc5a90971225e32a864b0885225602e808e88031004449c74f0edd22463b7876d07ce1a8c0e584c5111f1e9c3ed488b82760afa444c4810bfd100e20188628d6b026c0664485890a1ad4267430b861614c2443c0bd090612ca442c449098521fe30a869a909b16e4216884d0a6521e605f81c082c7058c013471d8c36110a38bc71d0bce1c5a175cdcb00a60baa438c595098521960b1813685531844221416f855205ba431c21106e12116028861f1c451d863b0884490b311dc2604851893216ba3b0c6510ec227c241bc041008a14f2030c0610ad51d9e21d849e8ec321444fb423f8e1e08fa06ec1db01b9181e19d88588a17142c303470d8b9a1d82183c5c50e1907de30581f684f7078c13d41c98b960722103c1e3040d079e0f38306860b079c182420b83c6082a104c1e3041109060f28240848b0794122442f8842)))) (q (q (ReplayFast.packedGroup 6 0x13ac5408a9708fe142a0b9c78d0f3608f450d413f8f021e6c3cb878d0e6e07747a38ed1133e3a1c4778aaf156e28dc1bf83c31516170c0618513027e065c3a781730a4a16bc24082fd0f9a1a4421d84b485fb1e343c0879b07422ada0b9c78d0f362a8450d8a13101104fe3cd878d0f2e2abc28980c3146e1c844cf837f132e1e0455b88ed11e223bc39b8ed10af2295411e8b9b07e2177c3ec87db027218d435087a702e60d5c1ac8069005a0c0c02b8459154204fc09587c715021e7c17e8e4902462a5c067847b1ce111662bc878d0f36267c51b837f132e29545cd87d90c6a05cc39083f1031e1e5c55785cb0a4638b42a884590ca62a021e1cf470f1a07743cd8a370f022adc3cb8aaf0e6e267c41a8f450742155c3978ef7034a069c397874f0b82065c0df899507fe0f0a7a2c5b514aa2e6c6f788671e8a2c7a41acf470f361e3451b81dd133e0dfc4cb8aa1106a286a42cc4810f9912ce42c84b2901304ec4044f478f021e6c3c68f47156d112e225870c9e8f1e6c3cb878d092e2aba7a2c4ef09ba2a0454b883f0b52142a79dc4fb1e75036606c835e9e8713a453b4f41889e15aa779c4f51de53cfe29f839c9773155c5dc4ed39da61dba79ecec711cd3cee2718a929e73097c65e4f37805e18140fc4b7f809e2dfa79ac27719993cce11a86471c453cc643087f48e3b14f438e8536871b0e347514f2f82b20fb40e54a2d87de28b24c1c51113051c3607186bd0e193cb61ff89ee9e57137c5484dd38c2e185424f4bd38d761db22f6c5ed0d35208e2d581bc902320444114a2b8cee3adc13282711a95265e0aa8159132d041e08381c88ff31ccc202876e8b07063c5e944758136122a221c2110e6610141b8443d886a39821c1c3e3070506562218587029639840ca8193087a009c3fb8dd28403156c2d7407b886a160c100807b08e90bbe04482ef0ff1260e0628128870f170c1c1c0cb03790df61be8383070e260a1fbc3f71455223e06a8477111d0a0e14180e89e5320dc0c34f2787c606fa790c58b03ba052c09a807f1cc210947904f25885a36f2739c3e31ce53c866ee84428f77390c3dd4e3d889238f2447c1cb111e3c82791c67309153c8627084c29e3f15743b6427d9aea09f46ad4e0f87fe383a100c42704011f0e1c2837f1415125e39984051c2502b627c80ad0cfa125a083c7c3020d3c76399876c8e8b1d143a38a568caf183432b4f198b3e3c6242cc5ab037d166623b88210b32151c42c4f1b9e36293c1f78a6a9e370fac1fa8aaa8bd717ac2fd87149e3316b40df4f179b560cdc69044878852121c1af46298c52195a771cee306bd2efe0288bbe887f184421f4efd809a3bf278ac13106253c4e334824e9e23155c2ac836e9e1f11ac1544f0d809a0542785c5e50be61c52784c1551bd53c1e7348c9118d63c1618c8c889e071ccc3b94f018b9e231404e85af0e9a093a77fc6f51de137862e58de09dfb18647114efb81c611ba074c09d0199036e06d80e89ddb17043f7c7ef1dd9114622884d69df31af407184d28163173422580b09def17042b3c5670f9103ae07580269deb187c6fc4ef389ba2a4a778c61d0e293bbe26984d708961482776ce1d0a813bae27789549daf161c76b418382962bf441b81829dd3065c06083e3037928b61f683eb1459390638f8e40906b16e441a414f828e053c0134ee78c76191c2eb4ee59a1a269c6a8424787fe1d3c1234a139dca1c143818a129dcb286c3838aa0848f065c1f182469dc7065405d81bc9dc3093c2f28e229c53109c293856a803f007c2958e288eeb0acc157877495fb39842c3871d1dad22de2ac88b6868b0d1457e413782b604da76fc59f0b5a06e2054c195090e02a276ecbe517b609ac5ef4edb83de07ac1b74ed98aba14a4189836e8afb11d4308887c88bf13e427a84df12bd0c2e29185b9109501d62be85bd085a1c0c185845e80e701cc00080749bc3063c6f0438f880a1ccc0b0838f10c501fe0af807f03053b5e0a587c88a6716e4299444383ba110a0b7c57502dd38f62b8884c975b16cc5d64355866a0d524d3c2531c7911f62b989a68847108c23e4ecf8b9e3b3a5bfc61b16fd221e2e1888683ab059c0ea49f18aea27c2285c5cf0a1507de0f081f6976315bc2d98bb09dab06440ec81ba9da71cc439785d7073a1dc2058c52501610a4e0ec82929da33b443ca878d11d53b46479879b12493b3e29384270b1a1ca42b54ecd91be1e544844ecb9b4e309c2498da29d9335a46c582551b7d075e2e181d69d8f109421485c30186144c2594ec58b0a393a761c5c31d8539862e08e609d87109421480c309713b0628884b29d7f320c649831918d9145628a8eb89d7b07c472f82751a5d0eee1dd85ae9d7704ec6494ead8e663ab25e9c3f517a539862c38e609d73109421380890b1611d275bcc15185209646054eab9d561e743c888f30bfd3ad62c28eb38b8214f2758c5850a793abe2c68527084e1cb4756c1610ad538b671681c69d5717fc4718793122d399e62a832718a12f3673386990cca1db25bfc53908890e861ff8892873f0e842cb839e96cf18fc5e64b518c4e19ac2ff401980322d445b3826716912d4612a8b5080332dec5a6825b16bd003e007801901992cfe59f8eab04ce09d45bf4eab969a09bc5ac44ad8096185c2564ea989e629ea753c21106dd) (q (ReplayFast.packedGroup 6 0x2fe413c8e648a9309bc57b45459a1a30041368d2888b332cc628852f1959046e08d8de286fb0df44c741cb8a4a072a058c86f0162072e294871a8393072c0e4854d0a9e16542cb84c90f5217221abc4eb1c0e0d5c0b9c86702e510c609d84308027004c00883ad0502093c2f98312887b03c42698a7b09fe2a92211cc8d19260ce463243f78dc21db21d2c13f0f86194441a436d94661e4451b41c782c21cb40e341c594a21e4452a412f8e661b1c202877281a304bc06884eb09fa14040e287951c9a193c562430786ea107a0e2ca770c9e2a4a068c12f038a03443ca86511c99071e1c98eda81a30c1c0e283f70c8a04bc246843d01a2219c704863881a3063c3948def103e2e6c0e481c7145e03440a98549072610141b68a9705fe16dc3a38de1074a0e8c33083d5084510f639483e7152e1e447098a92860f2ffc0e28a5d17fe07143ca8a4a838b04bc1fb87290c8a03540e28307031e0fac0e485cb06b20d5c43386a31c121e543ce876d08b210f476689070d4911663288ace860f071406a864517fe11642e588671c1205cc3ca8359060d11660e2812f07ee1ca45ff83e70f2a1e743b986bb14d90c1e52c843d14c1071606a812f07ee1ca43228785031e07142e581c910ce0d641ab8e090d461db418388df11ba1a9453c43078b86398421e858b084a2a0446a87910bae18dc53e41c58f0a063c06a812f07ee1ca432283e707e20c1c3b986a306ae07142a285d30b6e116451b47858c8a2ffc1838e09149a10f452a89f714910c1e09783f70e520c1c43346a58c9218f42eb4639951e10f454b89f714ed0fde1fb812f0c721e243ce865115e5108e21187fd048118e654c87850ca22a4a1f7c3ef07ea0fac54c43ef94960fbc52f458394ae1a9452843f781aa191409785831c120fdc31c817306b21d9c21e88630f121e54583486395421dec551476795aa1dec3ca8a828c730fd41f583f108b228e21fbc5831c120354322812f17fe0fdc22c817306b218e4327843d106a1e2453143f79c1203545ff83f702e60d6431c843d14c629343be8a608c73296c3bd8ad482e7072c0e4854502e5160e06a8645025e219c6f785cb07ce18e40c78b9b0b060fac0e28a3902a61cb41c988628c73219c2e5812f0c8a2ffc22c83f68a871d04263c60f1cad11661c9872d07ce058443143f7945a0fdc52b43578fb60d5c3d38543098d0c1e06a8def1042172c1f387730d461162097c13f025e13ac183412f827e04bc183ca950f2a2bd2097c767031e191409f80d5025e172c0e4886706b2382444887951c2d04be3b386390c8a04fc1f58ab30b6e04bc7048307112104be1f583f1146a1ccc1f380d510ce37bc410812f0a9a2eec263476797fe04fc529879514dd18e63228bff027e29c431c84eb0ecd18e609f86388ecf04fc6f8876710ce38241ac8ad30f122242538ca710f12294a3e1c7c30f2a2c6a3b3c0d5031e160c3b381c89be337bc2c185cb0ecf0fac55a412f831e07141ae8df080c7018c097458b8e2216143b345338ae214ca03fc58b00fd11862bf8460909b139442649f78b6e0c1a2bbc9f70ee50d662bb84fd01aa0d62322c0f10c8939c624086749caf1bd438d4b0589d6381c73e4ad3960a10f45694891953e10f453f43038f3a25ca0e6c76f07ce035427583030a8a150c44885950399385e581843d15a10d6622483589c0f13ac2e54dd7832e0f8c4464bff9c0e375c5ff813f0742385a72acb010f3a2a82726caf10f3a2a5a70bc86d0f3a2c52703ce0f1baf2ffc6eb88350f121e7458c4dd7827e2ffc3288b1a95ab2a043c48ad498870e041bb8a3696372acc3c48b1a97ff1e5409f8bff1c1e21b41d0c72907412ffe3bd87950f2204fc55886510f852f661ff8dd697531aec5e74b958c3a1c6a57bc27117fd04c60988f0c944b184c6e74a1d874e0dc24cbc6150e35265621484250971264e5ec80ff188523c62958529062123b63ca8a2490e3267c3c8899a90db2acc3c88aac90b32ad43c28aac906b20d455b8791156120d63c2877b155d202650e877b14351f1e3bd899e8f872ad4390c77b156519160e181de8c732bdc3bd8af48bbf177c79d8a7c8bbf13ec7a1453b8b0a14ea2e5c8211bde03540e581c90a9a21c21bcc7c3130a0de44c945798c8a15e223dc0c108f5163e37e8ed7142515e631c85fe8a17149c70b45059bba16ba269c4d3127a140453e447f897212d423f851e87a30f4452a44d389fa13ec4a344c581c61424261c47f09a511ee0cb8f26840311fc10084d686d717341b540eb81ce03aa22ccb950a9a131a21dc5c301961a5c153861f09710f0e23f85051ba90dfe1ff87d086b31f6c6f787a710ce395426143038eda1dbc35183e706ae07242c885950ba621b426242fd89d616d42e988671bde20841ac413f8f361e5c3c68aaf0f021e6c3c6813f156d05ce2c885d2827f05cc057813f0f361e342bc87370386252c0ef8ed1146e056417e8a8b0b6a13dc2e9886706fe2a5c35c8f2c85fb1d3c2e781970b860bf454b847f04020c0a17ec5c3015e28dc0ac88ef0e9e173c0cb84eb01aa0dfc43382fd0ba62a842c785251cc222442d7843b10b10dfe06a8def1042072c7268b9486b311dc06a8ba886af1f6c6f787a710ce395a181c47f0a0e381a0b9c79b0f1a29543c687810f362adc0b98497146d0bf62d98e09060e) (ReplayFast.packedGroup 6 0x1e6c50341e594121e543be8a02827b16d42e941178c1a1b7434d410f874e0c3a016c2510cee04f44c5825904ca07941128a83166e2ce455f8ca317d22b4c65681b5034606c462883e5005a0eac1d38243194a045c061831b174206040b689870cfe2642016c677027a2a0c55f825107ca0e644c5826517d2089412c8ca315a6079465681b118a2068c0da8b39166e197422c83b1048603c408b810f174230dc02a816d005a025c12287fb0f6601b222cc13d150632ac33b8abf04a20f944c5826517d2089456981b118a2068c65283c906362374209880914290c162528f0e847305b40168070844b07944c5826504b204f412882250471090e02582430d6908961128cc91dea2fb20f2c98b04ca096409e825103ca08e411287cb17d908e61178ca283cb296c0348a571316096409e8a8319462b4c547818103ca087464f41e584ca2fa4018842b084231440b681e5194a08e465984590a820cd44c442398c1e1bd40da854e83cb04b418d81e500ae0d2410387ed1c221e8c11c8304951f04f4541898b04ca2fa40d88a569507262c1328677158a29e612887ca94b7262c12c8a5b045a089c5d24a5b827a262c12c8ca304622e822a0c1b50a81295e4c5825904c604f433b8abf044e331a4c6c251108909060968240931704f4650822704a204f4650867714b6295c3e5c0491c1904f612f826b197204f41188ba28dcf11b40a0ca43011d04f612f827717d619dc5418141027a29e20a0c26b04be08bc65c413d83e22b4c1988f370fce1ed43f287cb027201a40c0816d00721b9c09e825f04ee2fac33b826b197200e4198816d1e6e1f943e587e71546050454787b508aa26342528cc1043a32d402b898b09fa01b24c6c25f04ee2fac154c04b0551050629781408dcf2b4c0b68331027201a40c08f370fce1ed41f9803904be09dc5f5826b1972181433b821d196a015c038806d15e62b544318cc10dce263433d899095e711543d484a5198213f44c5413d80e2002409e4ad5951e32b2569cca704be32ea562c22714ad2afe6508cb104c632a2551ccc504be33ca547cced04be32fa541ca8304ea3ce2541ccc304b6339253cc1b118a529c655f8a750f2a2aea531c5f30c2a0f9438d85c1032e3912530c5f30e35297e30e82510b0a388c2e08e5094bb29745f5825317d1297613482571941296e52d827104ca32e252dccc304ae333252bcbed17e609645f54a4d8f1e2ba245bc3eb031e22da521cafd088106e62e081b89477058c2b54a338b1a0e540c4481d8e522072514c79514511716511878f142915de2e28b9f1c82154220fc729112505960b2857688031ca4200423b8e1e1c441f0412b883e08ec226410980d604ac20e8108945b04e42ee48b787021fde09d84648737290c5198795147502fe2c680b9017e22dc03b87f706be056c1cd48b7916e06220cac1951e422bf21c1c5c30705277e2e18823097109ee6fe8e151be6176413d42018b9a170c100486d89de38222a1c72d072616342a1479790da1e343cb8aae8e0f3b3c47a47038e0e1c0a4eec529062507560c881d48707065c1c149b981820a8248dc91f0f1e246a4dbc40913e526d638389b68e071c0c4dc47078e0e27ac38489dc8e0f1c1438389de8e071c0c4da4a138b9e3ab2030c15f00c127ee4fd8ca28bdb099467b45e38bc617b24fdccb904ba2fb24fbca1315662a7c3848a18828f04e42bf8146934f27dc71f89a71a9927de6848d2904b233f2303c6270cc63aaa211c4230c0e3c5a4b3c3391a212596191856282ff05fc18e83331a2505fe68d83271b1d05de0bf81770ad5250e33f867913f5212e4b289428a8f1f5c3ed884b0f4e151c264496592ca259a145c28b0e962f3a4b2c79512c9241e1ba838b164120de41b871c91bb1d3c1f248d585ca200c721884691231ca43b94835906a3164674833519b120d641a8c57065e317241ac32d0676337a3bcc835154a2aac3bc8aa890df18442224863891e116c217477f8c1a024a281c6cf097e140a370c325065232ca330c79513f9191632286610dc21e5c3bf8aaa90b33b443fec8e3122e1e3c489470b8e1607e23d2c6d50db61b646e446b99d52251203ac44900e90c7e3fe86b90f4a0ce418f8c8a8ffb1ff442c8d2d0652344a42cc321067634623fecc6318ce0c8c63647a58d7232141938c988d730cf419b83251b3518e672f8d2f04f2098c5fb44d58da23a4a21ac6cf1d2500ee01d8039007a325201dcc67007634921bdc609067a00e40fc4241869218e2003c7f50ffa082c003824082e316b40e9414f88121b1c07684d4828f0dec0b841358d721f346fd412b8afe1e9203dc511026a04ac21a8887028e01ec0a7481f86b6025200bc023002e0332010c021002a03323d4c61b0ea11e162c485208e67183c39d87148c8b191439987870f3a2c42399cb090f122c5a370cded0cc31e0c3cc879b1619191642c8aa68c7337f43e98e890bb6079a2e4c6f5061d06560ee81948a9310bc41d87ec8863182c3f0883b086207e22a2c5490a89165e338824e8ac7158c68c8d9b0656365a2b1c5631a5a0c646d54563862e0c7c6904505830206240a4855f0ac6057c282450b8ba20644285458b8b1a1d022a7c71b1d621c522a6cc65065234822a4c5490a9a099c1348c2e8a9b152460d82731cc9152613a827704d6305a2a2c5450a92))) (q (ReplayFast.packedGroup 6 0x9846c1486594563adc12b8d5c90c728ac6bc485790ae09a413882571a01215e4298c0104a6303a429c25904d62fda424c26904e22d5a2b1c56315191f2e30a81ca8f0313f42808abc8ec31cdc3b087cb0f0221223eac5710fa921364f1879513d51c863e58721156921263bb8aa88e431c84553484394f629fc09f89bc904f2b443ca8ac89013202427c84f512a520264a7850115751dae2b2876b099d1f2e3b087890f061df45874563949a2b9a211c9770efa25e21aac13f0f361e344e3417f88461f2c1aa8c67066632620aec15d02fe158a3feca89150a1e34545415d92ca05723f5c47f0a411f2e211835506560cbc63643bd83ee08146dc43bb877a0eea281c6ed08b620f442985028cc319843e58d0704ae33ea3e5c26904ba352a3e2ca5d13f50dfe3a7837e886300e421841838b82060a34cc4490d3114c601e85308eab00ac74745418e9a1502376c60310c50d5e19386ec821303541ab407b821201ea31cc52b0c7115163058544812f096404b46b580261ad208bc663022d043e1ad810e8e671bc43994707814e3c8a177c1dd05dd03760ed80dc8307161c0c146998ae2213231cc55f1db1151601e8432854f151415345b798de09745ef42a7854e07922ccc41505c915360b680708a63182c43281f6812f025c748451584d609c45f4450b9a3e09c45fe44958bca2982223cc6117b631ac13881e4888713744b0442599de124c67543a597c62f9c18e8be08617181473c4169864a0c2a0b2c62305ca38d4104402588121b1c0768164803b009400e87370ff9009600e87371da100760b4801d119e0e9448c83ff02d200744678025074a107c48c43a582d2238c4048169804a05a400e88cd0f2a234a1acc5bf1d6105a61d0816911e61dec47a40259226007446888eb06b2249c707802486b31e24475410981861092012c91b0f261e64492401d803a042400e80250f361ff2084ced1122500964718ed1003b042400e8025074a111c47985b7114e1fac2758b1f10ce37bc1ac88cb173622bc42b81090bea17e42fe85f10bd205ca1acc39108860d640a988af031e37aa223c10911c50e963f58109003a00941d28e99021223ca1d2c8ab1232232449484eb073217d42fc85b70eaa2c7c43388691bde37644f8890b0b82142c45a818f1e110bf63e58c83063a0c9c2a64025874a04242fa85f90bfa17c42f4889f11ea0bf408488e311b216d43f5849511ae138c00e88a70b8e23cc3a38025115e063c58f88671bde166442186a307ce2242012c4950e52111c208810911960e6401285f9062a23cc46c87eb11c6235c27185f50bd2239c34c85170cf2367418088be892b04242fa85f90bfa17c42f48494884b109421485c31d8112563278172874b042474d416783ca3af431c415d8ac604f44b3817e827b158c197817e8047068471d401d803a04f408487eb11c6227c01188af02ba23ca011c8e309d610940c7815907e238b473088de803b04f42c681090fd6149c2138023003a238c44f88cb14263abc0b388af01de0e94596413d821204f43f5430b8662334209ec8f30bea17e42fe85f10bd204f446c82fd9d563cf20b9ceab11cd05760ae877b0e0d04f623b88e309ba10942fa85f90bfa17c42f48e6111be1dec755870711ce057428a88af11ae16f4291842d0ae237844248855092a1d64298410982121e8c328890e821305cc3ca88b302121e541f5818f0f121e7409e82fd1c5a054c7678651124104f63f584d909c613ac09e88f91d72228a17ec4251cc22422084c795021222a20b9c795021205a4454815d1d9d05a63ca8789125104260b487890f2a24a40b487950bf217f42f485f50be2042475587290822247a0b4c9170bf217f42f485f50be20424755890f0efa215c48c413d8fd6138c32788fa821304f43ca88b1027a1e4c3ca87eb121e042432788f709ce136c4508ec711f9042609e87930f2a1fac4878827123211343ed87c50fb218d43eb818f0e8e05ac011801d02d223f476380ef1142077c06a81091876143c47b41698e52173c2e38477061624142c2849702d104f6459844d1bde219c0c783eb0bea17e42fe85f10bd23aac0b587eb0046007448b891f0af604f447f8ec701de229406a8172827b137409e4173922e03c427582fd02e6077c47f88fb0a1e30ea413c78910131df448b410982aa035408447fb87220d623f5c8db12021e54481453d8b0e14f23e5cc831d7e0c6c1928d2082cf1cb42e881671c511e8e2fc85fd0bd217d42f88eaa8d63196c30286831c0639e2357cbfd1816097c61445d98d5e176435847618ec21f0c58847619d0a2adc3c68aaa8e57187472b46b585020eb477046b38b8606f233ac1571c3d198660a8bfd04a6302a0f1c1e30c4621d232ece69192115fe2d7849b0d69100e0ed81d6879316143e4435982ce1cb42014225870204ec413411b8afe1caa032c0650235062e0c583c882e703541ac8e0702e5079611281e4848b01ac5de42439c0607da112c2430ec2089432882448ba7183c1d545418d6619d20b4c01d004a05a471443438e1204ec4f8837706850eae39488911bfe1dba121c3ab048609143b042438a82090c3b045418d7622ec45c828a88cb063c23244598aea22da1d8c3010fd50eae3ca8760848b0914500879d140909163c9866083cb07943b042438f2a1e3c4ff42259402) (q (ReplayFast.packedGroup 6 0x902022c5290a5615742af8313143a0c42020c009168e184c01a8049052a388a01acb65002a2d740048b470b4e169429485250a56157c2a98035078a0f1c188834706c60d6c5ad8b63082e010459381bf027208340268151163a06240ee80ff0542212c1978045128a2dac5d6845b014108362d385250a56166c021815102f206f20dfcb650a5614a42d285a7006a0f1c18883c506b60abc020c009168e08b40048b47009200545ae8b63082e14942958b1d0082054459a816d065a2612020c55f0aa6061c0d28188806b14a42958313006a00245a3855d0abe083410d836e806b14a4295831316c22d940048b470a4a00d4593804900820c5c190832316c62cd41338b72808314a4295831316c200d45938009168e079c5b28009168e07045b7821b16b60d243ae8a0e806b14a4295831316c22d940048b47006a2c7410c822916b62d8c1a48317002a02ac5ae8b6504da169c2cd8041037d00d6294852b06262d845b28009168e00d45ad8273042e0a82157c59b037d0a8600a8b5d01fe01a40558b6500122d1c2d3859b16c6105c0df85250a56157c2a9804d02a206240ee893684e700245a38317042e2d8a01acb650a5214ac1898b61006a0d241068b6284cf05441ca8cd2841b00241158b46806b00245a3803503cf08ac5b140a1802a2d7407f802b00ae00245a381e900de1ebc3d88dfd1076083474686210baa2dc421780a104e5011600a8009168e07a429485270a4a2efc70c88450c821a3c1514035802a2d7420b8317141500560048227168d002600a800904662d8a00ac01503ce2d7200acb1d005e00245b180450fbe37f400a826716e1005658e82af16da041401780450fce1ed42928627006a02840f5801516b6015c037845508b621bc5b54035963a0abc5b6802f008a1f9c1f982d9006a07c4292855b0aa62dbc15086ed16d618440258445019615f2157cb1d005e01143f088010fca1ee41598455055e1b7c17a8b2f01f200d412882e305ce0ac4313800916c6195c05087370e7a07bc3c98b7306ae2d8217ac2b3055e1b7c22a84cb05ea147a159cb1d005e01143f387b504fe2cbc1598b2701fe01bc02b8b5b05960aba159cb1d005e01143f387b504fe2cbc08882b3055e1b7c3d042af963a0abc5b842b3806a094415942f582262cea159c48d094a14c45b542b18db22dba157c02f008a1f7c6fe800916c6099e746822116b5011601a825100122d8c6e58609008a2dca103c627014100d601a81e7801208bc5b1411f8ec21c8202cc2b70edd011629485250c1e1cf438c403596ba07941348b2703ce2d9413381e4801300245ad805916ca047c5ae841704ce00d43f08801008a0b8a050c5290a4e18346fb404596ba01145978b65082e0b2c17286d516e1011607c8206806b047c5ae805916ca099c02280a103ea00d43028b6e806b149401e803516d612b4593411f80b22d940048b5b055e2da420685a70b4a0f142af82b103a62cbc2ad85a30566135c5b8855d0eea0bd408f87651391047e1f783f5167612fc06a8b6d023e253217aca4b1376160c06a82f5127509fe02a80f900dd09ce2498b6e80b300245ad8059040f088c58e40738542079202cc6d3166a01140048b5b03d60dcc29485270a4a157c2a9806902da061c4c4805916e60dec29787e716d61ed4316821d0c222d7410385ff04e62c9c07f826900e6260422a868f087d09ce5ae81f116de09ac1508980840f1494025886f060a11545b6810500e5016602c8b2703cf06ac59d40598f962dbc0048b5b03e202ac13b81e5043a0a82022c32b06621d545b2400986e6080c004804506560c640f3863916ca0e9c5b04045801214941b887e70f6a011430586050c122dac5b78b73095a11c45938b1d006a015c2ed806f00da11540b68b7f166901160048045056a0dc402c834916c2002429483470a560c541d38b6507321f9413f8206808b0dc4004805906922d8429483470a560c541d38b6507321f9413f8045040f2d7420b826707b901161b8804516d600f4597870b16e20adc004405986e21f7c6fe80090412081c311805916e20b3459740418082149c292852b0b3622f40a889ed02f201f477140458fce1ed43de80090a4a15345938035008a1f4c5b2827311422c7402b85db00de1154220848d016d228629284708fa7153459385251146002402b85db11421d5659a86d3834e2cea2edc0f30bb501160048045009e2c7459a805702da22843aa85db81fe2cbc15a8b5c8a9b1f9c3da8525009611c44378b1d08aa00bc02b854d0bb62cd2300c04b06090dc63e986010c12072c5b9400984060dcc292855d0abe0dc45b4834b03ce00243f687e1114a182c3028b6b16de12b45938e7b04a209a45ae86e507361a7408b84a316e21b4c5b648a580121fb43f0855d06e6157c101837103ce1f4e0fc8039006a2cd459385db834a2cea004c55d06e6157c101837103ce2da41a5852500121f4c3ef85db041a17540fc803d005e2dac451c4711639176e292800100ae07e458e860b08e22daa0f3c31911e22d82004cb69069608245b4834b0bb6228c5b081e70012081a451c55d06e6157c101837111e12286017833102da3a840fc450381f6123c281489f8c46211c79886ac90eb0954617486984a209646e78bdc84c309844348c0704c6305a434c27904ca3532130cc1b1aa2) (ReplayFast.packedGroup 6 0x8344658d3919ea350c18587e1100200dc2cc8c3f119b0b0469e48cb8c8e1944329863b04a21b2c300820d03da08843c088c9116e092c46388b4919334246928d1b187a03e4018803700aa05b640187b300da05b463381a51951231e08e8c39117a331a45bc02f1b72368c6bf8c490c0a107445b48bf9aea05b466381a518f922f60fb88bb8fc2200401b48b9883a36a245bc0f905d522d628c811f10b204d23c0c2bd04191526305803d00ae116c2a48e808d5b09ac302843510ee21ec6fe8e011d02000410242c985920c82312c0011b9514c624785308aeb15d430bc4f70f01110e221895c86d73a3479886ac806f03e41734035806e09c4249803506d515d62ba84f51dd515d64ae84fb129d089630b8750841715d4112405b8c4a016c10548ab89e2256a33cc36115510a861508a4e8cbb19e4585865d15bd19e645589fd0cf227e2459c5e71c3522c60168c5a915f00b467248ab8cf619fc56d48a998020c9c61148a7914e19ec33e8a8a914f2abc33f8a868a6f29f42168a868453161c11485368e13285c3848a9c914b047c5858e0f14d107fe0ff81e491471e3c4f2465f8cbe228602b88898c46082c79886aa90a71e643fbc78f16151ab631186ac820f041c4da45038062140a3bcc27110a504f61b9813c8ddb1f1c3bc436b89260daa1f8c0310dd90ec61f883b08e0715d43fb40bf83ba02fa303c60d0c0d041e39b870281ab035408342298dea08a243ac4bf113d1cd620480828b9b173439a8f4082e3102435d80e102e10bde17b81e48fa3109c21483668107020c3e8486587da241a0c5c753031617fa431c01d0a1a09ba31cc63903c90c0e3ca830290af14fc1f04145828a04da422c8450f3a1e54571484595b61e4c56f484186ca2bec3c98afe89a3134400e48338f26288a2e9c5d314c91f9634a81e485f30be40f247d58faa1df43c48ade8fab2b843ca8ae88f6f1df43db44b7896e1df43c48a3e8f6f1e244d644b7948e1e5452044b593661e544d744378f6e12d425b843711111f4e07684c28f8f3a2c74f87950efa2c323dfc795144d1ede34b8e7e8ee71e544b547718f262c3a0b8c7730ee215a40b8415b8036056c6f1429f8f6e336212ac29f04a91ee61bd80728f6f107466347b18f2a25fa3d7c6d71b010a4614881e487c31b1c00e83e08f43175c5e747758c960eaa1a5cd751afa0d2c69c42ed85da0792390c79312d9174e3c98a68838f173c0e38eaf080a174c0df42738e4209ca3b0c79d0f2a26c23aac79313591c863ce87198f2a27a2139c27313c91b4e3ce879514d91b261cd86b78f3a1e4c51f46af855e2a6a0c4c15f0311197633e81e48caf143477c4639928619f4580462f8e5218345e646219dde147217ac2f51da50226044898286cf135c00e42af86ce1e54157436796061e6c55043659caa1e543c88a9c80cb0d941b380648c131e2451445ed93421f1c4cc45db98f635ec1948d6c86e30dc46ae86af04ba347a2eac651023d0ace15988c68b4f2fec68282711a2d166e72d8e5889970fd42654583823a32a22afc4290abd15f66548cbd04a6331a137c4270852133c00e425583ca269c2be858304aa09bc68045839a1a098c67b457d934e38fc13a8ee484f309840f2426d8afa09b460a826f185109b613c826d1af115f66ba8c2704e2369a2b9c5b90fa9157e213855f0039098613085730afa095c43a457d8ae6358c1368c0e8ae709bc1388259181915be19a8cb28abf1434268455b805a33722a6c02d0aa615346664553805a330a2a6c253196114562a68515196209a45f9454d99463cd45f6437b90ae0dea297c25718f2320418e8c7a8a4f09c46a4450b8a1631cc6af83291aa9142e2858c7706363562285c335063a31c2265cc7518de09c45ee44ad9aa630441388d6a893f096461a43f587ea095c1328c7e87eb2f7c12c8be480270fd40098e2288fb2194431437b86f611f413b85ec88fb2fe412f8c0688a7300c12b8d0288833c1432e443f96b209c45a644258b2e16ba20bc417084a31ec1928d6c884b0cc418c8c78882f341c7368c60881b142c68343f58bca179c4fa824e87df18746fc4339885a13bc5d8432f85b2041407c899286571adc1958339065e329a195ccdf065632ca1eeccaf19b60c6466a43c58b7e161424f439d861e172437b858a86f7215c6868d5104ba306a1b8c6af04ca09dc67d436b8c0600dc2174363805a2fcc661825d19610d5e2df836a865b16142b54323884a2fc2190c01d1bca1b2204bc25901f2025c71382e6862f11f42b9856f0aea26aa041c74b0e9a0f84041431599ca1d64674430597921d645e242fb83d607b416842f58e961d341ce808285671e3446042b186c20e6a157c78d153d0a5e14b815c85430c0451842818b0a0a0214ec791149d0a5e0bd831e8513183c40642818c22183c24f427b85f60792139c79313c1099e11d8f02848318bc22942298b0e159a10cc78f1479085e14e8e3903c9083614f89a703c9079e29589dc837f1634419415185120792050c7590d05013614081e4808b09ec3db40418b4a3c7a00ac29703c900260048b47045a00245a3801503cd00d642087bf016d005658e8009168e00d41b98045166a0104593821b00290116292852b0abe154c0268151034e062200acb5b00ae00ac00a8b5d01fe0dcc01a816d00da1ebc0228b610636))))) (q (q (q (ReplayFast.packedGroup 6 0x158c1538017093612a4025848d1a12360c6c2865b0d9a01b4038812d188212946bf84210c5a12346848d831b0a196c366806d04a22ddc5bd820d054e027406482bb1a161d9402a811101a504b6213836682231794307824f1b0e27bc3ac897a81a707b40b585af0426377202ac055005e07845bb8b7b013a331c0d2816d18fa165c1e08d6f064a04b479b87df10be1e7c06985d880e3360c366806f8cb6083415e80911a7101b63028e770615012e4658017054e1294246804b03ca011c037806d1a52349461e865b0c0603e40388cf50c463a343f687f51bfa217443087ff0d021aac3be82e880e334a415384a51a4a180c24680c31a52196c0f2820d03da0aec6858765082a0ba43ff880110be21742ec8681097a1d6400e8d2d0c1e020c4a6406d83ca0a9c252848d005e09ac46b8db900aa03e430580711a863a3438587ed0fe620ec3da806c80e30a9c25281e504d636e4246860b01f201540f2826b005e083415382bb1a16105417488031c0220f43d981f900db10cc036813b11b101be0f2804711961364106806f1a520af432d809119e901be0f2804711960834017826b17122e146dc860b057a350c74683bd0fda20ec217845708ba3a343f8882b019e0794153809d05820244685865908f21a9c20a824f110a0e6442783fb07f205641a885508097160400b40318c0a135200bc20d054e005c018804b03ca01bc6c08d831b0a1b3c32d887501223102037c2a7002e00c402581e500ae232c0238e8d0fe61ed4037826b0cb6349c43a8071187901be6df8d29020a00bc037845508b60aa46dc407183ca083432d80908097015c37482a7041a08dc128804b1b0234246c18d850d9e00bc185865b0c0a1ac431187df0fce1fa43ac885f07e61ed43d58d8707e210d46bf82a90066115463e806f047213dc270827d0d521cf43bb8b088097015c465804b1b8637046958105005e0c2c3f383f30f6a0fc40378dbb08aa0aa2025ce8d0fda37f43f087ff05ce0414693830b1b7d00c6153801700d208340188d811a122dec6c18d851a7218b40388251057a310402585031afd01c60178d8106161f9c1f987b507e235fc1548455057a310402a80fb00dd00c61538017041a01c40f288bd057a18b40f28b3f00d20a9c106804b044200c2025c26f013a184402582a910fa05ac074846f0a4a049c383816c80e3232c153801704a201c445d82eb1b8634ac110811085d7094415380c104420baa1adc10501f2312a175c8cb054e005c374820d04fe22dc08882a91b7e313423781051d3909fe61e8d1b1a4e03ec20e89468223232c153820d005e22dc302830b05521f9c22a87b504fe3114625841d020a0baa038c25111960a9c00b80711b8637046958d450c0a041401782eb044222e2038c2a7002e1ba41068251119609bc0f680c1057a33d46a18d41005e181435881050eb20bac4ae8d470efa1e3c247860f12ea25c439d8d3f0ea21a943b640479b8609ac695403785ea047a00bc01700ae1804106803703ca2cfc0888d091afe360c6c286cd0cb60d6c6208847113e1fb43f984bd0f6a007438384230ac600bc074851b008e115463e843100e1108e04e863b0c8e05ac5bb816d198d0d6e0888d831b0a196c36681e5041a024631182c11d1a0244685416d835a06742d7416b83da1d4c2cb4111919607940348203046a1804088816b0ca2195439e816d189a370c6948db91b8a00bc305870b067a23620b6c26b02da12f42c1851a82d7079402b8423189a370c6948db901f2211c017860b0fe637f438587b50ffe01b4174816b082a0e5c6858ce506b606946cc8325192d108e0f2826b1a5630f432d86231d1a03e43fa8dfd10c21ffc35582e90ec61e0c654811d0845044608883bd097a1464329851c877b0794106816d1b863a343fa88610bb20b043b28d0a82db09ac69580538cb60daa01bc0570c02094401b8d091b0a00bc1de87df1bfa3a0201bc251118e1b6412888c702da23246278d2b006e00bc02983bc91933a343f68dfd0fc21ffc18580371879231e6e18d291d1a00bc1ef83bc82db09440b68d251a56180c32d86231d1a22fe3f687f51bfa217443087ff0da31a0c355877d05c905b6128820d005e0ef43ef87e11bfa20047468599058236d200bc6d103ca22f400b8601041a088415e80311b0635d415d8d0b0826229a018c8cb117e349461e8d1b006205b245fc1e511b6235a45ec8d319e91b461288017119a22f469c8d431a8a1b4445d48bd8c02083411088bd1a1234a469586d1119122f630088b71afe31046c18d850d9a231c02a86011afe22fc22a8520916f232c45b88bd05762342466c20d119a0af467a48cd84a21804106802f077a1f8440087811a72350c6a286d11199232e36c86d51b85005e00b8cf50c0234940188d090d96083415e8221187a346c0b6c05501f210740b682e8802f232c0f288d303ca1b2c300820d0ca2191c11082bd11ae236c6c18d851aea0aec68587650826005c2b1c11d198d005e0f6801701062adc33f856291b700bc0f280f904d6369c6dc841d0c160ba44018e0103f20cc446ccc97034a339246bcc4104d63132469cd3904d6350a45dcd3919ea350c61f88bb061523466248c41188e233e0fb80530b3102866c18d851b0e196c05048bf83ee1f9c3da802f04fe22fc03848cd8b322332465c2510d96) (q (ReplayFast.packedGroup 6 0x1ddc1828d471b8e197c6b3404780920334128804b1196285c3098049155e011c32a889714fa015402d899b00d62f1c5de8baf06ee059202dcafd0e361bb43798bce80ab3b1454e87090a6e36f2023c8cb155e184c55680471bd21ccc6ef876c80970124066861304a21ba4329863b0ca2180402481e9007a011c5598a1b1502012c4cf83850489012e5408a8b15fa163c7928aa0808f232c1828315034a06b43f789f71a8e371c71b8e8c807b3c2c45a403b807625dc3cd896c80771e3c3b94039929625243c689448067086c00040319d92002c62580971ac1005e4a38a8709ee2a92002cbbd188a369c04b8d5a8003083400b80011b0636145db865b0d9a0014128803100661ba46c080391882130c25f8875117a087c15d8d751a16104c54940399b063614366865b041a0b0415e8d0b1a721d9431186ab1106390c1048233069500ce1288031091a0a9c01f8d831b0a34243028b77041a0464252849b095235fc01e819f1a1200f42108d830d9a181432d81e116ea2de410682bd058234e468586230eca1aac44188811c02390c41e8df510ba07e402d8209085e1514340834d069e0d442b8870104fd00c6153803f041a03a408a8cc6800b000400b8bb7054e079400286e91b02032c6c18d850d9a196c68482a70062310443a82231a7100c6366810b0072398c6bf4005854e005c0008bb71b063614366865b1a1200c40028c410c02088c6bf816b1a7100c6302848d094a1a141218d7e800b005c0008bb700ba0a9c08c803f1b0636143668d090c0a1b9c6bf81f70fd21eac05082130002005c5db82a7007e046402e820d0dce35fc2108d091b0618146c2865b057a11cc3078d39112a19440f18afd1c8d000600b82a7041a232c01d826f0dd200040028033008e00c45a78d2700aa130c61e80fd097e030c4b040318066011c10682a7002e00ec3748001000a09bc465826b170e36fc02a80310186012a02ac251054e00fc0f6805d0b8637741608d0b0eca105455889ef1e0100ce1538071000100c66df80fd1899001604f80708003005c10682a700020944088809f022a32a41358ce4800300ec37488cb002e0a9c10681e5000234a45d580c1007e34ac32d8d2700de30f407e84bf10ea25744b08cf5091e11bc02f81411a49000601d86e911960a9c0008033000a370c6e08c4f00620454673403181fa25742478054800b00ec00080331196088c0028dbf1a86313431180fd171500160368e630cb600c40028d3f10ea3122036c6051a82188c03681f71cc636da019c2a70dd2232c08580331b86370401c80559cc636ea01cc48f0a62257427e8ada8067083446587811cc600cc6dc81f70fc220042cc82c11b6500ce1608054800b18140fb848f01a63502000c03b1196005c5e18bc5178e00145cc80fd097e0b9c40187ff1c021f0410280010006035a002c017119600ec5e18bc5178e00143c08bae800b181432d81e10c461ab4036848f040a07d45e08001000a00e47408b9d0fda00cc42e85e117921bfc341403b854e00ec04882a7007612a424d88cb002e08341108251167e09f45d5823904462d3c04e82d70776165c0b68ca884730834153809d04a22d3c11c427f8eae1bba13ec2a70952126c25288cb041a09ac5c38bc51b7200fc08c803d0c1609f40cfc22311ae2cfc128809d117a0b5c38583bb0b2e093c2bf85e50be6067c6f3854f063d09f610682a7013a09441358b870473046401f84a90582342c3b2841504720b0402e8119007e07b4239851f11ce2ac46ee8e4b1e0108e602e85070a1e03bc4f9889484430a9c038803a806300c443b887b1bfa38040fb82051a7e0004740403b9196005c153803b1a56011c5e386011b7607dc3f0880105ca10741198da8842711cc290403b802e0a9c01d811d02322e9a01dc017041a0a9c01d811183ca03a401f809f975609ac5e2403b9196005c128803b1756027c61e822319ea235420e82331a35027e01d8d290cb60944465820d00df0af467a86230582348c3b285990d562184403403b84a2232c00b82a700de180404f8111007631346dc816b908e0f7c0fb403b8c461804302806d03ee081401d81a519c104465d78d3f03ee1f8440082e5083a08cc69d409f8c02088c5e081f70fc22004172841d04422ef2037c2511196083403787811a860b046d987650b32200c3ff8e011c86217c740809f0c4901be10682a7002e031c12888cb0cb6181415e82c100aa10ac037862300da081400088bf1d010156302805481a7188c036406f9a7e2ebc2368a431129015602a862300da07dc1028db10002166471a8e8080db196c3ef87e90fc2217c3d588010da1015669f88cf1a7900be3288716802f0a9c00b802f0dd20154061848d1a12360c6c28d810d9e196c03680d300de360a069cd831b0a36043678c4101f6012a02ac017054e0154048c04700e3032c0f24055802e0a9c061802f00aa349c694865b041a0a9c00b88cb019607940388cf510ea024461e407191961ba41068221057a09fa02ac2a7002e030c01782a7002e1ba446580cb03ca09ac6df8105041a012c15e82c11a86342c74684151c41012e46b84c31d3900be02582a7002e36142468d091b06196c366806d00e231042528d7f0842181401781e100aa34e431188470e161fb441d85e108661bac380852d077e361a02ac04b054e) (ReplayFast.packedGroup 6 0x28431386130dda1ca436380970d820f84190809f059a310432a822b045a2edc04880c91c3236046bf80fb0dae005c0618164802f042c00b80c103ca18e4453842d02c50446755806e8217211454340ff908a2a1c54587911509005e00b85210f5d005e70e85211afe005c6c040e58ece2b2a01ec6510dda194410682c3054e027433780a10282107c36286c7049e0c84065851d1b0219245614017802e123c4224007800a000401e8d830142015c32286d71b02216431380e50c26175c36380830586027c00380c10186079432e879d114d001e5bb8b7b0a3a170c0038cc681cb360c02b864510b21b5c6c080a1041a0a9c36382c301061934064c5170186147a05ecd751a720d246b740b781f63102050c1e903da083204bc6c7003a07b416183aa81231c3c107403381420242002c00101ae00142e18033012e030c76182a7016e027a05cc2731389025e01985c3012e0a9c04f8995016f07a416186ed0e52020c3b7861f1131025e05e80cb00661bb41d086c70d82093c1068097021602ce32a851e812f032c37681e502ca0b6c55288af03d200741d080bd019206740d280d1138a1cd420487fb016e073c07285e7061e0662019c03301860462019c6ed0d8e1b143608033054e027c0f482c302d500ce06581e500ae0b7c01c400581ae000407f8005022100c606081e4800b1b1c00286d90db636fc32a8516800b02cc0a0822b033e02cc04f86c101721b1c245814103d200cc0e8822d003a027c06081e5012e07a42e78127006200140b6841d0d4a177c55241d18d8e00741668774833f02cc0a081e90cde0b0c36386c502d7184c1904163959e1e545634141841a0a9c337809d01820e8412740b38282058c037816503d21954325822d0a4202cc1d5416592d20c0c4a341638db21b6c7158dbe8283083433781ed05861b1c362864b0641044600080d701fe044408cc119054d04763ce87968223044408cc22b00ae1b646d3841d0f2e2a9c08ac78b15510446106809d0cde07b402b88590db21b6c6df81110182093c363837f0c9a145a088c6c70a39042e36c86db1b7d03fe06b86ec81f339d454c40e9929624dc49c82bf1255035e328803c81a7174451d40b782c6074a01ec03d000100ee0d680b6807300ec01c40b788ea05b2059c2cd00a1028608280ff1859025e5c382590011015602a8ba680a30d6c5e180fd173100f635d811e800f0124065819d0afd00060288007000200f46c18d850d9a1bb45e7806f0e961d340f48b6680df239c02ec91f0f2a243a02dc38d163d015e02e802b16121e5458a40518ca200f201ac7d5006900f600080071b0608b45db821b1a72015c6c2865b0d9a047c3b18888800f00041158006800702cc00180b6806f2a744cd8aaf057e285a015c79b10a5001e0038001006e01bc01586ed0c26170c4ca81e9007900ae0008007006e01bc04f848d1196017420e826d1b52017420e8c270c2607a4116821b00b62ef469d80f1005500de04b809f0dd2001c283801d000208b430985c303d2086c3288037023e173c773876d0ad215742b287cd090212e42d780511d4a377204bc007000201be30980cb1bf101b60ac83b080b7191402d885900da0b040414007800208b4003405f8ece29ea029c7950f122ba201aca8b151a1dec5424007806a195432980010456086c02980f1000e232c04b846b00be107402e4035800e014c0788001043608ac70e805f083a184c46581e9006a194431f88e70f421bb201ac00700a603c4000821b0456387402f841d119600d402e405f80be2ef201ac6e909b2014c2868863000238743098007013e07a401a8139083a047c773876d0aae1f3439787151c9e01bc39c8a9f15122a5471e8a7e80df01bc03ac24b03c900d637484d900a614340008e1d0456001c01a405f984e09b46d48ecb1a7600ae0158e8d0f7602da01ac0f1036e3c640ee81db023e1db478e85571d66017c421841d0069017e18b811f00be034c03a8aa701422b72069caa901422b7a03ac78f150a2a6c03a8a9080bf0abc704852310ce21ac410835500be10743ca8ecb15c9017e4ce8a89152a28d40ab84490aed00d66138da7006a368a029c0070002086c115805f0ca2195470e805281232e4c081800a80a7232c04880d300a6041407f84bd0a3630b2069c95d128e028620e8eca81232e4c5e28bbd178210742498a8680a703fc6188c2f00a63012036c06d172603d45cc405f8002001c465805f0122025a04fc2a304f1025e115805d083a21146138da709223692048c001000e017c11588cb0a420174235841d1d96211202fc22b0436184c329863b0ca2017a036c0f901fe2f5a02fc6e903d2017c0fe81e500da098202fc1e900bd01be61982711b8901b645a8859023e1464338867305ea1db42b282c109ad017e3748f330546092c45a4007800e08b40004007800e000430980c11bf101763cb8aa4806703040f2811d053e229c6724007806600040248283000e0b4a02dc97312d21e344b84055820a338a025c72f0ed9001e1158006808f07440ef40078132001a01ec63f0f41001e0248283019a094401e88cb083a2ef46d48da71a76356c32f865b0c463a34003877d06d637f43d586830ffe1a1c30182e709c2368c7878da4807b01243098283119607a40238947126e1ba4329863b0ca225244a5803d0e0a))) (q (ReplayFast.packedGroup 6 0x12ec31e85110e1e10da102c50113a507e64368ddb0ae507de1998c508007140400141f589d62a4a0f7c5570e5e159a0f5c52506ad078e3c6899e83a72a5c3c68a9482331dec51c40f18b0e0462007c6bb001d037613881d28147028c06e40bd86fa02f2072c0f101c90246393809083c31014133415b8a56056a0e9c8690ef106e63e58a62834b38cc229419d89de24f20ccc1551c59064e0d5837a825f0d9454d40e981d204bc00e418d907e16a432b417989fa13dc53a41678812118c2084165872e02f41b84141872e0df41b8412b87d604aa099c18f0611049e1f181e4823305e441b41118e5a05841c9836e821b055c4454101831e1c0a074c4050105035e0d88284819b19ec33f89d28153092405440519cc2052c02840cb9436310c4cf40bd86f2263a04cc6e119ae0cf4652409789da172a028c4a5037100fe07e8103171d00260808bd4800713d449f40018012000c16582c700a200fc0f580010c1a1b8c13780d680ab047c42c82f480a3000c00482c705962244022c6510dd900fe0e7864480431e544ab4019888625a2004c0090006000410e8223007e1b8c32880510071002617880030446025c04c8045007e157c00181eb0002086c30686510dc6049c00c802100110066328860d0d16015408f400983ca006400080090c1a000c31681eb023e1a7c2eb866702d9023e04784ef09ba29da04bc0030446000404b803e813300fc000868d0d2601142af800303d601542ea40978dc6048a022c03f0dba000201fc03f0fa21bb400181eb0002015c316860d0f4100fe37680030002198c306800f8c6207ac36382c88007026400786bb0002000c007866307d2032c08b4003801e000c15c800300ae028408c8098806705940b383030e41000e04c800f0002000c36386c5059a0b1406682168007000400781170002003c331810d007e04cc0b283e9091a0264051860d00ae02841d586550c0e094439483a10222025c39a8405042e030c11581fd012221bc4258003006628cc0c0815f110e0d7a019c29f01d1000e01f81df073a02f401986db0006350462580451ac104ce086812300ae02640078001022318341168097042d0436086809900ae003c32a86c70a3d0436078809900ae1ca405085cf0002003c331860d0c4e0fa408b8207091a129c284849904a200741908b670bae1cd41bf809707ce10142d78217045a030c0c6822b024202440c981dd012a02f401980030f7a201417382e30f2621043ce8273083a288c38189ac800f1b1c00e81ed000d033633181e90c320c82064c1330129026606686ec807f026401f80c881df170c25940cd80021b7400740a3884e10a4268409981322f5a007c1d1001e028c0e782c103a2028c000800f0cd207b43e88057179e1d2c5b340a383a2003c000810d014603bc34980cc821b000400781d10cd207b43e8810b8c1a0152077c0ef10b20b0444840ef83da0b0472940cd9c1e3c4a064cc4101ee360204ccc1701fa30b201fc10301ea312a019cc05184e0d2461040218cd21a7a007c001001e00cc30c80210dda2f3c33286ed0e9607a431f811116cd00ce328802180ae0674000800f023e00cc431803f0ec61b2c30c81e9045a015401086590d1a079404c82571a6e35944508bb2813330c46028c0d0cbe2e4a010c0211a7100ce064811f0ec60674000800f013200e4365822d0dc600cc010810a813318640f480490532026442c80cd0d160152064c19d05a50306267876b089e37ea01fc0010382003e00781a5042e0b4c0868217018200fa047ca7b09b62a4201fc57d03c9003e0e8803f179e1d2c0008665001e069410b80a10c5e12ac1378b66807f003c02b40219a9a361432f8bb6801f19440e881a5042e000416982d1081200fc007868b0d221a5425584af007221640f2863b0466015401081ef0bf6398438980c90af9003e00081a503a200fc168821705a608cc000840910b2003c349868d007218ec32986e3044a008402a81ef0bf617ac04780c9852e230c456813f1181023e6718ce119ce32dc6548ba70a92066427980c880ab1f340a04021808e0154663400f8132008400780ef0c1a1b8c773869f0eda1594242403f85a2102410b82d3013208d401f8e970c76194c32386e301de023c13781e10d1612bc72481ef0bf639840e941e1813200fc73180cd1cc21a3409a81ef0bf6074e389815d0566230a0e8c5d50dd9069617981a5056a067c0e7c89100ad06960ce82f3033e028408c419f85e61bb20cec2f300ad00265a78b7704a600220ccc7fd09ee23820b5c7630dd9059e4a28791129502de3788ef080a3014405b8bb682833b9c3b6412d8eda39c43e640b7816e360202cc72900b22f3a08ec59f1131042e6028baf02023502050c10b0141030e364836d14610006061800100ae1bb408e81410216046632581190bf210a41f0812c8283030c3768057000202840378118823b0ae415a8890823318fc32583ab056e1e8208aceb50e35015e02b811d022a1dc455341158f320452085c10b0f261e7448a410b91c21e4447740e589fe2022050c91d121a1e54472405f8142017a06bc083023d0326413879b0f1e2b2a00bc0171b7d030e179800081431d9c072877d159900f6292832c80770a940b340179ac2097c69340078586020a002c19d0cda00ea000c0d700020014003803d1b06) (q (ReplayFast.packedGroup 6 0x25e04b86510159025e04b81478f2605aa037c17300dd02b604b878f1d2a025c01487931c1e05aa04bc3e307da2c4c014838307fe0f940b582dd012e0a7c1d587991b120164587409787ca05ac16e83ed017e0aa440c83e3162600a41ff83e513de025c4b6817300ae02b403789ac815b02fc0b9820b15fe08ec2c2807b0f92051c565409787ca05ac16e83e316260e0c014819707da02fc1e582a910ca20bc41885910b2a37bc04b882d015a3cbc5768adf019e1b1c10043e580520e641f18b1307061b2c5d488a487c71d8c08f878707bf19440b543b1926a061e0d38186817f02fc32883b10b8a28821dfc3b11066285213dc03104f604a21ddcedf0ed902fe1d88a15106602fa1d8c3bb077e0ec450c43bf8776286c3c883be87770eec0b986090f3a02fc1e0c6bb05150efe32880be877b0b8c5e94193832615321ddc79b0f7d0ec63c68a1a81e70cbc4c980f31831099630c809284b312b46c68265183909460b587611335092e128824a8027094400941f384a209620f2c25103e502a605481e4811302240f240c5818a07921d5c2510cb90e7612888b2870f0e1c0f2438d84a228921c5c25107dd0e161288446822f094408b41b984a206e21c1c25111b90dfe1c181e486fb09442cb437b84a226921bcc25110fd0dbe6eb81e486db11ec0f2436b88760792177c2ef03c90d9e1288efc86bf3ba40f2435d911a07921adc2511c5d0d5e34781e483fb07f40f2428d851a079214dc29b03c90a5614a81e4850f0a1c0f240c7818e0792124c24903c902ee05d81e486ab1a340f2429f84a21a72140c69703c9093634981e483c309340f241c78b0a07843e4416b82d62c340e389e1050226dc4d44281954a071c4f0829f03ca2c2c05f83d900020f8c532816b161a015c4868409069a202c2cf828115f60d0c3fd839a838f2c2c14f81e5154a02fc1ec800107c629940b58b0d00ae24341b0839b038e26a422c8afb060f03a42e08280838f05ac0e38b0c85530f5c183429f954a0a7c3fb8b08853f02fc55283d700020a1612883e507421bb213cc3eb07160d720a6c6ed0802015a068c0af0dd901862c6839302c2061c14287290b9e14942e08ed7029a0aa4030871101a20b6c2e682e303d500b62ad802d19620cc4458426f853e0c6c152419584f209ba00ec01d032908e600e8238818b007406240eb803a03aa10ec01d0439042e00e810a81830074060412d803a04b21a8c01d1ca5034e00e80d2869f00743d0434d803a1cd20c5c01d03150d2e00e8f3e8693007431942f5803a0bd2041c01d0105078600e81e0865b00741d540db803a036a11dc01d04750c8600e881c863f00741bf428b803a0a2a18ac01d0a0904d600e8134861700742bc4309803a1a92182c01d10e501e600e80788607007477342f1803a2d42175c01d16cd0ba600e864085cf00741af423f803a08fa172c01d0f990b8e00e85d685bf007470542db803a377216bc01d0bfd009e00e802684db09b472e42cb8bbe29ec54884e51549083600e870f0b82374c0b986ed0e5209645e6868f16cd07de0fb820d066215ba106ccdf067a329a0b4c2cb02d20832165cc5518ae0c6462841f783ee3172164c4d3087a2512163c2c716490986285826105790b1e12b8b4c858b166c20b866106320c6c13e4261866a0ca413042bd8a5e0e9215dcb29169209a45af427d98be095c5ed4259803a178c34d85f70cc61e82066c0cd04f9037612c82bb0636037463742bb8a4e302212cc3f504b2099418d8c12857311f415d831b057104562f981151e150ace15982bd1b260ca46d742bd85660cd418d8da0857735c461182571aad0ae61fa8c7485673274644831d19210abe2d38d7104d2308a154c5851d6a1c74233803c84db09b413b8d8d04d209b2011c023087e2c92152c2a518bd0a8e1518d02854b31ac1328bda854734d41328c02853f0a7c19283311cd2097c6aa429f8882097c639831918e10a665a98b550b5d0a5e0d881a70a290a0e2d7860f039509fe5a58849164509f64f4867d13a909e613482771b1a0c9c6b8426f84da22a4193826b182509b661a826b1839099e68a8d33063a3472130c8151ad9092e462809d034606d4212401984c2092c00c84e109d62b6a00cc01904c3117c13084e909da256a130c45f12b2140456b424b95d6110c27b8ad883e706e40f941a5834a204c6874245803a2d9c0b9c0a1048a05cc32888e8848f26e40f24173848a05cc3c688ee8427084c0f24245814205cc3cd87950ca2248a0b9c8e1122a1e3c4888651014102fe05f8a1e81b3091c0f2406f83ba01ba05fc8ed142d01be00e82f1072a021c2c680bf17a2062406c812080bb39cc0f2401d90b200742fa85f90bfa17c42f48173003a1e8c02e401d884e0074386806f04960912037c7a300dd093e20d80008497007428386bd04dd0916122826f0caa19442904245803a1b1c35e86ec848704e41e4419583ba16840ca41d7832e2ffc0eb42398b8208fc3e4416582ae38920a0c14102c908ce0a58ed483ef07dc62b4225864e329a0a6c587029908261988d0e829b053479440c5818a16fc10442218b3a208a072c0e50aea254c455896881cb185c0728ac709e62b6a054c0bb0151062603e8188843f16e4445420589ee0812036c7490e4601b210ec7cd1125084e5ff8382841b329418d8ca68413) (ReplayFast.packedGroup 6 0x84001802b0fca0312010c0030056019404584d90042017c27b84f50146375441c8667009624ca051c021091a0194045808880bf008424680650116136402f80cd10720226034801880bf022c27c816b00d20086001802b00ca1364010808909e613844e58ac1029e017a044c0650006008401584d9052203344b6895309b6257c012877d01c1008627b84ef0041000e032808900061ae427b819c8007022c032806900050226045806500061f941aa8a85127e012c0bc400380f6000c164407b80f6251427c816a80f713dc27a8946800701ec04483c300062a1a044c2a903ea251a03dc16b150a0f0c154406581160a4403280e301462a143f284c505962aa40b980bf024e01ec0448a4f153626641a181c91461028e03280e309b20a440b9802b014627444f287e5028d038e032808b09b20a440b9848d024600ac071816b09e2028c26c82291df6272a071c08b06aa012c0b9829109b205440458065024600ac051829b1396136c07181c68247022c26c815105360a4409f808f01c7038c091822305a504fe032808b09b204fc0b584df1df62a4209fc08b00d30d54025c1730c9e0c2c08f874b0095019604584d9052205cc051806509ba13bc034813f02aa023c0c6805e82ab112c32781d2827f00ac3ca879b109a193c4e7406989de13d426e84d900d200ac4e68efb13b101a627784f509b23bcc77d8a7c80cb05cc14884d9014601943f28069137e03163ca89d480d301943f2808b00562a2c3c68a8902e60a2c01a406582e60a4426c80a3024e022c0a8829b017e05dc0e7812502460b5416981dd00d2094405c802b027e05545578a51155a05bc1b08365150e16141cd8e830a4a03142628064839f02e40718201024e05cc05f802b04322abc528807b05de2a741288343073607263768405039d05de14884d9011613ec274817701c6083401581c8841b13a40b984d901461e744e0417782ee1e740e4c791152d05de261846f14e103e607c850109fa273207cc92d09f624ca067c17703bd022e04586bd041a1bb2045c20d05220ac404580cf006a137407c40cf819e137401a40cf806a00ac26c817309ee1e544b180a313b5022e10682b1006a022c5488aed0efa2bba045c20d024e1a8c26c829b052205cc2708477059e023c5548aab149e25143a285bd0146270c0c78f1b0116033c0e485c70a8d0b3e1488173005603843be896d01462792070c17313ce25bc051c0e101450ac610687e50dd902260ee808885530aa454884ed12890aa628084e9128109e60e384ed019909ce57884eb12e508a609584df038d08660b58ef3150d083630686bb0d8e05cc05f80e9063e0d3410682190452294411bc2b1155d08a605f8229146219e4527422989d22a5c5258361145d08664e189c109d22712106c6c70d7605cc1a6820101060b3426c829b052200ac1068219038e13b4066808b8116048a10cc4e90f2a276a106c71902d5080616581cd805609ca0e3c9d700562a42095c9d100562a1206bc1e7166e2cc41928b40819b24c40158944812f08a438b406f96722ccc1928b4280db229c066802b80da00ac0e6406d812e00ae10c812b01ae00ac05f838100de0fac2ee81390f3a1164036820102e6125c0e38b00825708641c7820081af00ac3b08789092e12d2036c795005700ac06b806f017e05cc095806d08b21f1c183884080db04ac0b5806d0ea904ae328802a81af0734015406d80da035c0b981c300de0e64095840b00560f04061412b80da035c106802b00de0e640b986c9025621e4190420d846e08340b542378056183c39d81730c6e0ef4095420d81ae01b435b412b8256035e015806f0732035c105823704f208c40148651045a183c37a858d02e6395c106807300ea0baa13cc1bf005508de015839302c21cb4753420b872605842c683b08057082c3c7806d147e00ac24b811e8433080c08f420b823e01b451e8203892e015a06bc1ab01ad07360368651018504ae03684b6812f01b404b8219147d025e03687950f362912037c06f04061e543cd806f039a1b4a037c06d012e1e6c3ca812b00dd080632887c6825702bc06186511489025e036806f015e28fc0618651043101be2ea87c680db04ac036806f0f36025c0938795039b1944537412b80da01bc04b81270da501b6037806d012e02fc1ba815907da0f2c180818f09420d8413c87d70fb21f6c3ce87e30d421e9c1d18a0d06a6164c3a1871f0a961c945e9876d0d461b1c72681cd17161322037c201041602fc037823702d604ac1b089ac825701b410087290416063c05f830106ea05641f683cb06c2113409587d70fb21f6c36a86db0fc61a843d383a3141a164c3a1854b09821db43638aec8403082c05f8361040108de03681730781082e04b8127040501be04b812700de080e534878f0f260f7c533406f817e0d8405f8201017e0dd40ac83cb00de19444b6816b05c209e2100c23d161d01b604b8127017e0dd41e5820100da1e243be8a688403025c09380bf040229ac1b08b128403070c1a38097024e102c05f837502b20fb41e587c70f2a29cc180818f04f22e6c16c87d70fb21f6c3f186a10f4e0e7c1d18a0d06a608dc2c9854b04060b3c16880cf0d461af42648af8812f00a410080970f121e543ce820b07422c62105c651040302b404b879b0f8502b602b8e0f0051)))) (q (q (ReplayFast.packedGroup 6 0x47a041c0bf052a06c40d58168807b02fc01e81b10105017e05f87eb08fe017c072808b0632099a0bac0bf034e006a02fc47f00bd05be0d5803c82270a8c089825d04ee35aa090c4ad04b2048424f414f8666053a0b3c99d03c626620b0c999005625f2064c18502c203220a7c3350549028e07280a2827f0acc09f8271029e176a0aec15d082d04fe09f83a480bf02fc29080e500bd0596426879b114503f60b983a911260bd42ab80fd0e2d05760ae8f07081a169c138831b1db90576134826b18520c64157415580520eb40c9415180ca015a0a7c14f066a0c6c6b9414f99020c7463c413f827e309418d8c2a827f0cd41948c1e824302fc12b8271024104f619e85b6826709a4129833d17b904ae0268076824b1bb41d0805682470a1402b41219ad6048463a81a70aa5048619a822b1ab9044e608825f1869011e0898046800f001c3b64023836209fc011411b82ae046a08cc1e903da0952085c59d0b3e042a08ac2e302171504172876c820b02fc1eb80f8820715a40c38bb882030eb401440fd8bce3bda07dcaa114aa04044e340f987b60f4207bc0f715020f4c52440f787b20f3452c40ed84c2142c15e80ed04ae35cc18d8d7a81db09840768c2a81eb069c3e240f385760b1c12e8253165503b613083a506363092041cbf517d20c9c5f7401b8106006a074c3b9076e0e22073c2e70b1a0622033c5550ab2019a00bc01701ce098c13a8cfe81cf35a412d8d3081c718341a440c58c2a12bc06240e18322100a030c14b00c1037620c800080d31d3403440cf84960a1a066c72903dd03060f28002809b06e4001401380260132054c0e7015102062e0823280ef0de4001405183ba020403b82db037606f40a18304800b06b4002404381820d42020c19102cd00fe378871480172fd46788103199d0026004800b007e01445cb400980820022008c35b0022010c067872b172a17cc0668373071602fc30e81e901ba0de415c802907520cb40e840dd8ca2010a067ca5f008500fe01f832f001501b61cd837704a1010e066898d0e2e01b44c6835b0e2e3acc77f80cd06e6084478840118086086c008406d9cc202f2021c677019a0e2c05f835b0c3a03741ad86f5131a033a008c37b00221ad402180cd06e619dc4c6838b06b600a41d4836901c2060473081dd03b206bc38b86510caa11fc03640e1817a0e840e840cd84560332067cb951d6a3bc2066c38b019a11f44c6835b0c3a07a40e880290752045410e40cd86b6263406680cf0052036e707811e819f26341ad8651019900fe197803e819b033414f839d06b2265a066cf0b06f102ce31b82d681330ecc1be408b811604f41b982fd034e3292045c3730115020e0ae82fd034e022c041808b02ba0bf40d38cb28117057417e81a706660c6466b4083863a329203cc791138d01a62e7866d179d018e51b81191461014e05f83cb0265014607e80f71721010607d80f28013264c0828008807b02647338c5c806b145c06d8120804313c453d401b99be089466840158b66267c54084fb001b2c7c34481648007014c001800d06ae0a043f286ed02e6173c18f80e9061a00541cb814b02fa05d438b88570a7e01041748628802b05cc18f80e9061a1cf429f8244801f049401a80328007003402987e50342069c1408151052205cc00d87cb0e66000c37685cf01d20d34007874b05c60bc46ef89970c5618b4028803d00c60b4a001c003001a02fc0d38127003607ec00a83dc8037014c3f28127001a0d5c001801500361bb429f817305d6015a00dc1a1034e3c5437c86ed017e079c2e7800f19e2336c1998cae801f129c428400d80a60a043f281730dda015c006834f042a014c14081730fca1bb4074831f06ae0b94006876d0e960a6c0458057069e01041a685cf0006054400a829105a60c3c2e1862b001e128c08980690a9e033c2c5400f817e02cc39e8020801b014c0b982810fca1bb418f808301d20d5c17285cf00ae000c00a829b0522003c1f086c7059a1da429480790166033437d82ff103e032400d873f0ad609042348439001a03cc01940cd802a000c029828102e61f9437680e9063e0a441ab8083001e01e407080b3817e39ac2e480a280f305cc37683e10a521da436385c30b9e015c24c85af019a215c070823500f202ca070c73d00ad03361d7881a818b1bd42a740a3814631a469983351a39028e0518c9b0666323a051c331067a36b2045c17305ca0eea044cb8106322e0a029c05306aa1b740b986510216047a034c11303bd019640586ec804300846998d15065231a2010c0211b3e0c9464d405f9b2234741938dac80a71bb43178056809719441cb403599962fc407a8c3a803300645544021864e0cf46434019817e293c4cc8a3106862a6a001c08b00ca0084029805f000600d456b801909ce0d540258aba806b04ac26c814f0069000e02f8053000600ac032808b09b21f940b584ff09da01a413c83c3139501a63e9879315d9017e010805300ca028c4ad40538042000c032808b00a6017c28080690fca1e54139406989d613f400c80691571017e029802100ca022c02f808900ca028e3f2803280bf017c3f280a312aa13a44a840a389f6138c4b0405f92b2138c4a740538042000c04584d900be053c07684c300a5017e010800300560194045805f01f20f0c102892e80bf) (q (ReplayFast.packedGroup 6 0x27dc0b387171d75009e0158164803f007c08f81af034e033400381df17a6144c3a58ef11dd9007e08f81af034e0334003853d1dae2f4c30f8dde8027001c115801b000e007c53c8012803f0e34003401b85e61bb400382f3051a0e0c02c8056800f074400f8035000e0be402b4007806a000c01187b90362008c01a80030f72007c0038127036a06ac0d180c700e202ec101805702e60e5c00d8137004e057c03e807f1b9a060c38b83030c8e0d2c3b64035815a007e011801f0072064c01a4039806a0e0c08b8bce806b008c001801f00e606c40d581a3036a02ec03881270156001c0c6803500721b1c5e7874b021e1cf401e403980d2173c0b9848b0b5e00de3a582ea805b10140c6401f85da0e0c02c401b8b9e05cc18780950bce17bc2f986f9026a007a003c01b0006008c00382ed00e5001e011801b000600dc003802d0ca21bb44148655017e01c40d88785014500de17b8246805b006c003801b05da00b2017c4f909ee05aa016c0850046006c0018073034606d401685a30b4a0a0a016c0230036000c039802d034606c40da807102e63ad404887110f5218f416b80690c9e1bb2016c01b0046000c03984c70105006e016801b036206ac060402d8036008c05f87b90cc203cc01b82c5005e00b201bc023003603d2016c1a50252048419a827c8037019400d81ab036200b200dc02900ca008c05f8371003600dc39b803900c610041798113018601b40e6879106ee0132031c0bf00ee0ddc031403980520bcc06840378052008c08f80af0281006e011806506e202fc03781a7035e00e401b801a80df008c1b1402d804600b405f40658dca015c09986ec809b2a9c0048998805f013430a802f025500de0048096805f38c40438e56804700bc01180198372015a007c0c3017e073400c80370f22003c06580fa806f073401b4023805e015c03282c3004601d45e7874b0489019601786ec808b27dc0158106805f1944011807502e6047c18186bb0eda191c172402380520ea401182ad13de067a011c065023e008c0178651008900be0118011052e00ba032c02302e600a41d4889313de1cc4397866f0c1e0b5a017c029004600bc1d4841f01fa015a017c02300ca04040118011005e02fc037815c80ef17b43db84b480df008c39e811e80cb19a42ea8076805f00bc011c023005100be0d8802f035602d40088b45005e06ac0088035019d00be017806f0752027404c80650e2d00be017806f811206c42928011017e00a40da81ab075a183c046870f00de0ea41d6819702e618dc0c5408d80520ea402a4089813a026401483a902a1021e0b980910165008e0438127075a0ecc37d81730112008c334860d01661dfa044c3a9010e107c0cf402381120eb405f8023036205ba011c0890752021c09383ad07661bec20f8173017e06542d3826d0dda0ca43218637070a0b5c33980228113021c09383ad017e0224113822b071a29e409f40898cd21944132405582e6015402b408781b6015a031c4b700c5017e309822b06921d02022c6150cd2024a01ac0d7017d003e0ce899e801316341ca800910520112004c00f0c7e0e540b980351796060414481dd0356194432a8045065a0d3c1718e6f059a0adc36382350a3e00240194035806a19441424035845a08c402f8035010b173c022405f8462049c00183950b1a003c14980bf0dea194420b8f070446073436c811114a208dc4e240358006003c6e88173010a0b6c01a8137004e02ec1248072806b049c001800f1ba205cc04282db011a18fc1ca858d01920c3c18981ab035e1cb42a1807301e2056c175867103d5003e1ca858d02e6069c0d881b3028605240a580e70312017c5198289101a194432a844502e6125438d80770de6120c18a80350a420394052800e80bf06240b98395034e039c0a58143034206cc0d8858d017e021c046805f0ca21d04238822d0c96072c72b84950e3601dc37987b909061fac05380e50b5e022414c405f8e4e1cb418887270ac215740468087072a05cc0de805f0b5e029c24480e30f7106f65ca81bc80bf1c9c0b9865108e21cec175866500bd06261188173072a069c07381430b1a082c5198289101a194432a8227081e05240a58445034e2ed40c481b3036205cc05f84950e3601dc3798483062a121c100851707b906f61ca858d0b1608b408141b9831a1bb20cec02b0f6205820c6c80b0e9622443358244830f08ec1b241858c361c6a0bec3cd02e905de0ba83cd017d05d636985d282d30f4c14e415594a2053e55783d3017d04f607c8a1107aa286a099c60d03e500fe6a782631b01004e00880bf027e004c00880bf08fa00fc265412982520cd41998c608253082464040c58e1e0f2201ac173006a04a2060c029017e03140b481f7036a0302062c0bf02d20eb43e240c1875a055459e80c501810486099813c822702fc0658c43005625fa045c2a1017d00fe19a8120804313d40104039829e044a009c3ad0025006e1378cf8800f022c00181b1023e006c03980390c1e00fc6ef8006807300e40ba808a8037047c01c808b034e02fc0bb801a8073022c093830d1e2a1be43fc811e8017002c01c408b817e022c02b811f05fa049c0be874b092e0c3a0bec0bf00ae0bf43fc830f0dee2f4a0bcc173060505de3078ddf0e660fdc02b408b8c1e015c6ef873317a6) (ReplayFast.packedGroup 6 0x5e002806501721e7403c401580e20b0c013822700a5004e3a5811d007614e40c240058dda015c07f80150c5e001426c802f0066005c009807d0caa0082009c0bf0dda015c39480a1001201d40be83d907ae1d3c0578bd9032e00c435f86c300461bf4016835f00ba018c2d885c10b76037c420801300560784173801e805b1bf4376800902fa02bc061819700ae1ca45ec83d900ea173c05081dd003e055c01681a9047e087c420402d8dda00240be80af0186055c0cb80570e522f641eb80750b9e028411c836d108216c444540238dda015c39480a10e8208bc02f803c802f02fc37680570012005c1d0817c802f001407f807d1de63caa007c6ed00ae1ca40008740800b049400b8004801b04940ba400580320f9c07f800f00462aa44cf85b5024a2954002805b138d001605f802301fe2aa42da800f133e1bb402b80150b9e006405084070322030c00286270019001605f8023024a29543768019080e030c180800f019601f402b862f179e16a43a5830f006e00b4002804703b6188201bcd930d9a365201ac99f1552271c0c78198801b2c7c43586350af6003433a8365027208e2011c125003b01f40088008802f05dc00440058dda015c0508005179e1d3401b40058dda015c317800500b2005c1768022800b1bb400c876900ae005431787290b9e0284113803500b2014c0248043007e00745c686c7000900fe02981ad1b162df401f816d000a026c01884cd01a6077a021c6ed00ae18bc021405985860062021ccef003a332a01ac057001e0e5403680751aed007603686d900f9005637680ff003a02bc06180bf00ae16142c4858d0ada002400a884107b2007c09d86750f9e37642998acb0f3a058a00fc7611359007605f80570b0a1624004817d02aa05a407b812f00ee2aa200ac0570b0a16242c6856d002a01f2007c07d00120494007801182d20efa007c1250dda0064008801d025e01f407f8aa909ea003c52a818f15521a8c2dc80570b1a1bb4394801907ce3824716889b10ce054c0ac882101862e7c0df8a970dfa183c0fc80b11501004602b86ed179e16b42cf801d025e0494317807d00320f9c07f804300b200d400f803b03ba02ac019851d0f4a01843c88a4f13862a440c7801080c300641f38aa91c9a2c144e3405980ae1bb40508009027202fc0b48aa91c9a1a641848a808087015c3768bcf0b520494317801901420024021813d0292050c05480eb08a20b9a021cbcf0b5a16a42cf801f03ba3bbc15a82c100460c243098042803b049403e801907ce03fc02b86ed0142002405f813d02d2016400e814b1dae2aa452a89c7006601ec06285b5031e0184187889b0186056411d888f179e2a5c2d485ad00763bbc0a280c701d501f603e812514a101f60a7800880871484021407783f20cec19c402d80ae1cf4000402b8a5a00641f38009021a030c1fe81d502fa05540b480fa80370e5402b400180ae0e5402b801907ce002403b80bf000218bc07f802b02fa0554554899f14aa13d42da8b1f10ce37bc751800f8812271a000c0bf00ee00641b9801b0002003c015c22b045e00ac1da8022801f00641f3800f0011006e05f807700320f9c02b800901420dcc30681f306ae00b4007c17d001e01c4554899f14aa271c516801a805b1ca42e7874f17b2081c122822f04561bec1da80e9005901de02b80090eb61d74679860d03e618bc05f822b072232cc015833718ba0dfc1864015825e00543c882bf1331005600a8aa88007000c077403f800600fa03ac00301b9005e001801680e7000c070405180060142037c00306b901b6001824e803b000c00e40658006075a031c00304410166001808080ab000c19540538006027a026c0030d65012e00189de808b000c41a4041800605fa01ec003054d00ee0018f188073000c1b5403580063b52016c003042d00ae00188248053000c16f4027800600ea011c00304a9007e00181ba8037000c0db401380060f1a008c4ed01a9003e0018191070d002e00181190dd20c2c28c400180060004092813d000600041e781748013000c0004007809e21ba001c0030dda000c0058011001206341f381270026073400d89c31552293c3a3801f0046003c061808b00a620440034023805a004200fc0030026006c008800902c2063405f8377003d006e001800b0026049c008818d07ce006c00fc4050185006e0048003039a006c011801f017e0d1c1bb8301001e001c702880e8047000c0e680790171007e00181c48037000c4384013802210240c64007800e07c405f83cb06820cfc37e82428023000c02b400b8246000e2ea80070016000c00d80110c320d9c0e0802302e602fc17a8029074e08ac076400b803e194408f80410016194408f8007004605cc35d861302f204b2005c651023e05e4005855717a5002e00580070ca638740098651023e0a5400f8179051e184c01387fd02e6393c05b8f0b0eda04d436f808f0645002e009800703fe004c32880270d5e011438b811f003e001c14a81f1004605cc05f83cb045a002c36f810b02f204b4015828f1e3a1ff418b8115017a16ac44e83448017001c14a801b04f6002a00fc651023e007c35d80350057001c116876d045600aa01ac179023d00ae2ab8102803f001c3098055023e069c00d80bf04061aec204804b017a1ba4013801f0d5e))) (q (ReplayFast.packedGroup 4 0x1bec05f813100a9003609c8011000a00340bd8655002e00541e2812f1346004a00ac00501421bb40068655033601c42e180150a4a01a400d85ef0489006e2e7861104560b8c117849d0079005e3768009017e03640be4015809e001403880191c321114140803d0556009a006c13900221bb43948741041e162c2b68589000e004c0068795028d003637680190812007c03a801907ce077c00a89e508ca003200ac07500320f9c3ce801701721194536401380320f9c002812f00262abc554899f150213ec5d68e0910d61f7431a846100d600cc0398017006a2952009c01907ce0014004875f0eb614d442a885b1bde1eb400981df09620b2c5d6899913863a8c0928a4e80271bb400c800500e6101c01982c901862eb453d811b1331004600280130502004437680a10c7e0d3a008c009002204940bb4011803600543768aa900120e84008401b802a1bb40028013050202843c8879d00360d344e3401b802a1e44376800500e2084c00d86c71c99006e3ce879114aa070c37680190ed21a8c1f380a109d20424019801b006a061a00dc0050b8602842c681dd00a2006c0318314802b002400a8aaf02ee05ac002814d042602e200ac16b0f2a00240028021002a02e2010c009029a055200ac21302a9004e00280710dda00640098015179d) (q (ReplayFast.packedGroup 3 0x1d341a68105000200e40024003892e000c05f800700162acc4e38a37047a2952005c007017e00241e98a4f0f1a294a003c1d10002194405f8009079a0f6400080070f36383c5374007879a0f6436588a4800b093400540038ca2000602b80010dda002405f83d7074203e2000c00106e602fc0028011000e14ec00c83e700120dbc037817d003a064407d8395133d000605f8001000a0044003853b0dda1ca400c80a10e82162c02085891c3207f410d822d0b8601c40018029008e019a000c00700221bb40008045017d001e00886ed001a000400785890b0a001c2c680a1000a01c4026804b0b5a0d5c140828f05ae) (ReplayFast.packedGroup 1 0x20bcc00281d10002383c001400583a2000435d8e0f001205c42048411102e009417d872f0b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22279 : (runProg 6 (evenMask 217) (s22279,get4 s22279 0) p22279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u90 90),(R (R Z5501 u112 112) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1614,Z6942,Z1614,Z1614⟩,Z2522⟩,⟨⟨Z178,Z3820,Z178,Z178⟩,⟨Z1126,(R (R Z5759 u96 96) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1924 109),Z7236,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2755⟩,⟨⟨Z366,(R Z4656 u112 112),Z366,Z366⟩,⟨Z1255,(R Z5858 u126 126),Z1255,Z1255⟩,⟨Z2069,Z7419,Z2069,Z2069⟩,Z2956⟩,⟨⟨Z612,(R Z4953 u90 90),Z612,Z612⟩,⟨Z1425,Z6512,Z1425,Z1425⟩,⟨(R u43 Z2252 43),Z7654,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1024 84) 116),(R (R Z5644 u90 90) u112 112),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6983,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575⟩,⟨⟨(R u65 Z231 65),(R Z4032 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1144,(R (R Z5777 u96 96) u126 126),Z1144,Z1144⟩,⟨Z1979,(R Z7294 u16 16),Z1979,Z1979⟩,(R Z2786 u126 126)⟩,⟨⟨Z400,Z4720,Z400,Z400⟩,⟨Z1313,Z6008,Z1313,Z1313⟩,⟨(R Z2101 u112 112),Z7451,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z703 78),(R Z5020 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,(R Z6764 u16 16),Z1488,Z1488⟩,⟨(R u109 Z2317 109),Z7728,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R Z5701 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1779,Z7109,Z1779,Z1779⟩,(R u116 (R u84 Z2664 84) 116)⟩,⟨⟨(R u78 Z287 78),(R (R Z4450 u90 90) u112 112),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1188 87),(R Z5797 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2017,(R Z7326 u16 16),Z2017,Z2017⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z485 u14 14),(R Z4861 u96 96),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1329,(R Z6250 u16 16),Z1329,Z1329⟩,⟨Z2206,Z7533,Z2206,Z2206⟩,(R Z3101 u128 128)⟩,⟨⟨(R u78 Z723 78),(R Z5270 u96 96),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1510,Z6849,Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7784,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,(R Z5741 u126 126),Z1103,Z1103⟩,⟨(R Z1862 u52 52),Z7190,(R Z1862 u52 52),(R Z1862 u52 52)⟩,(R u49 Z2700 49)⟩,⟨⟨(R u87 Z334 87),(R (R Z4570 u96 96) u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1221,(R Z5831 u112 112),Z1221,Z1221⟩,⟨Z2053,(R Z7363 u16 16),Z2053,Z2053⟩,(R u116 Z2873 116)⟩,⟨⟨(R u107 Z548 107),Z4885,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1390,Z6406,Z1390,Z1390⟩,⟨(R u107 Z2236 107),Z7599,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1545 u14 14),Z6906,(R Z1545 u14 14),(R Z1545 u14 14)⟩,(R u49 Z2505 49),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5508 u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u87 Z1618 87),Z6960,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2531 49)⟩,⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1130,(R Z5765 u96 96),Z1130,Z1130⟩,⟨(R u109 Z1936 109),Z7244,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2759⟩,⟨⟨(R Z378 u16 16),(R Z4688 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,(R Z5863 u112 112),Z1279,Z1279⟩,⟨Z2079,Z7425,Z2079,Z2079⟩,Z2965⟩,⟨⟨Z616,(R Z4985 u90 90),Z616,Z616⟩,⟨(R Z1434 u20 20),Z6587,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2276 107),Z7663,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨(R u84 Z1029 84),(R (R Z5652 u90 90) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6997,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z244,(R Z4116 u126 126),Z244,Z244⟩,⟨(R u87 Z1175 87),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1984,(R Z7298 u16 16),Z1984,Z1984⟩,Z2808⟩,⟨⟨Z405,(R Z4732 u126 126),Z405,Z405⟩,⟨Z1317,Z6052,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7457,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u78 Z710 78),(R Z5047 u112 112),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1494,(R Z6773 u16 16),Z1494,Z1494⟩,⟨(R u109 Z2325 109),Z7738,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1071 87),(R Z5708 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1789 43),Z7138,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u116 Z2668 116)⟩,⟨⟨(R u78 Z291 78),(R Z4468 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1192 87),(R Z5808 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2022,(R Z7336 u16 16),Z2022,Z2022⟩,Z2834⟩,⟨⟨(R u78 Z496 78),(R Z4865 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1362,Z6300,Z1362,Z1362⟩,⟨(R u43 Z2218 43),Z7567,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z748 u16 16),(R Z5276 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,Z6854,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7837,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1107,(R (R Z5745 u112 112) u126 126),Z1107,Z1107⟩,⟨(R u116 Z1873 116),Z7196,(R u116 Z1873 116),(R u116 Z1873 116)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u87 Z343 87),(R Z4578 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z5837 u126 126),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2057,(R Z7368 u16 16),Z2057,Z2057⟩,(R Z2890 u128 128)⟩,⟨⟨Z559,(R Z4894 u112 112),Z559,Z559⟩,⟨Z1407,Z6418,Z1407,Z1407⟩,⟨(R u107 Z2240 107),Z7619,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5308 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,(R Z6917 u16 16),Z1573,Z1573⟩,(R u113 Z2509 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R Z5598 u90 90) u96 96),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1630,Z6969,Z1630,Z1630⟩,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1136,(R (R Z5769 u96 96) u112 112),Z1136,Z1136⟩,⟨Z1959,Z7253,Z1959,Z1959⟩,Z2772⟩,⟨⟨Z383,(R Z4698 u112 112),Z383,Z383⟩,⟨(R Z1304 u90 90),(R Z5867 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2088,Z7434,Z2088,Z2088⟩,Z2986⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4989 u90 90) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u84 Z1448 84),Z6719,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2301 45),Z7691,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1034 84) 116),(R (R Z5667 u96 96) u112 112),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1755,Z7006,Z1755,Z1755⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z269 u14 14),(R Z4236 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1180 87),(R Z5785 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,(R Z7303 u16 16),Z1989,Z1989⟩,(R Z2812 u23 23)⟩,⟨⟨(R u65 Z440 65),(R Z4779 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z6170 u16 16),Z1321,Z1321⟩,⟨Z2176,Z7475,Z2176,Z2176⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z714 78),(R Z5052 u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1499,Z6800,Z1499,Z1499⟩,⟨Z2329,Z7769,Z2329,Z2329⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z5713 u96 96),Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z7173 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u116 (R u84 Z2672 84) 116)⟩,⟨⟨Z302,Z4544,Z302,Z302⟩,⟨(R u87 Z1196 87),(R Z5814 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2044,(R Z7343 u16 16),Z2044,Z2044⟩,Z2844⟩,⟨⟨(R Z509 u90 90),Z4869,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1378,Z6316,Z1378,Z1378⟩,⟨(R u43 Z2225 43),Z7574,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z758,(R Z5287 u112 112),Z758,Z758⟩,⟨Z1524,Z6871,Z1524,Z1524⟩,(R u109 (R u107 Z2421 107) 109),Z3434⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3767,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1111,Z5751,Z1111,Z1111⟩,⟨(R u116 Z1879 116),Z7216,(R u116 Z1879 116),(R u116 Z1879 116)⟩,(R u113 Z2725 113)⟩,⟨⟨Z353,(R (R Z4583 u96 96) u126 126),Z353,Z353⟩,⟨(R u87 (R u84 Z1233 84) 87),(R Z5848 u126 126),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2061,(R Z7386 u16 16),Z2061,Z2061⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z588 u16 16),Z4898,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z6438,Z1411,Z1411⟩,⟨(R u43 Z2244 43),Z7639,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z883,(R (R Z5468 u96 96) u112 112),Z883,Z883⟩,⟨Z1584,(R Z6926 u16 16),Z1584,Z1584⟩,(R u113 Z2513 113),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R (R Z5614 u90 90) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1638 64),Z6976,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z5773 u96 96),Z1140,Z1140⟩,⟨Z1972,Z7263,Z1972,Z1972⟩,(R Z2781 u126 126)⟩,⟨⟨Z392,(R Z4708 u112 112),Z392,Z392⟩,⟨Z1309,(R Z5871 u126 126),Z1309,Z1309⟩,⟨(R Z2097 u112 112),Z7442,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u109 Z657 109),(R (R Z5016 u96 96) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z6739,Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z7701,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1050,(R Z5671 u96 96),Z1050,Z1050⟩,⟨Z1772,(R Z7059 u16 16),Z1772,Z1772⟩,(R u116 Z2660 116)⟩,⟨⟨(R u78 Z275 78),(R Z4350 u112 112),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1184 87),Z5789,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1994,(R Z7320 u16 16),Z1994,Z1994⟩,Z2821⟩,⟨⟨Z459,(R Z4839 u96 96),Z459,Z459⟩,⟨Z1325,(R Z6236 u16 16),Z1325,Z1325⟩,⟨Z2201,Z7503,Z2201,Z2201⟩,(R u64 Z3065 64)⟩,⟨⟨(R u78 Z719 78),(R (R Z5245 u90 90) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1505,Z6823,Z1505,Z1505⟩,⟨(R u45 Z2334 45),Z7778,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,(R Z5723 u126 126),Z1099,Z1099⟩,⟨Z1844,(R Z7179 u16 16),Z1844,Z1844⟩,Z2681⟩,⟨⟨(R u87 Z329 87),(R Z4560 u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,Z5819,Z1201,Z1201⟩,⟨Z2049,(R Z7353 u16 16),Z2049,Z2049⟩,(R u64 Z2855 64)⟩,⟨⟨(R u43 Z531 43),Z4876,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1385,Z6336,Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z7586,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u78 Z804 78),Z5294,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1532,Z6895,Z1532,Z1532⟩,(R u49 Z2495 49),Z3463⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3811,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1115,(R Z5755 u96 96),Z1115,Z1115⟩,⟨(R u45 Z1904 45),Z7227,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2748⟩,⟨⟨Z359,Z4608,Z359,Z359⟩,⟨(R u84 Z1240 84),(R Z5852 u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2065,Z7412,Z2065,Z2065⟩,(R u113 Z2937 113)⟩,⟨⟨Z602,Z4902,Z602,Z602⟩,⟨Z1417,Z6459,Z1417,Z1417⟩,⟨(R u43 Z2248 43),Z7648,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z907 u20 20),(R Z5483 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1594 u23 23),Z6934,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R u113 Z2518 113),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,(R Z5502 u112 112),Z936,Z936⟩,⟨(R u87 Z1615 87),Z6944,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u84 Z179 84),Z3821,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1127,(R Z5760 u96 96),Z1127,Z1127⟩,⟨(R u109 Z1925 109),Z7238,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2756⟩,⟨⟨Z369,(R Z4668 u126 126),Z369,Z369⟩,⟨Z1266,(R Z5860 u126 126),Z1266,Z1266⟩,⟨Z2072,Z7421,Z2072,Z2072⟩,Z2958⟩,⟨⟨Z613,(R Z4979 u90 90),Z613,Z613⟩,⟨Z1426,Z6548,Z1426,Z1426⟩,⟨(R u107 Z2270 107),Z7656,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1025 84) 116),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6988,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1145,(R Z5778 u96 96),Z1145,Z1145⟩,⟨Z1981,(R Z7295 u16 16),Z1981,Z1981⟩,Z2787⟩,⟨⟨Z402,(R Z4722 u126 126),Z402,Z402⟩,⟨Z1314,Z6042,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7453,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z705 78),(R Z5024 u112 112),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1489,(R Z6766 u16 16),Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z7734,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R Z5703 u126 126),Z1067,Z1067⟩,⟨Z1780,Z7112,Z1780,Z1780⟩,(R u116 Z2665 116)⟩,⟨⟨(R u78 Z288 78),(R Z4458 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1189 87),Z5798,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2018,(R Z7328 u16 16),Z2018,Z2018⟩,Z2830⟩,⟨⟨(R u78 Z486 78),(R Z4862 u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1330,(R Z6252 u16 16),Z1330,Z1330⟩,⟨(R u43 Z2212 43),Z7535,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3105⟩,⟨⟨Z724,(R (R Z5272 u96 96) u112 112),Z724,Z724⟩,⟨Z1515,Z6850,Z1515,Z1515⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7791,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1104,Z5742,Z1104,Z1104⟩,⟨(R Z1863 u52 52),Z7191,(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u87 Z336 87),(R (R Z4572 u96 96) u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5833 u126 126),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2054,(R Z7364 u16 16),Z2054,Z2054⟩,(R u116 Z2878 116)⟩,⟨⟨(R u107 Z551 107),(R Z4887 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,Z6410,Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z7601,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5304 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1553 78),Z6907,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2506 113),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3555,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5588 u90 90) u96 96),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1621 u96 96),Z6961,(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u84 Z186 84),Z3835,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1131,(R (R Z5766 u96 96) u126 126),Z1131,Z1131⟩,⟨Z1939,Z7246,Z1939,Z1939⟩,Z2763⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨Z1293,(R (R Z5864 u112 112) u126 126),Z1293,Z1293⟩,⟨Z2081,Z7426,Z2081,Z2081⟩,Z2968⟩,⟨⟨Z617,(R (R Z4986 u90 90) u112 112),Z617,Z617⟩,⟨(R Z1435 u20 20),Z6588,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2277 107),Z7674,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1030 84) 116),(R Z5653 u96 96),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1731,Z6999,Z1731,Z1731⟩,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨(R u87 Z1176 87),(R (R Z5782 u96 96) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1985,(R Z7299 u16 16),Z1985,Z1985⟩,(R Z2809 u23 23)⟩,⟨⟨Z406,(R Z4741 u96 96),Z406,Z406⟩,⟨Z1318,Z6056,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7458,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z711 78),(R Z5048 u112 112),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1496,Z6784,Z1496,Z1496⟩,⟨(R u109 Z2326 109),Z7739,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1072 87),(R Z5710 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1815 107),Z7139,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u116 (R u84 Z2669 84) 116)⟩,⟨⟨(R u78 Z293 78),(R Z4476 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1193 87),(R (R Z5809 u112 112) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2032,(R Z7337 u16 16),Z2032,Z2032⟩,Z2840⟩,⟨⟨(R u78 Z498 78),(R (R Z4866 u96 96) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1365,Z6302,Z1365,Z1365⟩,⟨(R u43 Z2222 43),Z7568,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z749 u16 16),(R Z5280 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1519,Z6857,Z1519,Z1519⟩,(R u45 (R u43 Z2395 43) 45),Z3417⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨Z1108,(R Z5746 u112 112),Z1108,Z1108⟩,⟨(R u116 Z1875 116),Z7198,(R u116 Z1875 116),(R u116 Z1875 116)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z345 87),(R Z4580 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1227 u20 20),(R Z5843 u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2058,(R Z7377 u16 16),Z2058,Z2058⟩,Z2893⟩,⟨⟨Z565,(R Z4895 u112 112),Z565,Z565⟩,⟨Z1408,Z6422,Z1408,Z1408⟩,⟨(R u107 Z2241 107),Z7628,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5310 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,(R Z6919 u16 16),Z1575,Z1575⟩,(R u113 Z2510 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z5611 u90 90) u96 96),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u64 Z1632 64),Z6971,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R Z5770 u96 96),Z1137,Z1137⟩,⟨Z1962,Z7255,Z1962,Z1962⟩,Z2773⟩,⟨⟨Z388,(R Z4700 u112 112),Z388,Z388⟩,⟨(R Z1305 u90 90),(R (R Z5868 u112 112) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2091,Z7435,Z2091,Z2091⟩,(R Z2993 u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4992 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1449,Z6722,Z1449,Z1449⟩,⟨(R u45 Z2309 45),Z7693,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1035 84) 116),(R Z5668 u96 96),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1756,Z7007,Z1756,Z1756⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z271 u14 14),(R Z4248 u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1181 87),(R (R Z5786 u96 96) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1991,(R Z7305 u16 16),Z1991,Z1991⟩,Z2815⟩,⟨⟨(R u65 Z446 65),Z4780,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R Z6172 u16 16),Z1322,Z1322⟩,⟨Z2177,Z7477,Z2177,Z2177⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z716 78),(R Z5056 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1501,Z6809,Z1501,Z1501⟩,⟨(R u45 Z2330 45),Z7772,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1096,(R Z5714 u96 96),Z1096,Z1096⟩,⟨Z1833,(R Z7175 u16 16),Z1833,Z1833⟩,(R u116 (R u84 Z2673 84) 116)⟩,⟨⟨Z304,(R Z4548 u126 126),Z304,Z304⟩,⟨(R u87 Z1197 87),Z5815,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2046,(R Z7344 u16 16),Z2046,Z2046⟩,(R u64 Z2848 64)⟩,⟨⟨Z512,(R Z4871 u112 112),Z512,Z512⟩,⟨Z1381,Z6326,Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z7576,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z772,Z5288,Z772,Z772⟩,⟨Z1526,Z6872,Z1526,Z1526⟩,(R Z2457 u16 16),Z3439⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3769,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1112,(R Z5752 u126 126),Z1112,Z1112⟩,⟨(R u116 Z1882 116),Z7217,(R u116 Z1882 116),(R u116 Z1882 116)⟩,(R u113 Z2726 113)⟩,⟨⟨Z354,(R (R Z4584 u96 96) u126 126),Z354,Z354⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5849,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2062,(R Z7393 u16 16),Z2062,Z2062⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z590 u16 16),(R Z4899 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z6442,Z1413,Z1413⟩,⟨(R u43 Z2245 43),Z7641,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z904 u20 20),(R Z5469 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1585,(R Z6928 u16 16),Z1585,Z1585⟩,(R u113 Z2515 113),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1019 84) 116),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨(R u64 Z1640 64),Z6978,(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z5774 u96 96) u112 112),Z1141,Z1141⟩,⟨Z1973,Z7281,Z1973,Z1973⟩,(R Z2782 u126 126)⟩,⟨⟨Z393,Z4712,Z393,Z393⟩,⟨Z1310,(R Z5872 u126 126),Z1310,Z1310⟩,⟨Z2098,Z7444,Z2098,Z2098⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u78 Z698 78),(R Z5017 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1468,Z6742,Z1468,Z1468⟩,⟨(R u109 Z2314 109),Z7703,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,(R Z5698 u112 112),Z1062,Z1062⟩,⟨Z1774,(R Z7062 u16 16),Z1774,Z1774⟩,(R u116 (R u84 Z2661 84) 116)⟩,⟨⟨(R u78 Z281 78),(R Z4352 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1185 87),(R Z5791 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1995,(R Z7322 u16 16),Z1995,Z1995⟩,(R u87 Z2822 87)⟩,⟨⟨Z475,(R Z4849 u96 96),Z475,Z475⟩,⟨Z1326,(R Z6242 u16 16),Z1326,Z1326⟩,⟨Z2202,Z7522,Z2202,Z2202⟩,(R u116 Z3080 116)⟩,⟨⟨(R u78 Z720 78),(R Z5258 u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1506,Z6833,Z1506,Z1506⟩,⟨(R u45 Z2335 45),Z7779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1100,Z5724,Z1100,Z1100⟩,⟨Z1850,(R Z7184 u16 16),Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨Z330,(R Z4564 u96 96),Z330,Z330⟩,⟨Z1215,(R Z5828 u112 112),Z1215,Z1215⟩,⟨Z2050,(R Z7356 u16 16),Z2050,Z2050⟩,(R u64 Z2860 64)⟩,⟨⟨(R u107 Z542 107),(R Z4878 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1387,Z6350,Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z7588,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z805 78),(R Z5296 u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1537,Z6902,Z1537,Z1537⟩,(R u49 Z2496 49),Z3464⟩⟩,⟨⟨⟨Z174,Z3813,Z174,Z174⟩,⟨Z1123,(R (R Z5756 u96 96) u112 112),Z1123,Z1123⟩,⟨(R u45 Z1905 45),Z7228,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2749⟩,⟨⟨Z360,(R Z4616 u126 126),Z360,Z360⟩,⟨Z1243,(R Z5853 u112 112),Z1243,Z1243⟩,⟨Z2066,Z7413,Z2066,Z2066⟩,Z2942⟩,⟨⟨Z603,(R Z4903 u126 126),Z603,Z603⟩,⟨Z1419,Z6460,Z1419,Z1419⟩,⟨(R u43 Z2249 43),Z7650,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3267 64)⟩,⟨⟨Z908,Z5495,Z908,Z908⟩,⟨(R Z1596 u23 23),Z6935,(R Z1596 u23 23),(R Z1596 u23 23)⟩,(R u113 Z2519 113),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z5504 u126 126),Z956,Z956⟩,⟨(R u87 Z1616 87),Z6950,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1128,(R (R Z5763 u96 96) u112 112),Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z7239,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2757⟩,⟨⟨Z372,(R Z4676 u112 112),Z372,Z372⟩,⟨Z1275,Z5861,Z1275,Z1275⟩,⟨Z2076,Z7423,Z2076,Z2076⟩,Z2959⟩,⟨⟨Z614,(R (R Z4981 u90 90) u96 96),Z614,Z614⟩,⟨Z1429,Z6585,Z1429,Z1429⟩,⟨(R u107 Z2271 107),Z7657,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1026 84),(R (R Z5648 u90 90) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6990,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z233 65),(R Z4044 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,(R (R Z5779 u96 96) u112 112),Z1146,Z1146⟩,⟨Z1982,(R Z7296 u16 16),Z1982,Z1982⟩,Z2795⟩,⟨⟨Z403,(R Z4724 u126 126),Z403,Z403⟩,⟨Z1315,Z6044,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7454,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u78 Z708 78),(R Z5042 u112 112),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1492,(R Z6767 u16 16),Z1492,Z1492⟩,⟨(R u109 Z2323 109),Z7735,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1068 u23 23),(R Z5705 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1781,Z7128,Z1781,Z1781⟩,(R u116 Z2666 116)⟩,⟨⟨Z289,(R Z4460 u90 90),Z289,Z289⟩,⟨(R u87 Z1190 87),(R Z5800 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2020,(R Z7330 u16 16),Z2020,Z2020⟩,(R u87 Z2831 87)⟩,⟨⟨Z489,(R (R Z4863 u96 96) u112 112),Z489,Z489⟩,⟨Z1333,(R Z6280 u16 16),Z1333,Z1333⟩,⟨(R u43 Z2214 43),Z7536,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z746 u16 16),(R Z5273 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1516,Z6852,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7792,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R Z5743 u112 112),Z1105,Z1105⟩,⟨(R u116 Z1866 116),Z7192,(R u116 Z1866 116),(R u116 Z1866 116)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u87 Z340 87),(R Z4574 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5835 u126 126),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2055,(R Z7366 u16 16),Z2055,Z2055⟩,(R u116 Z2879 116)⟩,⟨⟨(R u107 Z556 107),(R Z4889 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z6414,Z1403,Z1403⟩,⟨(R u107 Z2238 107),Z7602,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5305 u112 112) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6913,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,(R u113 Z2507 113),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(R Z5595 u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1626,Z6962,Z1626,Z1626⟩,(R u116 (R u113 Z2549 113) 116)⟩,⟨⟨(R u84 Z187 84),Z3847,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1132,(R Z5767 u96 96),Z1132,Z1132⟩,⟨Z1943,Z7248,Z1943,Z1943⟩,Z2764⟩,⟨⟨Z381,(R Z4694 u112 112),Z381,Z381⟩,⟨(R Z1301 u90 90),(R Z5865 u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2085,Z7430,Z2085,Z2085⟩,Z2971⟩,⟨⟨Z618,(R Z4987 u90 90),Z618,Z618⟩,⟨(R Z1438 u20 20),Z6658,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u107 Z2278 107),Z7683,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1031 84) 116),Z5662,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1742,Z7003,Z1742,Z1742⟩,(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z263,(R Z4202 u90 90),Z263,Z263⟩,⟨(R u87 Z1178 87),(R Z5783 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,(R Z7300 u16 16),Z1986,Z1986⟩,(R Z2810 u23 23)⟩,⟨⟨(R u1 Z414 1),Z4775,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1319,(R Z6108 u16 16),Z1319,Z1319⟩,⟨Z2155,Z7459,Z2155,Z2155⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z712 78),(R (R Z5049 u112 112) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1497,Z6787,Z1497,Z1497⟩,⟨(R u109 Z2327 109),Z7757,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5711 u96 96),Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z7141,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u116 (R u84 Z2670 84) 116)⟩,⟨⟨Z296,(R Z4516 u96 96),Z296,Z296⟩,⟨(R u87 Z1194 87),(R Z5810 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2034,(R Z7339 u16 16),Z2034,Z2034⟩,(R u64 Z2842 64)⟩,⟨⟨Z500,(R Z4867 u96 96),Z500,Z500⟩,⟨Z1371,Z6304,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z7569,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z750,Z5281,Z750,Z750⟩,⟨Z1520,Z6863,Z1520,Z1520⟩,(R u109 (R u107 Z2419 107) 109),Z3432⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1109,(R Z5748 u126 126),Z1109,Z1109⟩,⟨Z1876,Z7200,Z1876,Z1876⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z346 87),(R (R Z4581 u96 96) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R Z5845 u112 112) u126 126),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2059,(R Z7379 u16 16),Z2059,Z2059⟩,(R u49 Z2902 49)⟩,⟨⟨Z579,(R (R Z4896 u112 112) u126 126),Z579,Z579⟩,⟨Z1409,Z6426,Z1409,Z1409⟩,⟨Z2242,Z7633,Z2242,Z2242⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5431 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z6920 u16 16),Z1578,Z1578⟩,(R u113 Z2511 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R (R Z5612 u90 90) u96 96) u112 112),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u64 Z1634 64),Z6972,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1138,(R Z5771 u96 96),Z1138,Z1138⟩,⟨Z1964,Z7258,Z1964,Z1964⟩,Z2776⟩,⟨⟨Z390,(R (R Z4702 u112 112) u126 126),Z390,Z390⟩,⟨Z1306,(R Z5869 u126 126),Z1306,Z1306⟩,⟨Z2094,Z7438,Z2094,Z2094⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4999,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1459 84),Z6725,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2310 45),Z7694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1036 84),(R Z5669 u96 96),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1768,Z7032,Z1768,Z1768⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z272 u14 14),Z4252,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1182 87),(R Z5787 u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1992,(R Z7307 u16 16),Z1992,Z1992⟩,Z2816⟩,⟨⟨(R u65 Z449 65),(R Z4800 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z6182,Z1323,Z1323⟩,⟨Z2178,Z7484,Z2178,Z2178⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z717 78),(R Z5241 u90 90),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1503,Z6812,Z1503,Z1503⟩,⟨(R u45 Z2331 45),Z7773,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1097,(R (R Z5715 u96 96) u126 126),Z1097,Z1097⟩,⟨Z1837,(R Z7177 u16 16),Z1837,Z1837⟩,(R u116 (R u84 Z2674 84) 116)⟩,⟨⟨Z309,(R Z4554 u96 96),Z309,Z309⟩,⟨(R u87 Z1198 87),(R Z5816 u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2047,(R Z7347 u16 16),Z2047,Z2047⟩,(R u64 Z2849 64)⟩,⟨⟨(R u43 Z519 43),Z4872,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,Z6328,Z1382,Z1382⟩,⟨(R u107 Z2228 107),Z7578,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z773,(R Z5290 u126 126),Z773,Z773⟩,⟨Z1528,Z6889,Z1528,Z1528⟩,(R u49 Z2490 49),Z3460⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3774,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1113,(R Z5753 u96 96),Z1113,Z1113⟩,⟨Z1885,Z7223,Z1885,Z1885⟩,Z2731⟩,⟨⟨Z356,(R Z4588 u96 96),Z356,Z356⟩,⟨(R u87 Z1237 87),(R Z5850 u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2063,Z7402,Z2063,Z2063⟩,(R u113 Z2928 113)⟩,⟨⟨Z594,Z4900,Z594,Z594⟩,⟨Z1414,Z6457,Z1414,Z1414⟩,⟨(R u43 Z2246 43),Z7643,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3263⟩,⟨⟨(R Z905 u20 20),(R Z5470 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1588,(R Z6930 u16 16),Z1588,Z1588⟩,(R u113 Z2516 113),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R (R Z5616 u90 90) u96 96),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R u64 Z1643 64),Z6980,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z226 65),(R Z3997 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5775 u96 96),Z1142,Z1142⟩,⟨Z1975,Z7288,Z1975,Z1975⟩,(R Z2784 u126 126)⟩,⟨⟨Z394,(R Z4714 u126 126),Z394,Z394⟩,⟨Z1311,Z5978,Z1311,Z1311⟩,⟨(R Z2099 u112 112),Z7447,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u78 Z699 78),(R Z5018 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1471,Z6755,Z1471,Z1471⟩,⟨(R u109 Z2315 109),Z7719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u23 23),(R Z5699 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1775,Z7073,Z1775,Z1775⟩,(R u116 Z2662 116)⟩,⟨⟨(R u78 Z282 78),(R Z4422 u90 90),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1186 87),Z5792,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,(R Z7323 u16 16),Z1996,Z1996⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z480 u14 14),(R Z4859 u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1327,(R Z6244 u16 16),Z1327,Z1327⟩,⟨Z2203,Z7531,Z2203,Z2203⟩,(R u116 Z3093 116)⟩,⟨⟨(R u78 Z721 78),(R Z5268 u96 96),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1507,Z6839,Z1507,Z1507⟩,⟨(R u45 Z2337 45),Z7780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5736 u126 126),Z1101,Z1101⟩,⟨Z1852,(R Z7186 u16 16),Z1852,Z1852⟩,(R u49 Z2688 49)⟩,⟨⟨Z331,(R Z4566 u96 96),Z331,Z331⟩,⟨Z1216,(R Z5829 u112 112),Z1216,Z1216⟩,⟨Z2051,(R Z7358 u16 16),Z2051,Z2051⟩,(R u116 Z2867 116)⟩,⟨⟨(R u107 Z545 107),Z4879,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,Z6402,Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z7593,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u78 Z814 78),Z5300,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1540 u14 14),Z6904,(R Z1540 u14 14),(R Z1540 u14 14)⟩,(R u49 Z2497 49),Z3465⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3817,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1124,(R Z5757 u96 96),Z1124,Z1124⟩,⟨Z1913,Z7229,Z1913,Z1913⟩,Z2750⟩,⟨⟨Z363,(R Z4632 u112 112),Z363,Z363⟩,⟨(R u84 Z1246 84),(R Z5854 u112 112),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2067,Z7414,Z2067,Z2067⟩,Z2946⟩,⟨⟨Z607,(R Z4932 u112 112),Z607,Z607⟩,⟨Z1420,Z6470,Z1420,Z1420⟩,⟨(R u43 Z2250 43),Z7652,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u84 Z921 84),(R Z5499 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1611,Z6936,Z1611,Z1611⟩,(R u113 Z2520 113),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5506 u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1617,Z6959,Z1617,Z1617⟩,(R u49 Z2530 49)⟩,⟨⟨(R u84 Z184 84),Z3825,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,(R Z5764 u96 96),Z1129,Z1129⟩,⟨(R u109 Z1931 109),Z7242,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2758⟩,⟨⟨(R Z377 u16 16),(R Z4686 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,(R Z5862 u126 126),Z1278,Z1278⟩,⟨Z2078,Z7424,Z2078,Z2078⟩,Z2962⟩,⟨⟨Z615,(R Z4983 u90 90),Z615,Z615⟩,⟨Z1432,Z6586,Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z7658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R (R Z5650 u90 90) u126 126),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6992,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R u65 Z239 65),(R Z4084 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1147,(R (R Z5780 u96 96) u112 112),Z1147,Z1147⟩,⟨Z1983,(R Z7297 u16 16),Z1983,Z1983⟩,Z2801⟩,⟨⟨Z404,Z4728,Z404,Z404⟩,⟨Z1316,Z6050,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7455,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z709 78),Z5044,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1493,(R Z6770 u16 16),Z1493,Z1493⟩,⟨(R u109 Z2324 109),Z7737,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1070 87),(R Z5707 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1782,Z7137,Z1782,Z1782⟩,(R u116 (R u84 Z2667 84) 116)⟩,⟨⟨(R u78 Z290 78),(R (R Z4462 u90 90) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1191 87),(R Z5807 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2021,(R Z7334 u16 16),Z2021,Z2021⟩,(R u87 Z2833 87)⟩,⟨⟨(R u78 Z492 78),(R Z4864 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,Z6298,Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z7537,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z5275 u96 96) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1517,Z6853,Z1517,Z1517⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1106,(R Z5744 u112 112),Z1106,Z1106⟩,⟨Z1867,Z7193,Z1867,Z1867⟩,(R u113 Z2713 113)⟩,⟨⟨(R u87 Z342 87),(R Z4576 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1224 u20 20) u23 23),Z5836,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2056,(R Z7367 u16 16),Z2056,Z2056⟩,(R u116 Z2885 116)⟩,⟨⟨(R u107 Z557 107),(R Z4892 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z6416,Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z7603,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,Z6915,Z1572,Z1572⟩,(R u113 Z2508 113),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z962 u23 23),(R (R Z5596 u90 90) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1627,Z6967,Z1627,Z1627⟩,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨Z1135,(R Z5768 u96 96),Z1135,Z1135⟩,⟨Z1955,Z7251,Z1955,Z1955⟩,Z2770⟩,⟨⟨Z382,(R Z4696 u112 112),Z382,Z382⟩,⟨(R Z1302 u90 90),(R (R Z5866 u112 112) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2087,Z7432,Z2087,Z2087⟩,Z2975⟩,⟨⟨(R u45 Z634 45),(R Z4988 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 Z1447 84),Z6713,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),Z7688,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1033 84) 116),(R Z5665 u96 96),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1754,Z7005,Z1754,Z1754⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z268 u14 14),(R Z4216 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z5784 u96 96) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1988,(R Z7301 u16 16),Z1988,Z1988⟩,(R Z2811 u23 23)⟩,⟨⟨(R u65 Z434 65),Z4776,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1320,Z6118,Z1320,Z1320⟩,⟨Z2175,Z7464,Z2175,Z2175⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z713 78),(R Z5050 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1498,Z6797,Z1498,Z1498⟩,⟨(R u109 Z2328 109),Z7764,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z5712 u96 96) u112 112),Z1093,Z1093⟩,⟨(R u107 Z1827 107),Z7142,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u116 Z2671 116)⟩,⟨⟨Z300,(R Z4536 u112 112),Z300,Z300⟩,⟨(R u87 Z1195 87),(R Z5812 u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2043,(R Z7341 u16 16),Z2043,Z2043⟩,Z2843⟩,⟨⟨(R u78 Z503 78),Z4868,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1377,Z6314,Z1377,Z1377⟩,⟨(R u43 Z2224 43),Z7572,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z755,(R Z5283 u126 126),Z755,Z755⟩,⟨Z1521,Z6870,Z1521,Z1521⟩,(R u109 (R u107 Z2420 107) 109),Z3433⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1110,(R Z5750 u126 126),Z1110,Z1110⟩,⟨(R u116 Z1877 116),Z7215,(R u116 Z1877 116),(R u116 Z1877 116)⟩,(R u113 Z2720 113)⟩,⟨⟨Z348,(R (R Z4582 u96 96) u126 126),Z348,Z348⟩,⟨(R u87 Z1230 87),(R Z5846 u112 112),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2060,(R Z7384 u16 16),Z2060,Z2060⟩,Z2916⟩,⟨⟨(R Z587 u16 16),(R Z4897 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,Z6434,Z1410,Z1410⟩,⟨(R u43 Z2243 43),Z7634,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5433 u90 90) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z6921 u16 16),Z1582,Z1582⟩,(R u113 Z2512 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5613 u90 90) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1636,Z6973,Z1636,Z1636⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,(R (R Z5772 u96 96) u126 126),Z1139,Z1139⟩,⟨Z1967,Z7261,Z1967,Z1967⟩,Z2779⟩,⟨⟨Z391,(R (R Z4704 u112 112) u126 126),Z391,Z391⟩,⟨Z1308,Z5870,Z1308,Z1308⟩,⟨(R Z2096 u112 112),Z7440,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5000 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1462 u90 90) u96 96),Z6736,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u45 Z2311 45),Z7695,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z5670 u96 96) u126 126),Z1042,Z1042⟩,⟨Z1769,(R Z7053 u16 16),Z1769,Z1769⟩,(R u116 Z2659 116)⟩,⟨⟨(R Z273 u14 14),(R Z4319 u90 90),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1183 87),(R (R Z5788 u96 96) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1993,(R Z7311 u16 16),Z1993,Z1993⟩,Z2818⟩,⟨⟨Z455,(R (R Z4828 u90 90) u96 96),Z455,Z455⟩,⟨Z1324,(R Z6234 u16 16),Z1324,Z1324⟩,⟨Z2200,Z7492,Z2200,Z2200⟩,Z3052⟩,⟨⟨(R u78 Z718 78),(R Z5244 u90 90),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1504,Z6820,Z1504,Z1504⟩,⟨(R u45 Z2332 45),Z7776,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,(R Z5716 u96 96),Z1098,Z1098⟩,⟨Z1841,(R Z7178 u16 16),Z1841,Z1841⟩,(R u116 Z2675 116)⟩,⟨⟨(R Z323 u23 23),(R Z4556 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1199 87),(R Z5818 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2048,(R Z7351 u16 16),Z2048,Z2048⟩,(R u64 Z2854 64)⟩,⟨⟨(R u43 Z522 43),(R Z4874 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,Z6334,Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z7584,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3160 64)⟩,⟨⟨Z776,(R Z5293 u112 112),Z776,Z776⟩,⟨Z1530,Z6892,Z1530,Z1530⟩,(R u49 Z2491 49),Z3462⟩⟩,⟨⟨⟨Z172,Z3810,Z172,Z172⟩,⟨Z1114,(R Z5754 u96 96),Z1114,Z1114⟩,⟨(R u45 Z1892 45),Z7225,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2734⟩,⟨⟨Z357,(R Z4604 u112 112),Z357,Z357⟩,⟨(R u84 Z1239 84),Z5851,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2064,Z7411,Z2064,Z2064⟩,(R u113 Z2934 113)⟩,⟨⟨Z597,(R Z4901 u126 126),Z597,Z597⟩,⟨Z1416,Z6458,Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z7646,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z906 u20 20),(R (R Z5471 u96 96) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1591,Z6933,Z1591,Z1591⟩,(R u113 Z2517 113),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),(R (R Z5643 u90 90) u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1646 u16 16),Z6982,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z227 65),(R Z4012 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,(R Z5776 u96 96),Z1143,Z1143⟩,⟨Z1976,(R Z7293 u16 16),Z1976,Z1976⟩,(R Z2785 u126 126)⟩,⟨⟨Z399,(R Z4716 u126 126),Z399,Z399⟩,⟨Z1312,Z6006,Z1312,Z1312⟩,⟨(R Z2100 u112 112),Z7449,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2999⟩,⟨⟨(R u78 Z702 78),(R (R Z5019 u96 96) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,Z6758,Z1487,Z1487⟩,⟨(R u109 Z2316 109),Z7721,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1064 u23 23),(R (R Z5700 u112 112) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1778,Z7086,Z1778,Z1778⟩,(R u116 (R u84 Z2663 84) 116)⟩,⟨⟨(R u78 Z284 78),(R (R Z4432 u90 90) u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1187 87),(R Z5794 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2006,(R Z7325 u16 16),Z2006,Z2006⟩,Z2827⟩,⟨⟨(R Z484 u14 14),(R Z4860 u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1328,(R Z6248 u16 16),Z1328,Z1328⟩,⟨Z2204,Z7532,Z2204,Z2204⟩,(R u116 Z3098 116)⟩,⟨⟨(R u78 Z722 78),(R Z5269 u96 96),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1509,Z6842,Z1509,Z1509⟩,⟨(R u109 Z2360 109),Z7783,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z5737,Z1102,Z1102⟩,⟨(R Z1858 u52 52),Z7189,(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u49 Z2694 49)⟩,⟨⟨Z333,(R Z4568 u96 96),Z333,Z333⟩,⟨Z1217,(R (R Z5830 u112 112) u126 126),Z1217,Z1217⟩,⟨Z2052,(R Z7360 u16 16),Z2052,Z2052⟩,(R u116 Z2872 116)⟩,⟨⟨(R u107 Z547 107),(R Z4884 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1389,Z6404,Z1389,Z1389⟩,⟨(R u107 Z2234 107),Z7595,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3174 64)⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z5301 u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1541,Z6905,Z1541,Z1541⟩,(R u49 Z2499 49),Z3488⟩⟩,⟨⟨⟨Z176,Z3818,Z176,Z176⟩,⟨Z1125,(R Z5758 u96 96),Z1125,Z1125⟩,⟨(R u109 Z1918 109),Z7234,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2754⟩,⟨⟨Z365,(R Z4644 u126 126),Z365,Z365⟩,⟨Z1254,(R (R Z5855 u112 112) u126 126),Z1254,Z1254⟩,⟨Z2068,Z7417,Z2068,Z2068⟩,Z2953⟩,⟨⟨Z610,(R Z4935 u126 126),Z610,Z610⟩,⟨Z1423,Z6480,Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z7653,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u84 Z922 84),(R Z5500 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u87 Z1613 87),Z6937,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2521 113),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22279 ok22279)
