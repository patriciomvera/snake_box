import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32827997) (lf 8176266186360874) (lf 3589)) (node (lf 7394316839) (lf 14594742986782) (lf 7394316839) (lf 7394316839)) (node (lf 5624718865319612440) (lf 8878989144779800) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 56988313) (lf 17345807448148) (lf 56988313) (lf 56988313))) (node (node (lf 22722978441) (lf 203021) (lf 9023586199198828) (lf 22722978441)) (node (lf 5372024291182003210) (lf 17482447125582) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25954180767) (lf 12530312829980) (lf 25954180767) (lf 25954180767)) (node (lf 62247653) (lf 8951423500331062) (lf 62247653) (lf 62247653))) (node (node (lf 28089589385) (lf 209221) (lf 28089589385) (lf 28089589385)) (node (lf 32124526223) (lf 25009659962) (lf 32124526223) (lf 32124526223)) (node (lf 54365831) (lf 13217266434078) (lf 54365831) (lf 54365831)) (node (lf 17349179197612) (lf 8172963088050184) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 20574972553) (lf 221567) (lf 20574972553) (lf 20574972553)) (node (lf 30698035) (lf 12802238986264) (lf 30698035) (lf 30698035)) (node (lf 16383071587470) (lf 8738116363905064) (lf 16383071587470) (lf 16383071587470)) (node (lf 8883537143515348) (lf 6696320571557908) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 75403) (lf 6885977045520137278) (lf 8598067143015472) (lf 75403)) (node (lf 8104935923207842) (lf 27700058190) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17205419664538) (lf 7472851201331224) (lf 17205419664538) (lf 17205419664538)) (node (lf 32815701) (lf 7050091930091566) (lf 32815701) (lf 32815701))) (node (node (lf 40705675) (lf 215327) (lf 40705675) (lf 40705675)) (node (lf 23801976461) (lf 13764334227480) (lf 23801976461) (lf 23801976461)) (node (lf 8950050334530718) (lf 17341499861020) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 64869095) (lf 8883529193680954) (lf 64869095) (lf 64869095))) (node (node (lf 47000211) (lf 218455) (lf 47000211) (lf 47000211)) (node (lf 8386960790473870) (lf 17340699834414) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 27030030985) (lf 8738115021727774) (lf 27030030985) (lf 27030030985)) (node (lf 29153897) (lf 9018624975064072) (lf 29153897) (lf 29153897))) (node (node (lf 12803069781130) (lf 28505350228) (lf 12803069781130) (lf 12803069781130)) (node (lf 32796664996) (lf 7258858749180952) (lf 32796664996) (lf 32796664996)) (node (lf 108179) (lf 8880228242853928) (lf 108179) (lf 108179)) (node (lf 66973427) (lf 9023436949084180) (lf 66973427) (lf 66973427)))) (node (node (node (lf 51712645) (lf 17347443265) (lf 8598067411450930) (lf 51712645)) (node (lf 6587435529) (lf 13425310200886) (lf 6587435529) (lf 6587435529)) (node (lf 21732012877852) (lf 12528165338140) (lf 21732012877852) (lf 21732012877852)) (node (lf 54887) (lf 7471618008837172) (lf 54887) (lf 54887))) (node (node (lf 38083205) (lf 204075) (lf 38083205) (lf 38083205)) (node (lf 6589011495) (lf 28491950108) (lf 6589011495) (lf 6589011495)) (node (lf 17068593) (lf 13769684058140) (lf 17068593) (lf 17068593)) (node (lf 33481411241) (lf 8740319682144328) (lf 33481411241) (lf 33481411241))) (node (node (lf 28635900563) (lf 205711) (lf 28635900563) (lf 28635900563)) (node (lf 13217941772456) (lf 13219141812282) (lf 13217941772456) (lf 13217941772456)) (node (lf 104075) (lf 8879677144858654) (lf 104075) (lf 104075)) (node (lf 12956659812966448) (lf 16785836371976) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 8141337) (lf 14182424550424) (lf 8141337) (lf 8141337)) (node (lf 25683644055) (lf 12392631134232) (lf 25683644055) (lf 25683644055)) (node (lf 61017) (lf 12806026982452) (lf 61017) (lf 61017)) (node (lf 6777925769845846072) (lf 15964957601828) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 52240007) (lf 67498689) (lf 8177093504442430) (lf 52240007)) (node (lf 31319216805) (lf 14182024780864) (lf 31319216805) (lf 31319216805)) (node (lf 17062196783) (lf 14591099686940) (lf 17062196783) (lf 17062196783)) (node (lf 120515) (lf 8951423231895604) (lf 120515) (lf 120515))) (node (node (lf 27829019279) (lf 198973) (lf 27829019279) (lf 27829019279)) (node (lf 8468057615) (lf 17475991305246) (lf 8468057615) (lf 8468057615)) (node (lf 11406618186253316) (lf 17345794844700) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 65920747) (lf 28366106672) (lf 65920747) (lf 65920747))) (node (node (lf 41759383) (lf 215971) (lf 41759383) (lf 41759383)) (node (lf 25146779283) (lf 17481628449864) (lf 25146779283) (lf 25146779283)) (node (lf 31730010252) (lf 13217269055528) (lf 31730010252) (lf 31730010252)) (node (lf 6705586425683814452) (lf 8172963624921100) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 5263726380768838660) (lf 26886311964) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16255315497) (lf 8737701899557912) (lf 16255315497) (lf 16255315497)) (node (lf 16934037458070) (lf 17479756741690) (lf 16934037458070) (lf 16934037458070)) (node (lf 33355323) (lf 8174891259944998) (lf 33355323) (lf 33355323))))) (node (node (node (node (lf 9735) (lf 34560404205) (lf 8390121199556650) (lf 9735)) (node (lf 5299825683971458054) (lf 23129523752) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 15492651) (lf 7260782894543896) (lf 15492651) (lf 15492651)) (node (lf 42571) (lf 6415948594047022) (lf 42571) (lf 42571))) (node (node (lf 7047339141565572) (lf 203023) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25144153739) (lf 17350645315704) (lf 25144153739) (lf 25144153739)) (node (lf 25684700831) (lf 14179586563100) (lf 25684700831) (lf 25684700831)) (node (lf 64346853) (lf 7261199774810170) (lf 64346853) (lf 64346853))) (node (node (lf 28097979021) (lf 218441) (lf 28097979021) (lf 28097979021)) (node (lf 25681548943) (lf 28499320916) (lf 25681548943) (lf 25681548943)) (node (lf 10890808901) (lf 17065557159966) (lf 10890808901) (lf 10890808901)) (node (lf 29138479) (lf 11288262494216) (lf 29138479) (lf 29138479))) (node (node (lf 29031214228) (lf 26213949470) (lf 29031214228) (lf 29031214228)) (node (lf 14969365) (lf 14588952197144) (lf 14969365) (lf 14969365)) (node (lf 54894225) (lf 8949360036965416) (lf 54894225) (lf 54894225)) (node (lf 8883330578753716) (lf 9018901463585812) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 99987) (lf 34560929471) (lf 8388197859500080) (lf 99987)) (node (lf 86569) (lf 34142509182) (lf 86569) (lf 86569)) (node (lf 17069621) (lf 8739900922829848) (lf 17069621) (lf 17069621)) (node (lf 65119) (lf 8879679292342318) (lf 65119) (lf 65119))) (node (node (lf 53302923) (lf 199973) (lf 53302923) (lf 53302923)) (node (lf 31855040141) (lf 17337747044376) (lf 31855040141) (lf 31855040141)) (node (lf 17071673) (lf 13768341875740) (lf 17071673) (lf 17071673)) (node (lf 62770855) (lf 8880231464079424) (lf 62770855) (lf 62770855))) (node (node (lf 7400970914441363) (lf 207763) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17064489) (lf 13218336505908) (lf 17064489) (lf 17064489)) (node (lf 29178038921) (lf 6767927609027614) (lf 29178038921) (lf 29178038921)) (node (lf 29151825) (lf 6907837511914504) (lf 29151825) (lf 29151825))) (node (node (lf 7612941) (lf 34134106238) (lf 7612941) (lf 7612941)) (node (lf 8470687283) (lf 8947708622027800) (lf 8470687283) (lf 8470687283)) (node (lf 6128138514200037396) (lf 8883526777761832) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64868023) (lf 11429459545124) (lf 64868023) (lf 64868023)))) (node (node (node (lf 43330181) (lf 33880697) (lf 17618526308408) (lf 43330181)) (node (lf 14103628297) (lf 17343528368182) (lf 14103628297) (lf 14103628297)) (node (lf 8740697647) (lf 14177439071260) (lf 8740697647) (lf 8740697647)) (node (lf 58947) (lf 6768205439726644) (lf 58947) (lf 58947))) (node (node (lf 73231) (lf 197939) (lf 73231) (lf 73231)) (node (lf 8468586023) (lf 11566116261918) (lf 8468586023) (lf 8468586023)) (node (lf 50691248) (lf 17343110479900) (lf 50691248) (lf 50691248)) (node (lf 16042568028328) (lf 8954175500646478) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28635900549) (lf 216433) (lf 28635900549) (lf 28635900549)) (node (lf 13217941246096) (lf 17067432538170) (lf 13217941246096) (lf 13217941246096)) (node (lf 54892173) (lf 7473264323501086) (lf 54892173) (lf 54892173)) (node (lf 64875251) (lf 8175849306094600) (lf 64875251) (lf 64875251))) (node (node (lf 18979) (lf 17480959458328) (lf 18979) (lf 18979)) (node (lf 16930540709014) (lf 13767020679192) (lf 16930540709014) (lf 16930540709014)) (node (lf 60951) (lf 17478951435316) (lf 60951) (lf 60951)) (node (lf 33484559065) (lf 8598065532402724) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 9804452357) (lf 199939) (lf 9023580025183294) (lf 9804452357)) (node (lf 15966585310372) (lf 17068653080640) (lf 15966585310372) (lf 15966585310372)) (node (lf 17062194719) (lf 23398997020) (lf 17062194719) (lf 17062194719)) (node (lf 100003) (lf 8738530559816758) (lf 100003) (lf 100003))) (node (node (lf 27824823943) (lf 207165) (lf 27824823943) (lf 27824823943)) (node (lf 5444222897855681550) (lf 12529531120680) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 52791941) (lf 17488603052060) (lf 52791941) (lf 52791941)) (node (lf 61707947) (lf 15971288404030) (lf 61707947) (lf 61707947))) (node (node (lf 48049811) (lf 199555) (lf 48049811) (lf 48049811)) (node (lf 6556824359486610) (lf 17070922199124) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6020685853485732878) (lf 17065559781416) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34021435093) (lf 8388193027661836) (lf 34021435093) (lf 34021435093))) (node (node (lf 30781297317) (lf 28505319452) (lf 30781297317) (lf 30781297317)) (node (lf 16257413685) (lf 6556683130660888) (lf 16257413685) (lf 16257413685)) (node (lf 23374361) (lf 17068245184576) (lf 23374361) (lf 23374361)) (node (lf 66451131) (lf 16377544470566) (lf 66451131) (lf 66451131))))) (node (node (node (node (lf 71301) (lf 34022746348) (lf 15966568214576) (lf 71301)) (node (lf 31050257063) (lf 17343524698152) (lf 31050257063) (lf 31050257063)) (node (lf 25684698779) (lf 8949632767390744) (lf 25684698779) (lf 25684698779)) (node (lf 6237280849675981850) (lf 6556823522405422) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 7048439728771716) (lf 205077) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31590276779) (lf 10878116183064) (lf 31590276779) (lf 31590276779)) (node (lf 34275686047) (lf 17478134029340) (lf 34275686047) (lf 34275686047)) (node (lf 64342693) (lf 8950049647657018) (lf 64342693) (lf 64342693))) (node (node (lf 7330463521249416) (lf 218447) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32128196263) (lf 12392897472558) (lf 32128196263) (lf 32128196263)) (node (lf 14114132549) (lf 6556271619103774) (lf 14114132549) (lf 14114132549)) (node (lf 34288291535) (lf 9018487536109576) (lf 34288291535) (lf 34288291535))) (node (node (lf 8141339) (lf 24196966435) (lf 8141339) (lf 8141339)) (node (lf 13912597) (lf 5921852599843864) (lf 13912597) (lf 13912597)) (node (lf 54891153) (lf 7050091124785192) (lf 54891153) (lf 54891153)) (node (lf 33354359) (lf 13076581085204) (lf 33354359) (lf 33354359)))) (node (node (node (lf 9705989) (lf 17626477227246) (lf 8600953361059888) (lf 9705989)) (node (lf 14103629349) (lf 13426113413166) (lf 14103629349) (lf 14103629349)) (node (lf 32798261) (lf 8951419473799192) (lf 32798261) (lf 32798261)) (node (lf 110800) (lf 8880229048160302) (lf 110800) (lf 110800))) (node (node (lf 18420581274628) (lf 208165) (lf 18420581274628) (lf 18420581274628)) (node (lf 31855037069) (lf 45162524) (lf 31855037069) (lf 31855037069)) (node (lf 17071673) (lf 17479207775260) (lf 17071673) (lf 17071673)) (node (lf 31773257) (lf 8880643780942912) (lf 31773257) (lf 31773257))) (node (node (lf 11422413333) (lf 199017) (lf 11422413333) (lf 11422413333)) (node (lf 23802501777) (lf 17341505140788) (lf 23802501777) (lf 23802501777)) (node (lf 7614145052117128) (lf 6768202486936606) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28627505) (lf 6697143594672136) (lf 28627505) (lf 28627505))) (node (node (lf 5155429569463331854) (lf 23128256536) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5588619561984091158) (lf 6555858496933912) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29181184661) (lf 12805221676078) (lf 29181184661) (lf 29181184661)) (node (lf 17345866297) (lf 9018903611069476) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 69127) (lf 67501821) (lf 16248963387448) (lf 69127)) (node (lf 14107824649) (lf 13426116558906) (lf 14107824649) (lf 14107824649)) (node (lf 8740695583) (lf 17475986537500) (lf 8740695583) (lf 8740695583)) (node (lf 124645) (lf 7050092735397940) (lf 124645) (lf 124645))) (node (node (lf 21378702987) (lf 210231) (lf 21378702987) (lf 21378702987)) (node (lf 14914708015) (lf 12528188943390) (lf 14914708015) (lf 14914708015)) (node (lf 34410429616) (lf 17069305270300) (lf 34410429616) (lf 34410429616)) (node (lf 29153899) (lf 14311926571016) (lf 29153899) (lf 29153899))) (node (node (lf 7471476828873860) (lf 200053) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5516420955310679586) (lf 14182019800128) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 62235333) (lf 8951420279105566) (lf 62235333) (lf 62235333)) (node (lf 65922739) (lf 8317823746088968) (lf 65922739) (lf 65922739))) (node (node (lf 84643) (lf 24470383644) (lf 84643) (lf 84643)) (node (lf 8739122741) (lf 17340433496088) (lf 8739122741) (lf 8739122741)) (node (lf 126681) (lf 17066903007286) (lf 126681) (lf 126681)) (node (lf 17144231350488) (lf 8317827504185380) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 27015844487) (lf 207763) (lf 8389851421921360) (lf 27015844487)) (node (lf 87595) (lf 17480969944128) (lf 87595) (lf 87595)) (node (lf 5733016363415923742) (lf 25814925340) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 30724709) (lf 7261199237939254) (lf 30724709) (lf 30724709))) (node (node (lf 7258857692533894) (lf 205119) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25682075307) (lf 14178798574632) (lf 25682075307) (lf 25682075307)) (node (lf 55937669) (lf 6766965536346142) (lf 55937669) (lf 55937669)) (node (lf 25030561158244) (lf 17623358165075) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 6414433838244998) (lf 213919) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8527424342803602) (lf 17488070900856) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132931215) (lf 7048854174194728) (lf 32132931215) (lf 32132931215)) (node (lf 34022484661) (lf 8174888038719502) (lf 34022484661) (lf 34022484661))) (node (node (lf 30783396517) (lf 33874049052) (lf 30783396517) (lf 30783396517)) (node (lf 8739115545) (lf 8738114216421400) (lf 8739115545) (lf 8739115545)) (node (lf 111317) (lf 14595417745480) (lf 111317) (lf 111317)) (node (lf 65922747) (lf 8389845784776742) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 71303) (lf 6886012574028586078) (lf 6909217270168624) (lf 71303)) (node (lf 31052357287) (lf 26221303866) (lf 31052357287) (lf 31052357287)) (node (lf 25145726619) (lf 8738938850148376) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 6768204634420270) (lf 128715) (lf 128715))) (node (node (lf 37558923) (lf 214297) (lf 37558923) (lf 37558923)) (node (lf 8245123388097674) (lf 12389944682520) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275679903) (lf 13768073439260) (lf 34275679903) (lf 34275679903)) (node (lf 29151847) (lf 8951011720338490) (lf 29151847) (lf 29151847))) (node (node (lf 75283) (lf 218453) (lf 75283) (lf 75283)) (node (lf 8386960926004390) (lf 13767287017518) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5912387943877872708) (lf 6415946446563358) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17486886587566) (lf 6696456399899656) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 41760395) (lf 25812607040) (lf 41760395) (lf 41760395)) (node (lf 32930883237) (lf 6414433812757528) (lf 32930883237) (lf 32930883237)) (node (lf 58963) (lf 8879678487035944) (lf 58963) (lf 58963)) (node (lf 65400563) (lf 9020275853130772) (lf 65400563) (lf 65400563)))) (node (node (node (lf 18106885) (lf 17557085609150) (lf 13080607617074) (lf 18106885)) (node (lf 7661178377) (lf 14182431890484) (lf 7661178377) (lf 7661178377)) (node (lf 32801309) (lf 11566088993820) (lf 32801309) (lf 32801309)) (node (lf 52837) (lf 8883527583068206) (lf 52837) (lf 52837))) (node (node (lf 23257750155) (lf 204071) (lf 23257750155) (lf 23257750155)) (node (lf 16241464267916) (lf 25002275868) (lf 16241464267916) (lf 16241464267916)) (node (lf 33337) (lf 14593515615260) (lf 33337) (lf 33337)) (node (lf 6489412817325690920) (lf 8951424842508352) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 4974933053048890372) (lf 200045) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25950509737) (lf 14592994486326) (lf 25950509737) (lf 25950509737)) (node (lf 104011) (lf 7050089782607902) (lf 104011) (lf 104011)) (node (lf 27566641) (lf 13074970472456) (lf 27566641) (lf 27566641))) (node (node (lf 25543128214) (lf 13216056901656) (lf 25543128214) (lf 25543128214)) (node (lf 25683650215) (lf 8737289582694424) (lf 25683650215) (lf 25683650215)) (node (lf 16796599297172) (lf 17065829265454) (lf 16796599297172) (lf 16796599297172)) (node (lf 6777925770117435448) (lf 6697284791723044) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 43848327) (lf 67501761) (lf 16386939738168) (lf 43848327)) (node (lf 23800925833) (lf 17068651507770) (lf 23800925833) (lf 23800925833)) (node (lf 8471211567) (lf 12804386476060) (lf 8471211567) (lf 8471211567)) (node (lf 124647) (lf 8950048842350644) (lf 124647) (lf 124647))) (node (node (lf 23526186631) (lf 198969) (lf 23526186631) (lf 23526186631)) (node (lf 14910510631) (lf 14177456397342) (lf 14910510631) (lf 14910510631)) (node (lf 102083) (lf 17070110579740) (lf 102083) (lf 102083)) (node (lf 29152811) (lf 22033494052) (lf 29152811) (lf 29152811))) (node (node (lf 8139287) (lf 203659) (lf 8139287) (lf 8139287)) (node (lf 32662973107) (lf 17480554708032) (lf 32662973107) (lf 32662973107)) (node (lf 27970341004) (lf 11980318465064) (lf 27970341004) (lf 27970341004)) (node (lf 16808995381) (lf 8389841758244872) (lf 16808995381) (lf 16808995381))) (node (node (lf 13569905189) (lf 25786598940) (lf 13569905189) (lf 13569905189)) (node (lf 8739122729) (lf 6767377047903256) (lf 8739122729) (lf 8739122729)) (node (lf 108183) (lf 14181221833786) (lf 108183) (lf 108183)) (node (lf 33356411) (lf 9023439096567844) (lf 33356411) (lf 33356411)))) (node (node (node (lf 20573393541) (lf 222127) (lf 9023582441102416) (lf 20573393541)) (node (lf 10488934797427722) (lf 17481641819208) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 34276212411) (lf 33331146780) (lf 34276212411) (lf 34276212411)) (node (lf 28625445) (lf 8950049110786102) (lf 28625445) (lf 28625445))) (node (node (lf 7259959083209862) (lf 200005) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802498703) (lf 17477333482536) (lf 23802498703) (lf 23802498703)) (node (lf 54366919) (lf 11980315843614) (lf 54366919) (lf 54366919)) (node (lf 66444005) (lf 9016838268655624) (lf 66444005) (lf 66444005))) (node (node (lf 6564361) (lf 213375) (lf 6564361) (lf 6564361)) (node (lf 7664330261) (lf 23125309464) (lf 7664330261) (lf 7664330261)) (node (lf 16383207118022) (lf 8948810281147432) (lf 16383207118022) (lf 16383207118022)) (node (lf 34021427925) (lf 8389842563551246) (lf 34021427925) (lf 34021427925))) (node (node (lf 8033879178167428) (lf 13216058474526) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5622748059043647512) (lf 7049401782529048) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 111305) (lf 17070124232782) (lf 111305) (lf 111305)) (node (lf 32831093) (lf 8597104265027626) (lf 32831093) (lf 32831093)))))) (node (node (node (node (node (lf 5637) (lf 6849983639570143324) (lf 9020691122784298) (lf 5637)) (node (lf 5298136284355380230) (lf 17068644167710) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 95803) (lf 8949357889481752) (lf 95803) (lf 95803)) (node (lf 65385113) (lf 17350639286392) (lf 65385113) (lf 65385113))) (node (node (lf 27017945737) (lf 204045) (lf 9023998784497774) (lf 27017945737)) (node (lf 25144679083) (lf 17070935568468) (lf 25144679083) (lf 25144679083)) (node (lf 34276212399) (lf 12805191785500) (lf 34276212399) (lf 34276212399)) (node (lf 64344805) (lf 8883528656810038) (lf 64344805) (lf 64344805))) (node (node (lf 28097979023) (lf 211273) (lf 28097979023) (lf 28097979023)) (node (lf 25681548967) (lf 25814966336) (lf 25681548967) (lf 25681548967)) (node (lf 60657287) (lf 13767022252062) (lf 60657287) (lf 60657287)) (node (lf 122479) (lf 9017388024473608) (lf 122479) (lf 122479))) (node (node (lf 29165431433) (lf 26212376600) (lf 29165431433) (lf 29165431433)) (node (lf 7126927893) (lf 13214557419544) (lf 7126927893) (lf 7126927893)) (node (lf 107089) (lf 6767928951204904) (lf 107089) (lf 107089)) (node (lf 8883537143515316) (lf 8596276678510612) (lf 8883537143515316) (lf 8883537143515316)))) (node (node (node (lf 83595) (lf 34560931567) (lf 9020691928090672) (lf 83595)) (node (lf 8104385361822854) (lf 33331168888) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17205419660442) (lf 8739488605966360) (lf 17205419660442) (lf 17205419660442)) (node (lf 24422941) (lf 7261198164197422) (lf 24422941) (lf 24422941))) (node (node (lf 44899979) (lf 217375) (lf 44899979) (lf 44899979)) (node (lf 31856089771) (lf 14176651090968) (lf 31856089771) (lf 31856089771)) (node (lf 8950050333482142) (lf 17478939338780) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 61198023) (lf 7261750335934528) (lf 61198023) (lf 61198023))) (node (node (lf 40709779) (lf 210267) (lf 40709779) (lf 40709779)) (node (lf 90673) (lf 17478138788910) (lf 90673) (lf 90673)) (node (lf 31325523593) (lf 8878852511131678) (lf 31325523593) (lf 31325523593)) (node (lf 33873517) (lf 6204150064894984) (lf 33873517) (lf 33873517))) (node (node (lf 14875) (lf 33337188472) (lf 14875) (lf 14875)) (node (lf 32796664980) (lf 7469964983286808) (lf 32796664980) (lf 32796664980)) (node (lf 109141) (lf 8739903070313512) (lf 109141) (lf 109141)) (node (lf 64874167) (lf 9023574388038676) (lf 64874167) (lf 64874167)))) (node (node (node (lf 39131781) (lf 33881721) (lf 15968447265848) (lf 39131781)) (node (lf 14105727525) (lf 13426115510326) (lf 14105727525) (lf 14105727525)) (node (lf 21732014450716) (lf 12803044293660) (lf 21732014450716) (lf 21732014450716)) (node (lf 58983) (lf 8738255413472308) (lf 58983) (lf 58983))) (node (node (lf 45425293) (lf 216367) (lf 45425293) (lf 45425293)) (node (lf 8468586027) (lf 33323806748) (lf 8468586027) (lf 8468586027)) (node (lf 17331155505) (lf 14182002491420) (lf 17331155505) (lf 17331155505)) (node (lf 31332864681) (lf 8951425916250184) (lf 31332864681) (lf 31332864681))) (node (node (lf 24333593221) (lf 211313) (lf 24333593221) (lf 24333593221)) (node (lf 12186746441872) (lf 13768897630266) (lf 12186746441872) (lf 12186746441872)) (node (lf 54367883) (lf 8950045889560606) (lf 54367883) (lf 54367883)) (node (lf 12956659544530992) (lf 17610473238536) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 17055261) (lf 14594741413912) (lf 17055261) (lf 17055261)) (node (lf 33201942183) (lf 12530070088728) (lf 33201942183) (lf 33201942183)) (node (lf 45591) (lf 13218343845940) (lf 45591) (lf 45591)) (node (lf 33485089513) (lf 16377276035108) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 43855495) (lf 17695063011520) (lf 8388199738548286) (lf 43855495)) (node (lf 31317117577) (lf 14182435036224) (lf 31317117577) (lf 31317117577)) (node (lf 17062196767) (lf 17065010286620) (lf 17062196767) (lf 17062196767)) (node (lf 120483) (lf 8954172010985524) (lf 120483) (lf 120483))) (node (node (lf 23529856651) (lf 199997) (lf 23529856651) (lf 23529856651)) (node (lf 14914706983) (lf 23129563176) (lf 14914706983) (lf 14914706983)) (node (lf 5840189336398889988) (lf 17483234322460) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62772939) (lf 31165818424) (lf 62772939) (lf 62772939))) (node (node (lf 40185479) (lf 217465) (lf 40185479) (lf 40185479)) (node (lf 32664022707) (lf 14596215711822) (lf 32664022707) (lf 32664022707)) (node (lf 106063) (lf 13767024873512) (lf 106063) (lf 106063)) (node (lf 6705727163172169780) (lf 11426238319628) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 10280715586651140) (lf 26894700572) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16255315481) (lf 8878439388961816) (lf 16255315481) (lf 16255315481)) (node (lf 111193) (lf 13769710276672) (lf 111193) (lf 111193)) (node (lf 66976507) (lf 6697285060158502) (lf 66976507) (lf 66976507))))) (node (node (node (node (lf 9739) (lf 17626208790764) (lf 9023439901874218) (lf 9739)) (node (lf 5299825684776764422) (lf 13423695911976) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 15488539) (lf 7471889128649752) (lf 15488539) (lf 15488539)) (node (lf 63059) (lf 6767792317556782) (lf 63059) (lf 63059))) (node (node (lf 7048438653193348) (lf 198933) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31590275755) (lf 17488612752508) (lf 31590275755) (lf 31590275755)) (node (lf 34275686071) (lf 14591904996380) (lf 34275686071) (lf 34275686071)) (node (lf 62245573) (lf 7472306008916026) (lf 62245573) (lf 62245573))) (node (node (lf 28097979017) (lf 210255) (lf 28097979017) (lf 28097979017)) (node (lf 32128196267) (lf 33331159160) (lf 32128196267) (lf 32128196267)) (node (lf 14112034373) (lf 17340435068958) (lf 14112034373) (lf 14112034373)) (node (lf 17074789935) (lf 7329637663262728) (lf 17074789935) (lf 17074789935))) (node (node (lf 14863981684872) (lf 45172368) (lf 14863981684872) (lf 14863981684872)) (node (lf 30700085) (lf 17062862796824) (lf 30700085) (lf 30700085)) (node (lf 54894281) (lf 6768203829113896) (lf 54894281) (lf 54894281)) (node (lf 8883537139837108) (lf 12251945788436) (lf 8883537139837108) (lf 8883537139837108)))) (node (node (node (lf 6836920372497540) (lf 34560925375) (lf 9021516561817648) (lf 6836920372497540)) (node (lf 6587436581) (lf 13424502794286) (lf 6587436581) (lf 6587436581)) (node (lf 17069597) (lf 8951007156935704) (lf 17069597) (lf 17069597)) (node (lf 48671) (lf 8950048037044270) (lf 48671) (lf 48671))) (node (node (lf 7118946179815563) (lf 202021) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23801973389) (lf 17475185998872) (lf 23801973389) (lf 23801973389)) (node (lf 33343) (lf 14592978742300) (lf 33343) (lf 33343)) (node (lf 64868007) (lf 8950600208781376) (lf 64868007) (lf 64868007))) (node (node (lf 76309) (lf 220075) (lf 76309) (lf 76309)) (node (lf 20899323730984) (lf 13768092323892) (lf 20899323730984) (lf 20899323730984)) (node (lf 31325522569) (lf 7471615056047134) (lf 31325522569) (lf 31325522569)) (node (lf 29151793) (lf 7330049980126216) (lf 29151793) (lf 29151793))) (node (node (lf 24394253) (lf 34142494846) (lf 24394253) (lf 24394253)) (node (lf 7664854567) (lf 11842338443288) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 8953895522463784) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8953906156129462) (lf 8174203796737060) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 51718789) (lf 17346916929) (lf 15970863194168) (lf 51718789)) (node (lf 7663276553) (lf 17479217511478) (lf 7663276553) (lf 7663276553)) (node (lf 8740697631) (lf 14589757504540) (lf 8740697631) (lf 8740697631)) (node (lf 6381115388755739682) (lf 8738530291381300) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10615537167) (lf 199987) (lf 10615537167) (lf 10615537167)) (node (lf 6589009423) (lf 23126941726) (lf 6589009423) (lf 6589009423)) (node (lf 34410429616) (lf 17480549957660) (lf 34410429616) (lf 34410429616)) (node (lf 17073763356840) (lf 8883532683341908) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 12389946041476) (lf 218023) (lf 12389946041476) (lf 12389946041476)) (node (lf 91699) (lf 17342310447162) (lf 91699) (lf 91699)) (node (lf 62232261) (lf 8951007962242078) (lf 62232261) (lf 62232261)) (node (lf 65923827) (lf 7331836686534664) (lf 65923827) (lf 65923827))) (node (node (lf 20003) (lf 26213891100) (lf 20003) (lf 20003)) (node (lf 16929599868054) (lf 14179337542680) (lf 16929599868054) (lf 16929599868054)) (node (lf 6165082517612825622) (lf 12806295417910) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34559349465) (lf 9020278000614436) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 9808654857) (lf 201607) (lf 9023992342046782) (lf 9808654857)) (node (lf 15965644998792) (lf 17343120734272) (lf 15965644998792) (lf 15965644998792)) (node (lf 17062190623) (lf 24204306460) (lf 17062190623) (lf 17062190623)) (node (lf 8530729332999330) (lf 8879268049220662) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27829018247) (lf 208189) (lf 27829018247) (lf 27829018247)) (node (lf 5444222897855679502) (lf 12804409029672) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 30791799493) (lf 11842340016158) (lf 30791799493) (lf 30791799493)) (node (lf 8812479994762410) (lf 16246166313022) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41758343) (lf 201607) (lf 41758343) (lf 41758343)) (node (lf 8527424343074466) (lf 17345800108116) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6020685853485730830) (lf 17340437690408) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34021435061) (lf 9023160997433356) (lf 34021435061) (lf 34021435061))) (node (node (lf 24337795717) (lf 33328787484) (lf 24337795717) (lf 24337795717)) (node (lf 7664325145) (lf 6767789364766744) (lf 7664325145) (lf 7664325145)) (node (lf 31765065) (lf 17343123093568) (lf 31765065) (lf 31765065)) (node (lf 66975475) (lf 17614499770406) (lf 66975475) (lf 66975475))))) (node (node (node (node (lf 75397) (lf 34426185964) (lf 16241447170096) (lf 75397)) (node (lf 24606232199) (lf 23399056942) (lf 24606232199) (lf 24606232199)) (node (lf 33738815155) (lf 7050088977301528) (lf 33738815155) (lf 33738815155)) (node (lf 108235) (lf 6767929756511278) (lf 108235) (lf 108235))) (node (node (lf 71179) (lf 206101) (lf 71179) (lf 71179)) (node (lf 31590274699) (lf 11565310955544) (lf 31590274699) (lf 31590274699)) (node (lf 25683648159) (lf 12531118139420) (lf 25683648159) (lf 25683648159)) (node (lf 60132005) (lf 7472855764734010) (lf 60132005) (lf 60132005))) (node (node (lf 14317311564940) (lf 211285) (lf 14317311564940) (lf 14317311564940)) (node (lf 32123997839) (lf 12530336427054) (lf 32123997839) (lf 32123997839)) (node (lf 10890807817) (lf 6767377853209630) (lf 10890807817) (lf 10890807817)) (node (lf 34288291503) (lf 5992768952880136) (lf 34288291503) (lf 34288291503))) (node (node (lf 15481371) (lf 24201994292) (lf 15481371) (lf 15481371)) (node (lf 30698021) (lf 11840996260888) (lf 30698021) (lf 30698021)) (node (lf 107153) (lf 7261197358891048) (lf 107153) (lf 107153)) (node (lf 31780455) (lf 15962810118164) (lf 31780455) (lf 31780455)))) (node (node (node (lf 18094597) (lf 17626477227198) (lf 9023165829271600) (lf 18094597)) (node (lf 7663276583) (lf 17343526271022) (lf 7663276583) (lf 7663276583)) (node (lf 32798237) (lf 8883524630278168) (lf 32798237) (lf 32798237)) (node (lf 131288) (lf 8739903875619886) (lf 131288) (lf 131288))) (node (node (lf 35977697802) (lf 197927) (lf 35977697802) (lf 35977697802)) (node (lf 12117892221068) (lf 23391656988) (lf 12117892221068) (lf 12117892221068)) (node (lf 17331158585) (lf 13219120837660) (lf 17331158585) (lf 17331158585)) (node (lf 31773225) (lf 8951012525644864) (lf 31773225) (lf 31773225))) (node (node (lf 11422415381) (lf 201065) (lf 11422415381) (lf 11422415381)) (node (lf 25950510761) (lf 17478944095284) (lf 25950510761) (lf 25950510761)) (node (lf 8177095005538440) (lf 7471889933956126) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33872433) (lf 7330462296989704) (lf 33872433) (lf 33872433))) (node (node (lf 25677346447) (lf 13424765463576) (lf 25677346447) (lf 25677346447)) (node (lf 5588619149531696150) (lf 6766964731039768) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 32939281045) (lf 13217538539566) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 12116654317604) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 10231303) (lf 34560932545) (lf 16386402865208) (lf 10231303)) (node (lf 23800925861) (lf 13770116599866) (lf 23800925861) (lf 23800925861)) (node (lf 17062723127) (lf 23129509916) (lf 17062723127) (lf 17062723127)) (node (lf 117443) (lf 7472305203609652) (lf 117443) (lf 117443))) (node (node (lf 23526186635) (lf 214327) (lf 23526186635) (lf 23526186635)) (node (lf 14911036943) (lf 12803066852382) (lf 14911036943) (lf 14911036943)) (node (lf 67207856) (lf 17344184225820) (lf 67207856) (lf 67207856)) (node (lf 32299627) (lf 14527762571272) (lf 32299627) (lf 32299627))) (node (node (lf 14592727393412) (lf 202101) (lf 14592727393412) (lf 14592727393412)) (node (lf 5516420680164066322) (lf 14594336663616) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 54889101) (lf 8883525435584542) (lf 54889101) (lf 54889101)) (node (lf 8813030826419378) (lf 8388192490790920) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 85667) (lf 26220194844) (lf 85667) (lf 85667)) (node (lf 7664855593) (lf 17477872450584) (lf 7664855593) (lf 7664855593)) (node (lf 111255) (lf 17341780916278) (lf 111255) (lf 111255)) (node (lf 17625670865112) (lf 8388196248887332) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 22722974343) (lf 209815) (lf 8600957656027216) (lf 22722974343)) (node (lf 7931188747) (lf 14183106911304) (lf 7931188747) (lf 7931188747)) (node (lf 25954186935) (lf 26888671260) (lf 25954186935) (lf 25954186935)) (node (lf 27576869) (lf 7472305472045110) (lf 27576869) (lf 27576869))) (node (node (lf 7259957204161670) (lf 209815) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23802500751) (lf 14591115438120) (lf 23802500751) (lf 23802500751)) (node (lf 8036632260609156) (lf 7048440515153950) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 66444011) (lf 16799551514734) (lf 66444011) (lf 66444011))) (node (node (lf 78361) (lf 219517) (lf 78361) (lf 78361)) (node (lf 92725) (lf 17488607771772) (lf 92725) (lf 92725)) (node (lf 27836386959) (lf 7471066642406440) (lf 27836386959) (lf 27836386959)) (node (lf 33484557013) (lf 15962004811790) (lf 33484557013) (lf 33484557013))) (node (node (lf 30783392389) (lf 34134096924) (lf 30783392389) (lf 30783392389)) (node (lf 16257413673) (lf 8878851705825304) (lf 16257413673) (lf 16257413673)) (node (lf 56994505) (lf 17069318926408) (lf 56994505) (lf 56994505)) (node (lf 65918651) (lf 9023164487094310) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 75399) (lf 6886012574028577854) (lf 7331429738380336) (lf 75399)) (node (lf 31050256007) (lf 25814976064) (lf 31050256007) (lf 31050256007)) (node (lf 33737762475) (lf 8879676339552280) (lf 33737762475) (lf 33737762475)) (node (lf 104091) (lf 7471892081439790) (lf 104091) (lf 104091))) (node (node (lf 40704651) (lf 218393) (lf 40704651) (lf 40704651)) (node (lf 8245948021818506) (lf 12527383637016) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 6768549873409182) (lf 14180391872540) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 27577895) (lf 8740317803096122) (lf 27577895) (lf 27577895))) (node (node (lf 13380115) (lf 221525) (lf 13380115) (lf 13380115)) (node (lf 8385998717799566) (lf 14179603881006) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5912387943877872648) (lf 6556683935967262) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16455422287022) (lf 7329775102217224) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 49102491) (lf 26222862400) (lf 49102491) (lf 49102491)) (node (lf 32930883221) (lf 6555171302161432) (lf 32930883221) (lf 32930883221)) (node (lf 109267) (lf 8950047231737896) (lf 109267) (lf 109267)) (node (lf 66974455) (lf 8177087867297812) (lf 66974455) (lf 66974455)))) (node (node (node (lf 37032581) (lf 131713) (lf 16379155083314) (lf 37032581)) (node (lf 14107824679) (lf 17478949076020) (lf 14107824679) (lf 14107824679)) (node (lf 32795165) (lf 23126883356) (lf 32795165) (lf 32795165)) (node (lf 54885) (lf 8953896327770158) (lf 54885) (lf 54885))) (node (node (lf 38083211) (lf 197931) (lf 38083211) (lf 38083211)) (node (lf 16241060825228) (lf 25807585308) (lf 16241060825228) (lf 16241060825228)) (node (lf 33849913) (lf 17067426214940) (lf 33849913) (lf 33849913)) (node (lf 33481412297) (lf 8883529998987328) (lf 33481412297) (lf 33481412297))) (node (node (lf 4974933053049678340) (lf 203117) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 23801975441) (lf 17066895667254) (lf 23801975441) (lf 23801975441)) (node (lf 28089931) (lf 7261196016713758) (lf 28089931) (lf 28089931)) (node (lf 12956659814027344) (lf 14311925772296) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 25543128206) (lf 13214558224408) (lf 25543128206) (lf 25543128206)) (node (lf 25683650199) (lf 8878027072098328) (lf 25683650199) (lf 25683650199)) (node (lf 8599858840176788) (lf 17340707174446) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117427256) (lf 8386134664569892) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 52236935) (lf 67500793) (lf 17624968783928) (lf 52236935)) (node (lf 31319216807) (lf 17343529416762) (lf 31319216807) (lf 31319216807)) (node (lf 8471211551) (lf 13216704909340) (lf 8471211551) (lf 8471211551)) (node (lf 118467) (lf 7472854959427636) (lf 118467) (lf 118467))) (node (node (lf 27821153927) (lf 201017) (lf 27821153927) (lf 27821153927)) (node (lf 8468059663) (lf 14589773260830) (lf 8468059663) (lf 8468059663)) (node (lf 104131) (lf 17344989535260) (lf 104131) (lf 104131)) (node (lf 28087851) (lf 14523475451942) (lf 28087851) (lf 28087851))) (node (node (lf 14430743) (lf 211321) (lf 14430743) (lf 14430743)) (node (lf 25146254995) (lf 14595410405448) (lf 25146254995) (lf 25146254995)) (node (lf 16245766850700) (lf 12392635328552) (lf 16245766850700) (lf 16245766850700)) (node (lf 16271059509) (lf 9023160460562440) (lf 16271059509) (lf 16271059509))) (node (node (lf 10277415441155076) (lf 25812566044) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 8739122713) (lf 7048852026711064) (lf 8739122713) (lf 8739122713)) (node (lf 126663) (lf 14593538697274) (lf 126663) (lf 126663)) (node (lf 32831091) (lf 9023576535522340) (lf 32831091) (lf 32831091)))) (node (node (node (lf 22720877189) (lf 211867) (lf 8390129521055848) (lf 22720877189)) (node (lf 10492234943714850) (lf 14596229081166) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 25954184879) (lf 33868019740) (lf 25954184879) (lf 25954184879)) (node (lf 30722629) (lf 7472855227863094) (lf 30722629) (lf 30722629))) (node (node (lf 19499129481) (lf 202053) (lf 19499129481) (lf 19499129481)) (node (lf 32124526247) (lf 23399047214) (lf 32124526247) (lf 32124526247)) (node (lf 60658375) (lf 12392632707102) (lf 60658375) (lf 60658375)) (node (lf 34019330733) (lf 9776433994760) (lf 34019330733) (lf 34019330733))) (node (node (lf 14955029) (lf 215423) (lf 14955029) (lf 14955029)) (node (lf 15718443571) (lf 11977602119704) (lf 15718443571) (lf 15718443571)) (node (lf 14321487285390) (lf 6767791512250408) (lf 14321487285390) (lf 14321487285390)) (node (lf 34021427893) (lf 9023436143777806) (lf 34021427893) (lf 34021427893))) (node (node (lf 8034428933981316) (lf 13426109218846) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5624718865320142888) (lf 7260508016634904) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 127705) (lf 17345002141774) (lf 127705) (lf 127705)) (node (lf 33880693) (lf 15965762908202) (lf 33880693) (lf 33880693)))))) (node (node (node (node (node (lf 9733) (lf 34560407285) (lf 8177090820087850) (lf 9733)) (node (lf 5299825684777029154) (lf 17343522076702) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16545331) (lf 6768201681630232) (lf 16545331) (lf 16545331)) (node (lf 48733) (lf 17488078240888) (lf 48733) (lf 48733))) (node (node (lf 27022140041) (lf 206093) (lf 27022140041) (lf 27022140041)) (node (lf 23533541003) (lf 17345813477460) (lf 23533541003) (lf 23533541003)) (node (lf 34276212383) (lf 13217510218780) (lf 34276212383) (lf 34276212383)) (node (lf 61196997) (lf 8954172279420982) (lf 61196997) (lf 61196997))) (node (node (lf 23794621065) (lf 214345) (lf 23794621065) (lf 23794621065)) (node (lf 23533014671) (lf 26888708168) (lf 23533014671) (lf 23533014671)) (node (lf 8106588688450694) (lf 14179339115550) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33349199) (lf 5851894024521736) (lf 33349199) (lf 33349199))) (node (node (lf 20574709896) (lf 42803228) (lf 20574709896) (lf 20574709896)) (node (lf 15717393957) (lf 13764315330584) (lf 15717393957) (lf 15717393957)) (node (lf 21274185) (lf 7471616398224424) (lf 21274185) (lf 21274185)) (node (lf 8883537143507124) (lf 6203876797598740) (lf 8883537143507124) (lf 8883537143507124)))) (node (node (node (lf 99979) (lf 34560931519) (lf 8177091625394224) (lf 99979)) (node (lf 8104935117636742) (lf 33337202808) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17205014647962) (lf 8950594840072216) (lf 17205014647962) (lf 17205014647962)) (node (lf 32815645) (lf 7472304398303278) (lf 32815645) (lf 32815645))) (node (node (lf 53288587) (lf 218399) (lf 53288587) (lf 53288587)) (node (lf 23264578189) (lf 14588967954456) (lf 23264578189) (lf 23264578189)) (node (lf 8949980942916766) (lf 12806265531420) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61197991) (lf 7472856570040384) (lf 61197991) (lf 61197991))) (node (node (lf 47001235) (lf 212315) (lf 47001235) (lf 47001235)) (node (lf 12869161) (lf 12531141733428) (lf 12869161) (lf 12869161)) (node (lf 31327621829) (lf 8949221255833630) (lf 31327621829) (lf 31327621829)) (node (lf 29153873) (lf 11700579357704) (lf 29153873) (lf 29153873))) (node (node (lf 14869) (lf 33865670780) (lf 14869) (lf 14869)) (node (lf 32796657812) (lf 8736602387921944) (lf 32796657812) (lf 32796657812)) (node (lf 15725791765) (lf 8740315387177000) (lf 15725791765) (lf 15725791765)) (node (lf 66973415) (lf 9023986704902164) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43326085) (lf 17347441217) (lf 16380765699128) (lf 43326085)) (node (lf 7661177353) (lf 14182432414774) (lf 7661177353) (lf 7661177353)) (node (lf 97855) (lf 13215362726940) (lf 97855) (lf 97855)) (node (lf 52803) (lf 8878992902876212) (lf 52803) (lf 52803))) (node (node (lf 45423237) (lf 198961) (lf 45423237) (lf 45423237)) (node (lf 6589011471) (lf 33860679708) (lf 6589011471) (lf 6589011471)) (node (lf 33849913) (lf 14594320924700) (lf 33849913) (lf 33849913)) (node (lf 17073763371208) (lf 8740320487450702) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 28628560517) (lf 213361) (lf 28628560517) (lf 28628560517)) (node (lf 13217941772432) (lf 14181214493754) (lf 13217941772432) (lf 13217941772432)) (node (lf 54892229) (lf 7472852006637598) (lf 54892229) (lf 54892229)) (node (lf 124531) (lf 6909211901459464) (lf 124531) (lf 124531))) (node (node (lf 17055257) (lf 17068642594840) (lf 17055257) (lf 17055257)) (node (lf 13081309170838) (lf 12804947997720) (lf 13081309170838) (lf 13081309170838)) (node (lf 60999) (lf 14592733390900) (lf 60999) (lf 60999)) (node (lf 34559356649) (lf 16789594468388) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 52252295) (lf 197891) (lf 8389849006002238) (lf 52252295)) (node (lf 31319216777) (lf 14594751899712) (lf 31319216777) (lf 31319216777)) (node (lf 8470158879) (lf 17339889242140) (lf 8470158879) (lf 8470158879)) (node (lf 124611) (lf 6768205708162102) (lf 124611) (lf 124611))) (node (node (lf 27824823947) (lf 203069) (lf 27824823947) (lf 27824823947)) (node (lf 14910508559) (lf 11979775302696) (lf 14910508559) (lf 14910508559)) (node (lf 11406619796866052) (lf 17350626701340) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 62772907) (lf 31999188024) (lf 62772907) (lf 62772907))) (node (node (lf 48050839) (lf 219513) (lf 48050839) (lf 48050839)) (node (lf 32662972051) (lf 17070116892750) (lf 32662972051) (lf 32662972051)) (node (lf 14918915599) (lf 14179341737000) (lf 14918915599) (lf 14918915599)) (node (lf 6705727369733253172) (lf 17611010109452) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 24338846373) (lf 27700010012) (lf 24338846373) (lf 24338846373)) (node (lf 8739121705) (lf 8948808133663768) (lf 8739121705) (lf 8739121705)) (node (lf 23374409) (lf 14182027140160) (lf 23374409) (lf 23374409)) (node (lf 66451187) (lf 13078997004326) (lf 66451187) (lf 66451187))))) (node (node (node (node (lf 4650039322884967428) (lf 34426189044) (lf 9023577340828714) (lf 4650039322884967428)) (node (lf 24607806119) (lf 13425306530856) (lf 24607806119) (lf 24607806119)) (node (lf 8471209515) (lf 8738526533284888) (lf 8471209515) (lf 8471209515)) (node (lf 63051) (lf 7049267296364590) (lf 63051) (lf 63051))) (node (node (lf 7048439726935172) (lf 199957) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31586604683) (lf 17488621141116) (lf 31586604683) (lf 31586604683)) (node (lf 25684696735) (lf 17065815596060) (lf 25684696735) (lf 25684696735)) (node (lf 62245541) (lf 8738943413551162) (lf 62245541) (lf 62245541))) (node (node (lf 12114126772360) (lf 215375) (lf 12114126772360) (lf 12114126772360)) (node (lf 32123999887) (lf 33868030076) (lf 32123999887) (lf 32123999887)) (node (lf 9816541705) (lf 17477874023454) (lf 9816541705) (lf 9816541705)) (node (lf 34288293583) (lf 8174062599686152) (lf 34288293583) (lf 34288293583))) (node (node (lf 29031214216) (lf 51206288) (lf 29031214216) (lf 29031214216)) (node (lf 7664323093) (lf 17337741752344) (lf 7664323093) (lf 7664323093)) (node (lf 54894225) (lf 7049678807921704) (lf 54894225) (lf 54894225)) (node (lf 126583) (lf 6697282644239380) (lf 126583) (lf 126583)))) (node (node (node (lf 68101) (lf 34291441343) (lf 8319478382252080) (lf 68101)) (node (lf 7661178405) (lf 13425308103726) (lf 7661178405) (lf 7661178405)) (node (lf 32801339) (lf 8740313239693336) (lf 32801339) (lf 32801339)) (node (lf 67482321) (lf 7472854154121262) (lf 67482321) (lf 67482321))) (node (node (lf 72205) (lf 204069) (lf 72205) (lf 72205)) (node (lf 31856089765) (lf 21244165148) (lf 31856089765) (lf 31856089765)) (node (lf 33849919) (lf 17066889341980) (lf 33849919) (lf 33849919)) (node (lf 60657319) (lf 7473268886903872) (lf 60657319) (lf 60657319))) (node (node (lf 7121154581) (lf 197987) (lf 7121154581) (lf 7121154581)) (node (lf 23802501801) (lf 14592726050868) (lf 23802501801) (lf 23802501801)) (node (lf 31327621769) (lf 8878989950086174) (lf 31327621769) (lf 31327621769)) (node (lf 29139505) (lf 8174474916549640) (lf 29139505) (lf 29139505))) (node (node (lf 81439) (lf 26212317208) (lf 81439) (lf 81439)) (node (lf 8470687271) (lf 6133646028722200) (lf 8470687271) (lf 8470687271)) (node (lf 6128982939130169364) (lf 12392904812590) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 127609) (lf 8385310030842916) (lf 127609) (lf 127609)))) (node (node (node (lf 51726981) (lf 33880641) (lf 16245742149688) (lf 51726981)) (node (lf 14107828777) (lf 17480967322678) (lf 14107828777) (lf 14107828777)) (node (lf 17062723131) (lf 17063668104220) (lf 17062723131) (lf 17062723131)) (node (lf 118501) (lf 8879267780785204) (lf 118501) (lf 118501))) (node (node (lf 9502945590383622) (lf 202035) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 14911036967) (lf 11978433125406) (lf 14911036967) (lf 14911036967)) (node (lf 67207870) (lf 14183076237340) (lf 67207870) (lf 67207870)) (node (lf 17073762832552) (lf 8953901428043860) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 14588969297028) (lf 219505) (lf 14588969297028) (lf 14588969297028)) (node (lf 7933291059) (lf 17479749401658) (lf 7933291059) (lf 7933291059)) (node (lf 53316237) (lf 8740314044999710) (lf 53316237) (lf 53316237)) (node (lf 64349875) (lf 8387367857063944) (lf 64349875) (lf 64349875))) (node (node (lf 22051) (lf 23396637724) (lf 22051) (lf 22051)) (node (lf 16930540702870) (lf 14591654406168) (lf 16930540702870) (lf 16930540702870)) (node (lf 111315) (lf 13218612281398) (lf 111315) (lf 111315)) (node (lf 17625670871272) (lf 9020690317477924) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 20573393543) (lf 203659) (lf 9023443391535172) (lf 20573393543)) (node (lf 15966585310344) (lf 17343530989632) (lf 15966585310344) (lf 15966585310344)) (node (lf 5730834862954798110) (lf 24472742940) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 117349) (lf 8949636793922614) (lf 117349) (lf 117349))) (node (node (lf 27829026447) (lf 197951) (lf 27829026447) (lf 27829026447)) (node (lf 5444222897720151054) (lf 13216725893160) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 28641168005) (lf 6344753068134430) (lf 28641168005) (lf 28641168005)) (node (lf 121453) (lf 16383605267518) (lf 121453) (lf 121453))) (node (node (lf 48053911) (lf 211325) (lf 48053911) (lf 48053911)) (node (lf 8527149196461202) (lf 17483239062612) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105873039) (lf 17477876644904) (lf 28105873039) (lf 28105873039)) (node (lf 32947153589) (lf 9023985631160332) (lf 32947153589) (lf 32947153589))) (node (node (lf 30783394469) (lf 33337176092) (lf 30783394469) (lf 30783394469)) (node (lf 16255314473) (lf 7049264343574552) (lf 16255314473) (lf 16255314473)) (node (lf 23368217) (lf 17480562048064) (lf 23368217) (lf 23368217)) (node (lf 66975467) (lf 8175853332626470) (lf 66975467) (lf 66975467))))) (node (node (node (node (lf 83589) (lf 130687) (lf 16378886647856) (lf 83589)) (node (lf 31052354215) (lf 26218158126) (lf 31052354215) (lf 31052354215)) (node (lf 25684694683) (lf 7261195211407384) (lf 25684694683) (lf 25684694683)) (node (lf 128723) (lf 8738254608165934) (lf 128723) (lf 128723))) (node (node (lf 11278859) (lf 211225) (lf 11278859) (lf 11278859)) (node (lf 6556273527833738) (lf 23125368856) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275684015) (lf 12805997094940) (lf 34275684015) (lf 34275684015)) (node (lf 8601235784829092) (lf 8739493169369146) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14317311564936) (lf 212309) (lf 14317311564936) (lf 14317311564936)) (node (lf 32128196239) (lf 12805214336046) (lf 32128196239) (lf 32128196239)) (node (lf 14112033289) (lf 8737702704864286) (lf 14112033289) (lf 14112033289)) (node (lf 34288279215) (lf 6203875186985992) (lf 34288279215) (lf 34288279215))) (node (node (lf 15482395) (lf 25007300666) (lf 15482395) (lf 15482395)) (node (lf 30698005) (lf 6132958833949720) (lf 30698005) (lf 30698005)) (node (lf 54891153) (lf 7472303592996904) (lf 54891153) (lf 54891153)) (node (lf 31780407) (lf 16787446984724) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9710085) (lf 17626477223102) (lf 8390122004863024) (lf 9710085)) (node (lf 6587436553) (lf 13425309676596) (lf 6587436553) (lf 6587436553)) (node (lf 17066525) (lf 8953893374980120) (lf 17066525) (lf 17066525)) (node (lf 131280) (lf 8880641365023790) (lf 131280) (lf 131280))) (node (node (lf 18420581274628) (lf 200999) (lf 18420581274628) (lf 18420581274628)) (node (lf 16241464267940) (lf 24196966428) (lf 16241464267940) (lf 16241464267940)) (node (lf 17071665) (lf 13768878748700) (lf 17071665) (lf 17071665)) (node (lf 27562537) (lf 8740318608402496) (lf 27562537) (lf 27562537))) (node (node (lf 4973805503337735172) (lf 204137) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 23802499729) (lf 12806288077878) (lf 23802499729) (lf 23802499729)) (node (lf 8177645701663880) (lf 8879264827995166) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28615217) (lf 8174887233413128) (lf 28615217) (lf 28615217))) (node (node (lf 25677344399) (lf 13425302336536) (lf 25677344399) (lf 25677344399)) (node (lf 5588619561984085014) (lf 7048439709847576) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16796599297220) (lf 13767294357550) (lf 16796599297220) (lf 16796599297220)) (node (lf 17345860153) (lf 8174890991509540) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 37556871) (lf 67501817) (lf 16798721298488) (lf 37556871)) (node (lf 22726658697) (lf 14182433463354) (lf 22726658697) (lf 22726658697)) (node (lf 17062723119) (lf 12392068042780) (lf 17062723119) (lf 17062723119)) (node (lf 117411) (lf 8738942608244788) (lf 117411) (lf 117411))) (node (node (lf 27821153931) (lf 219447) (lf 27821153931) (lf 27821153931)) (node (lf 8468059687) (lf 13215383715870) (lf 8468059687) (lf 8468059687)) (node (lf 35395) (lf 17481623703580) (lf 35395) (lf 35395)) (node (lf 28628555) (lf 14311929716744) (lf 28628555) (lf 28628555))) (node (node (lf 14592728181380) (lf 205173) (lf 14592728181380) (lf 14592728181380)) (node (lf 25146780339) (lf 17068237844544) (lf 25146780339) (lf 25146780339)) (node (lf 62229133) (lf 8953894180286494) (lf 62229133) (lf 62229133)) (node (lf 125557) (lf 8599298724896776) (lf 125557) (lf 125557))) (node (node (lf 87715) (lf 25007256604) (lf 87715) (lf 87715)) (node (lf 7664855577) (lf 6415533324393496) (lf 7664855577) (lf 7664855577)) (node (lf 108231) (lf 17479219870774) (lf 108231) (lf 108231)) (node (lf 17625670340824) (lf 9023164218658852) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 27017941639) (lf 218023) (lf 9023170124238928) (lf 27017941639)) (node (lf 14376787499) (lf 14595423774792) (lf 14376787499) (lf 14376787499)) (node (lf 25954186927) (lf 27693980700) (lf 25954186927) (lf 25954186927)) (node (lf 30726757) (lf 8738942876680246) (lf 30726757) (lf 30726757))) (node (node (lf 7259959083474570) (lf 222127) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32124526251) (lf 17065016619048) (lf 32124526251) (lf 32124526251)) (node (lf 101959) (lf 8737290388000798) (lf 101959) (lf 101959)) (node (lf 34019333805) (lf 17624163474515) (lf 34019333805) (lf 34019333805))) (node (node (lf 6565385) (lf 210303) (lf 6565385) (lf 6565385)) (node (lf 14969395) (lf 10878086297624) (lf 14969395) (lf 14969395)) (node (lf 32132404879) (lf 8737704047041576) (lf 32132404879) (lf 32132404879)) (node (lf 33484556981) (lf 8386956345506830) (lf 33484556981) (lf 33484556981))) (node (node (lf 6345029317903492) (lf 34142485532) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 16257413657) (lf 8949220450527256) (lf 16257413657) (lf 16257413657)) (node (lf 65385173) (lf 17344196835400) (lf 65385173) (lf 65385173)) (node (lf 8954181570909370) (lf 9023439365003302) (lf 8954181570909370) (lf 8954181570909370))))) (node (node (node (node (lf 83591) (lf 6886012574026480702) (lf 8175854674803760) (lf 83591)) (node (lf 31052353159) (lf 26222876736) (lf 31052353159) (lf 31052353159)) (node (lf 13081846043802) (lf 8950045084254232) (lf 13081846043802) (lf 13081846043802)) (node (lf 128667) (lf 8879266975478830) (lf 128667) (lf 128667))) (node (node (lf 44898955) (lf 220441) (lf 44898955) (lf 44898955)) (node (lf 8245948290253962) (lf 12802261546008) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8950050334534830) (lf 14592710305820) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 29150759) (lf 8881055292500026) (lf 29150759) (lf 29150759))) (node (node (lf 39660179) (lf 210263) (lf 39660179) (lf 39660179)) (node (lf 8386960926004366) (lf 14591920744494) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5912387943877871624) (lf 6767790170073118) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17486886575278) (lf 8174200038640648) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 49100435) (lf 27700043854) (lf 49100435) (lf 49100435)) (node (lf 32930876053) (lf 6766277536267288) (lf 32930876053) (lf 32930876053)) (node (lf 108227) (lf 7472853348814888) (lf 108227) (lf 108227)) (node (lf 65400551) (lf 8389843368857620) (lf 65400551) (lf 65400551)))) (node (node (node (lf 39129733) (lf 17347443321) (lf 16791473516594) (lf 39129733)) (node (lf 14103629321) (lf 17480966798388) (lf 14103629321) (lf 14103629321)) (node (lf 21723959814172) (lf 11978407427100) (lf 21723959814172) (lf 21723959814172)) (node (lf 58981) (lf 8954171205679150) (lf 58981) (lf 58981))) (node (node (lf 45423243) (lf 199979) (lf 45423243) (lf 45423243)) (node (lf 16241464264844) (lf 26881331228) (lf 16241464264844) (lf 16241464264844)) (node (lf 33329) (lf 17342305170460) (lf 33329) (lf 33329)) (node (lf 33481412265) (lf 8953898743689280) (lf 33481412265) (lf 33481412265))) (node (node (lf 24333593235) (lf 204141) (lf 24333593235) (lf 24333593235)) (node (lf 25950509713) (lf 17341773576246) (lf 25950509713) (lf 25950509713)) (node (lf 106187) (lf 7472302250819614) (lf 106187) (lf 106187)) (node (lf 12956659814027312) (lf 15961199505416) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 25543126158) (lf 13426107645976) (lf 25543126158) (lf 25543126158)) (node (lf 33201942195) (lf 8948395816800280) (lf 33201942195) (lf 33201942195)) (node (lf 16796195850388) (lf 17478146128942) (lf 16796195850388) (lf 16796195850388)) (node (lf 6777679273082794040) (lf 8597240898675748) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 39657095) (lf 34560406209) (lf 7331843934292030) (lf 39657095)) (node (lf 31317118601) (lf 17480968371258) (lf 31317118601) (lf 31317118601)) (node (lf 17062196791) (lf 13766462820380) (lf 17062196791) (lf 17062196791)) (node (lf 118435) (lf 8739492364062772) (lf 118435) (lf 118435))) (node (node (lf 23529857679) (lf 205113) (lf 23529857679) (lf 23529857679)) (node (lf 14914706987) (lf 17063674441758) (lf 14914706987) (lf 14914706987)) (node (lf 100933) (lf 17482429013020) (lf 100933) (lf 100933)) (node (lf 62773995) (lf 28363485222) (lf 62773995) (lf 62773995))) (node (node (lf 14433815) (lf 213369) (lf 14433815) (lf 14433815)) (node (lf 32664021683) (lf 17069311586376) (lf 32664021683) (lf 32664021683)) (node (lf 31730013324) (lf 12530074283048) (lf 31730013324) (lf 31730013324)) (node (lf 16807930421) (lf 9023435338471432) (lf 16807930421) (lf 16807930421))) (node (node (lf 10280715587439138) (lf 25787400220) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 16257413687) (lf 7259958260816920) (lf 16257413687) (lf 16257413687)) (node (lf 102039) (lf 17067439878202) (lf 102039) (lf 102039)) (node (lf 32831083) (lf 6696735304340518) (lf 32831083) (lf 32831083)))) (node (node (node (lf 22722974341) (lf 198925) (lf 9023585662327912) (lf 22722974341)) (node (lf 10492233332311050) (lf 17070130262094) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 25954184863) (lf 34136456220) (lf 25954184863) (lf 25954184863)) (node (lf 30722597) (lf 7473267544726582) (lf 30722597) (lf 30722597))) (node (node (lf 23794622093) (lf 204101) (lf 23794622093) (lf 23794622093)) (node (lf 25682075279) (lf 24204353588) (lf 25682075279) (lf 25682075279)) (node (lf 52792967) (lf 12530071661598) (lf 52792967) (lf 52792967)) (node (lf 62245549) (lf 7328125834763272) (lf 62245549) (lf 62245549))) (node (node (lf 14955017) (lf 217471) (lf 14955017) (lf 14955017)) (node (lf 13919781) (lf 12389920552984) (lf 13919781) (lf 13919781)) (node (lf 16383207117966) (lf 7049266491058216) (lf 16383207117966) (lf 16383207117966)) (node (lf 34021419701) (lf 6274108103346196) (lf 34021419701) (lf 34021419701))) (node (node (lf 8034429470852228) (lf 13770109259806) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5624718865320142872) (lf 7471614250740760) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 111257) (lf 17482441096270) (lf 111257) (lf 111257)) (node (lf 33880685) (lf 9020278805920810) (lf 33880685) (lf 33880685)))))) (node (node (node (node (node (lf 5639) (lf 34023009005) (lf 8389846321647658) (lf 5639)) (node (lf 5299825134215644166) (lf 17480961031198) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16545323) (lf 7049676660438040) (lf 16545323) (lf 16545323)) (node (lf 63069) (lf 17488615111804) (lf 63069) (lf 63069))) (node (node (lf 27022144137) (lf 197903) (lf 27022144137) (lf 27022144137)) (node (lf 31587130027) (lf 17483252431956) (lf 31587130027) (lf 31587130027)) (node (lf 25684700847) (lf 13767268129820) (lf 25684700847) (lf 25684700847)) (node (lf 61196965) (lf 7050093540704314) (lf 61196965) (lf 61196965))) (node (node (lf 28089588361) (lf 216393) (lf 28089588361) (lf 28089588361)) (node (lf 32123999911) (lf 27694014542) (lf 32123999911) (lf 32123999911)) (node (lf 102985) (lf 14591655979038) (lf 102985) (lf 102985)) (node (lf 33349167) (lf 6203737748031496) (lf 33349167) (lf 33349167))) (node (node (lf 14863981684872) (lf 51191836) (lf 14863981684872) (lf 14863981684872)) (node (lf 14969381) (lf 14176633763864) (lf 14969381) (lf 14969381)) (node (lf 107215) (lf 8738253802859560) (lf 107215) (lf 107215)) (node (lf 8742593090398388) (lf 9018626585676820) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 83603) (lf 34560929519) (lf 8317829114798128) (lf 83603)) (node (lf 8104935922943110) (lf 34136475262) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8809174868251802) (lf 7473263518194712) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 48719) (lf 8738941802938414) (lf 48719) (lf 48719))) (node (node (lf 44906123) (lf 198949) (lf 44906123) (lf 44906123)) (node (lf 31855040165) (lf 17062869135384) (lf 31855040165) (lf 31855040165)) (node (lf 98881) (lf 13218583964700) (lf 98881) (lf 98881)) (node (lf 62770887) (lf 8739493974675520) (lf 62770887) (lf 62770887))) (node (node (lf 47003283) (lf 215387) (lf 47003283) (lf 47003283)) (node (lf 17064495) (lf 12806019642420) (lf 17064495) (lf 17064495)) (node (lf 31329718981) (lf 6556821374921758) (lf 31329718981) (lf 31329718981)) (node (lf 29153841) (lf 6696731277808648) (lf 29153841) (lf 29153841))) (node (node (lf 14861) (lf 33874059388) (lf 14861) (lf 14861)) (node (lf 93751) (lf 8877339877325848) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 8951421621282856) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973367) (lf 6203878945082404) (lf 66973367) (lf 66973367)))) (node (node (node (lf 51714693) (lf 33881665) (lf 17617720998968) (lf 51714693)) (node (lf 14107824677) (lf 14594749278262) (lf 14107824677) (lf 14107824677)) (node (lf 8740697655) (lf 13765120637980) (lf 8740697655) (lf 8740697655)) (node (lf 58987) (lf 8949361647578164) (lf 58987) (lf 58987))) (node (node (lf 11839114384516) (lf 201009) (lf 11839114384516) (lf 11839114384516)) (node (lf 14911036971) (lf 34129116188) (lf 14911036971) (lf 14911036971)) (node (lf 34544647857) (lf 17068231524380) (lf 34544647857) (lf 34544647857)) (node (lf 17073763371176) (lf 8951426721556558) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 28635902613) (lf 215409) (lf 28635902613) (lf 28635902613)) (node (lf 13217941770384) (lf 14593531357242) (lf 13217941770384) (lf 13217941770384)) (node (lf 62235339) (lf 8739489411272734) (lf 62235339) (lf 62235339)) (node (lf 30729779) (lf 7331424369671176) (lf 30729779) (lf 30729779))) (node (node (lf 17054233) (lf 17343520503832) (lf 17054233) (lf 17054233)) (node (lf 16930540709030) (lf 13217264861208) (lf 16930540709030) (lf 16930540709030)) (node (lf 36375) (lf 17066634571828) (lf 36375) (lf 36375)) (node (lf 34559355625) (lf 17614231334948) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 70153) (lf 199555) (lf 9023442586228798) (lf 70153)) (node (lf 12117354301576) (lf 17068242825280) (lf 12117354301576) (lf 12117354301576)) (node (lf 17062194735) (lf 17477328719900) (lf 17062194735) (lf 17062194735)) (node (lf 124579) (lf 7471893155181622) (lf 124579) (lf 124579))) (node (node (lf 23529856647) (lf 205117) (lf 23529856647) (lf 23529856647)) (node (lf 14914706959) (lf 12392092166184) (lf 14914706959) (lf 14914706959)) (node (lf 55939781) (lf 17488066179100) (lf 55939781) (lf 55939781)) (node (lf 65918635) (lf 15968447276606) (lf 65918635) (lf 65918635))) (node (node (lf 41758355) (lf 221561) (lf 41758355) (lf 41758355)) (node (lf 32664020627) (lf 17344994801742) (lf 32664020627) (lf 32664020627)) (node (lf 6020685853485732934) (lf 14591658600488) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564181) (lf 8177086793555980) (lf 33484564181) (lf 33484564181))) (node (node (lf 23264053893) (lf 28496930844) (lf 23264053893) (lf 23264053893)) (node (lf 8739121689) (lf 6415945641256984) (lf 8739121689) (lf 8739121689)) (node (lf 31765077) (lf 14594344003648) (lf 31765077) (lf 31765077)) (node (lf 66451179) (lf 15965226037286) (lf 66451179) (lf 66451179))))) (node (node (node (node (lf 69253) (lf 34426189036) (lf 14317294481456) (lf 69253)) (node (lf 23532490375) (lf 13426111840296) (lf 23532490375) (lf 23532490375)) (node (lf 25684698795) (lf 8879264022688792) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 8878854658615342) (lf 63003) (lf 63003))) (node (node (lf 7048439728771718) (lf 202005) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 25144678027) (lf 20438857752) (lf 25144678027) (lf 25144678027)) (node (lf 34275686063) (lf 17340694551580) (lf 34275686063) (lf 34275686063)) (node (lf 64342725) (lf 8879680902955066) (lf 64342725) (lf 64342725))) (node (node (lf 14313150027912) (lf 216399) (lf 14313150027912) (lf 14313150027912)) (node (lf 25681546895) (lf 34136465534) (lf 25681546895) (lf 25681546895)) (node (lf 14112034313) (lf 6415534129699870) (lf 14112034313) (lf 14112034313)) (node (lf 34288293551) (lf 8385168833792008) (lf 34288293551) (lf 34288293551))) (node (node (lf 29031213192) (lf 26218143790) (lf 29031213192) (lf 29031213192)) (node (lf 15718443557) (lf 17475181230104) (lf 15718443557) (lf 15718443557)) (node (lf 107209) (lf 8738528680768552) (lf 107209) (lf 107209)) (node (lf 31780467) (lf 8597238751192084) (lf 31780467) (lf 31780467)))) (node (node (node (lf 5511685) (lf 34290392767) (lf 8389847126954032) (lf 5511685)) (node (lf 5513169417) (lf 13217536180270) (lf 5513169417) (lf 5513169417)) (node (lf 15493661) (lf 8881050729097240) (lf 15493661) (lf 15493661)) (node (lf 67219664) (lf 8739491558756398) (lf 67219664) (lf 67219664))) (node (node (lf 18420581274628) (lf 207141) (lf 18420581274628) (lf 18420581274628)) (node (lf 31856089741) (lf 22586347548) (lf 31856089741) (lf 31856089741)) (node (lf 8740696625) (lf 17341768297500) (lf 8740696625) (lf 8740696625)) (node (lf 119401) (lf 8739906291539008) (lf 119401) (lf 119401))) (node (node (lf 11416121877) (lf 209251) (lf 11416121877) (lf 11416121877)) (node (lf 25950510765) (lf 17066627231796) (lf 25950510765) (lf 25950510765)) (node (lf 8177645701663940) (lf 8949358694788126) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28627537) (lf 12112896221192) (lf 28627537) (lf 28627537))) (node (node (lf 16530959) (lf 13421544225816) (lf 16530959) (lf 16530959)) (node (lf 8470160935) (lf 6415121007530008) (lf 8470160935) (lf 8470160935)) (node (lf 32940337861) (lf 12530343767086) (lf 32940337861) (lf 32940337861)) (node (lf 17345866345) (lf 9018628733160484) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 6907426824589445) (lf 33878593) (lf 16383181627448) (lf 6907426824589445)) (node (lf 14105727497) (lf 13219146793018) (lf 14105727497) (lf 14105727497)) (node (lf 8740695599) (lf 17338547059740) (lf 8740695599) (lf 8740695599)) (node (lf 120549) (lf 8949636525487156) (lf 120549) (lf 120549))) (node (node (lf 4866635143709463558) (lf 205107) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468585999) (lf 12390749988894) (lf 8468585999) (lf 8468585999)) (node (lf 34410429616) (lf 14595394670620) (lf 34410429616) (lf 34410429616)) (node (lf 120427) (lf 8954181137791096) (lf 120427) (lf 120427))) (node (node (lf 14592728181394) (lf 199029) (lf 14592728181394) (lf 14592728181394)) (node (lf 5514450355327091730) (lf 13769702936640) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 62232205) (lf 8881051534403614) (lf 62232205) (lf 62232205)) (node (lf 64874163) (lf 8177086256685064) (lf 64874163) (lf 64874163))) (node (node (lf 26147) (lf 24201947164) (lf 26147) (lf 26147)) (node (lf 8668436843023510) (lf 17065555587096) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 14180684962870) (lf 111303) (lf 111303)) (node (lf 17625670871256) (lf 8177090014781476) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 22720877191) (lf 205711) (lf 8319482677219408) (lf 22720877191)) (node (lf 15966585309320) (lf 17480559688768) (lf 15966585309320) (lf 15966585309320)) (node (lf 5733016363415923758) (lf 25009615900) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 28627557) (lf 7050093003833398) (lf 28627557) (lf 28627557))) (node (node (lf 6132957785691270) (lf 201023) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 23802500775) (lf 13766481711144) (lf 23802500775) (lf 23802500775)) (node (lf 60140229) (lf 6555859302240286) (lf 60140229) (lf 60140229)) (node (lf 32823909) (lf 16386402865235) (lf 32823909) (lf 32823909))) (node (node (lf 48049799) (lf 212349) (lf 48049799) (lf 48049799)) (node (lf 8527424074368146) (lf 17350631946360) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 32132931271) (lf 6767379195386920) (lf 32132931271) (lf 32132931271)) (node (lf 34022484693) (lf 9018488341415950) (lf 34022484693) (lf 34022484693))) (node (node (lf 24338844293) (lf 33865660444) (lf 24338844293) (lf 24338844293)) (node (lf 16255314457) (lf 7471476811786264) (lf 16255314457) (lf 16255314457)) (node (lf 31765017) (lf 14183100881992) (lf 31765017) (lf 31765017)) (node (lf 66975419) (lf 8386959566732326) (lf 66975419) (lf 66975419))))) (node (node (node (node (lf 99973) (lf 17347436095) (lf 16791205081136) (lf 99973)) (node (lf 24607805063) (lf 25009669690) (lf 24607805063) (lf 24607805063)) (node (lf 33738815147) (lf 7472301445513240) (lf 33738815147) (lf 33738815147)) (node (lf 108187) (lf 8878992097569838) (lf 108187) (lf 108187))) (node (node (lf 11279883) (lf 213273) (lf 11279883) (lf 11279883)) (node (lf 8245948290520738) (lf 11977627819032) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275683999) (lf 13218315528220) (lf 34275683999) (lf 34275683999)) (node (lf 118375) (lf 7473268081597498) (lf 118375) (lf 118375))) (node (node (lf 14317311563912) (lf 217429) (lf 14317311563912) (lf 14317311563912)) (node (lf 6697148857535630) (lf 13217531199534) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14114132489) (lf 8878440194268190) (lf 14114132489) (lf 14114132489)) (node (lf 17486886587598) (lf 11425701448712) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41760403) (lf 26221289530) (lf 41760403) (lf 41760403)) (node (lf 24340417173) (lf 6344065068055576) (lf 24340417173) (lf 24340417173)) (node (lf 43603) (lf 8738940997632040) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 17612083851284) (lf 33353271) (lf 33353271)))) (node (node (node (lf 18098693) (lf 17626476174526) (lf 9023578146135088) (lf 18098693)) (node (lf 14105727527) (lf 13218341486644) (lf 14105727527) (lf 14105727527)) (node (lf 32801333) (lf 8954168252889112) (lf 32801333) (lf 32801333)) (node (lf 67219664) (lf 8740316192483374) (lf 67219664) (lf 67219664))) (node (node (lf 35977697796) (lf 202023) (lf 35977697796) (lf 35977697796)) (node (lf 8315629705185420) (lf 24465402908) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 17068593) (lf 14181197181980) (lf 17068593) (lf 17068593)) (node (lf 16267907625) (lf 8881056097806400) (lf 16267907625) (lf 16267907625))) (node (node (lf 4974933052512019460) (lf 199021) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25950510737) (lf 13218604941366) (lf 25950510737) (lf 25950510737)) (node (lf 8177645701662856) (lf 8949633572697118) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33870385) (lf 7330599735944200) (lf 33870385) (lf 33870385))) (node (node (lf 21381065870) (lf 13214557423128) (lf 21381065870) (lf 21381065870)) (node (lf 5588619561848556566) (lf 7470652178059288) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 14872050501780) (lf 14591928084526) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777925770117435480) (lf 12254093272100) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 39654023) (lf 34560930497) (lf 17623358165048) (lf 39654023)) (node (lf 31317118629) (lf 14594750326842) (lf 31317118629) (lf 31317118629)) (node (lf 17062723103) (lf 12529507520540) (lf 17062723103) (lf 17062723103)) (node (lf 120551) (lf 8879680097648692) (lf 120551) (lf 120551))) (node (node (lf 21378702983) (lf 220471) (lf 21378702983) (lf 21378702983)) (node (lf 6319525391) (lf 13765139533854) (lf 6319525391) (lf 6319525391)) (node (lf 101059) (lf 14596199980060) (lf 101059) (lf 101059)) (node (lf 28628523) (lf 16383592684558) (lf 28628523) (lf 28628523))) (node (node (lf 77335) (lf 209269) (lf 77335) (lf 77335)) (node (lf 24609384083) (lf 17343115753536) (lf 24609384083) (lf 24609384083)) (node (lf 31730013380) (lf 8954169058195486) (lf 31730013380) (lf 31730013380)) (node (lf 16808995413) (lf 9021511193108488) (lf 16808995413) (lf 16808995413))) (node (node (lf 91811) (lf 26221245468) (lf 91811) (lf 91811)) (node (lf 16255315509) (lf 6556270813797400) (lf 16255315509) (lf 16255315509)) (node (lf 126675) (lf 13219149152314) (lf 126675) (lf 126675)) (node (lf 128635) (lf 8390120394250276) (lf 128635) (lf 128635)))) (node (node (node (lf 27022135943) (lf 220075) (lf 8390126299830352) (lf 27022135943)) (node (lf 14376785419) (lf 17344202864712) (lf 14376785419) (lf 14376785419)) (node (lf 25954186911) (lf 28499290140) (lf 25954186911) (lf 25954186911)) (node (lf 28625477) (lf 8879680366084150) (lf 28625477) (lf 28625477))) (node (node (lf 7259959083474566) (lf 198981) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25682075303) (lf 17339894528040) (lf 25682075303) (lf 25682075303)) (node (lf 20746823) (lf 8878027877404702) (lf 20746823) (lf 20746823)) (node (lf 62248621) (lf 7327988395808776) (lf 62248621) (lf 62248621))) (node (node (lf 14955031) (lf 211867) (lf 14955031) (lf 14955031)) (node (lf 7664330277) (lf 11565283686424) (lf 7664330277) (lf 7664330277)) (node (lf 32132402831) (lf 8878441536445480) (lf 32132402831) (lf 32132402831)) (node (lf 33484548789) (lf 8388193296097294) (lf 33484548789) (lf 33484548789))) (node (node (lf 8034429471640226) (lf 13425303909406) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 16255308313) (lf 6767926803721240) (lf 16255308313) (lf 16255308313)) (node (lf 56994457) (lf 17481635789896) (lf 56994457) (lf 56994457)) (node (lf 129661) (lf 9023576803957798) (lf 129661) (lf 129661))))) (node (node (node (node (lf 99975) (lf 6886012573489609790) (lf 8386960908909616) (lf 99975)) (node (lf 6415535501558918) (lf 26894751816) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17205419664554) (lf 7261744967225368) (lf 17205419664554) (lf 17205419664554)) (node (lf 33609585818) (lf 8949635720180782) (lf 33609585818) (lf 33609585818))) (node (node (lf 53287563) (lf 210207) (lf 53287563) (lf 53287563)) (node (lf 23801976485) (lf 13214578409496) (lf 23801976485) (lf 23801976485)) (node (lf 8950050334534814) (lf 17066620905500) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62771943) (lf 8951424037201978) (lf 62771943) (lf 62771943))) (node (node (lf 40708755) (lf 214359) (lf 40708755) (lf 40708755)) (node (lf 8386960926002318) (lf 17065821925422) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31325523653) (lf 7471477617092638) (lf 31325523653) (lf 31325523653)) (node (lf 17486885526702) (lf 8385306272746504) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 49100427) (lf 28496961620) (lf 49100427) (lf 49100427)) (node (lf 24340154516) (lf 7047752515075096) (lf 24340154516) (lf 24340154516)) (node (lf 124627) (lf 8739490753450024) (lf 124627) (lf 124627)) (node (lf 65400503) (lf 9023162071175188) (lf 65400503) (lf 65400503)))) (node (node (node (lf 43324037) (lf 33881725) (lf 17616110383154) (lf 43324037)) (node (lf 7663276581) (lf 12806293058614) (lf 7663276581) (lf 7663276581)) (node (lf 21732014453812) (lf 12390725860380) (lf 21732014453812) (lf 21732014453812)) (node (lf 51747) (lf 6767930561817652) (lf 51747) (lf 51747))) (node (node (lf 23257750149) (lf 203051) (lf 23257750149) (lf 23257750149)) (node (lf 89647) (lf 27686640668) (lf 89647) (lf 89647)) (node (lf 66113) (lf 17479744648220) (lf 66113) (lf 66113)) (node (lf 31333388969) (lf 8954173621598272) (lf 31333388969) (lf 31333388969))) (node (node (lf 28628560531) (lf 207213) (lf 28628560531) (lf 28628560531)) (node (lf 25950507665) (lf 17479212530742) (lf 25950507665) (lf 25950507665)) (node (lf 120523) (lf 8738939655454750) (lf 120523) (lf 120523)) (node (lf 12956659814015024) (lf 16373517938696) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 13078081645710) (lf 13770107686936) (lf 13078081645710) (lf 13078081645710)) (node (lf 24608853655) (lf 11980314270744) (lf 24608853655) (lf 24608853655)) (node (lf 48729) (lf 12531149073460) (lf 48729) (lf 48729)) (node (lf 6777925770114281528) (lf 13078728568868) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 43851399) (lf 67500737) (lf 8176268870715454) (lf 43851399)) (node (lf 23800924809) (lf 13770118172736) (lf 23800924809) (lf 23800924809)) (node (lf 8471207455) (lf 14178781253660) (lf 8471207455) (lf 8471207455)) (node (lf 124651) (lf 8740316997789748) (lf 124651) (lf 124651))) (node (node (lf 27824824975) (lf 207161) (lf 27824824975) (lf 27824824975)) (node (lf 14910510607) (lf 17338552350750) (lf 14910510607) (lf 14910510607)) (node (lf 13578310213) (lf 17070915889180) (lf 13578310213) (lf 13578310213)) (node (lf 62248619) (lf 15965762922026) (lf 62248619) (lf 62248619))) (node (node (lf 40185491) (lf 214393) (lf 40185491) (lf 40185491)) (node (lf 32662447763) (lf 17344189495368) (lf 32662447763) (lf 32662447763)) (node (lf 31728437388) (lf 12804952192040) (lf 31728437388) (lf 31728437388)) (node (lf 6705727369736931380) (lf 9023985094289416) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 10280713976038404) (lf 26222821404) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 7664849433) (lf 7471064494922776) (lf 7664849433) (lf 7664849433)) (node (lf 126615) (lf 17342317787194) (lf 126615) (lf 126615)) (node (lf 32831035) (lf 12116922753062) (lf 32831035) (lf 32831035)))) (node (node (node (lf 27022135941) (lf 199949) (lf 9023997979191400) (lf 27022135941)) (node (lf 10492234942923786) (lf 17345008171086) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 34276212407) (lf 12392873352220) (lf 34276212407) (lf 34276212407)) (node (lf 26511909) (lf 8740317266225206) (lf 26511909) (lf 26511909))) (node (node (lf 23794622089) (lf 206149) (lf 23794622089) (lf 23794622089)) (node (lf 32128197295) (lf 24472789046) (lf 32128197295) (lf 32128197295)) (node (lf 60661447) (lf 12804949570590) (lf 60661447) (lf 60661447)) (node (lf 66443949) (lf 7328538151626760) (lf 66443949) (lf 66443949))) (node (node (lf 5047131659050690568) (lf 219519) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 13919765) (lf 12527360030744) (lf 13919765) (lf 13919765)) (node (lf 16383207115918) (lf 7471478959269928) (lf 16383207115918) (lf 16383207115918)) (node (lf 32943483573) (lf 11289873106964) (lf 32943483573) (lf 32943483573))) (node (node (lf 85543) (lf 14182426123294) (lf 85543) (lf 85543)) (node (lf 5624718383880622104) (lf 8738251655375896) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 65385161) (lf 17070929539156) (lf 65385161) (lf 65385161)) (node (lf 32828013) (lf 7331841249937450) (lf 32828013) (lf 32828013)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d68f662838d967a747ff79d87560e58e8e04f9dfe08d86a646490ce46c84521309e9e3d9819b84787fd04fcab679d83a2024813e7a88d1a0fc83fa11484a613086e61cb873a78d9e9e79b9eaa0e58d361d58ce23a3819a3fb8e0236e8dbe7a99e5616c881210286a21bdd16a4b5919504fc0922ad9e760e88cde77b813e1b9872e1ce9e6e7aa8ffe0e78e8e33a819a0fc8c9a3278d0e7a78f663af929e433916646486f678da1161a888062049e5604e8535845c74e1d4844217b9e8d1bdc39e11d875687f419b3a3839e8809e7504fccde77b80922ad9e760e883fa0fa8ca23438d2634884a67a79eaa78da116795813e1bd9e6e090a10e0a982960b28bee0c6413f34d813e8818452063867e07e9dfa04b85ae0299e4e63f9c1645b83864369112066620704c9dfa16b9b5904fcdda19a818e04f8aad845cab60e880920fe8d0e7a7a1163379dee04e853217a910b3909ea5337d10a2ad9e761b9872e1ce9e6e7aa8ffe0e78e8e33a8cde877a20311484a61309e367a787563d98ebe4a790ce459919287fca6e87cc0121a94cdf0568cdd87bc446879c03214c510b0568dda0248ab60e883fa3498ac1337cdda2b04ab70e8855a155853e7a89dee7958dae04aa1e62ad9e96349a1ee0fd84a6130867278d9e767a7910a77fa1f20a98cde2d18b667aa8ffe1c58f663b292a687ed0da49d8de187cc39a08c824279b88121d584fe45f92b21ba919a1a7527f2a08ab9442de9e3379e7677b8352017871204a8dae0e6816a43e910a43390e245d927e13f8de2216992d87bc55a7a8855677b853e795812a36ba1ee77fa1f279b87327aa8cea7aa8ffe77f805e0d4812a36b8de205a927e87dd25244261f3017835204a839a20484fe45d90ce43e816987bc6e636b839a1cb873a79d9e6e7aa881233a8ffe3a384fe45d917e43390da470929e466887e3af87ba1a84ab71559dee14f9e5604a855a7a88dae0e68cee0198ab687a9e6e20484fe45d90ce43e926e05a8de20d48ffe77f873a7aa61eb01989aa1cb873277f9eaa0d48b4a05a89ca440a1b34ac91f52adc55677b80661569ea233b89aa14f9e56879812a36b839a0e88ab60fd8ca23489eaa3ff8de249b927643390da45d91f613f89ca20188122d29e6e86c9dfd2adc55677b80661569ea233b89aa14f9e56879812a36b83a2114865a12984c219d9e3679d9e9e34d8ab643390fa46c91ee49b816a27289c237883522d1887221d8d6277f88020b982a92addea277b8cee26e89aa04a8dae0e6916645d925a79384fa13f8c9677e85b220188123a29ea679b86de00d80420798aea2ad61e704a8dae0e683a2009805a02683de0249e9677f89aa33b835205a90fa44090ce436917647d84fe27288062048b4a79b9eaa878ce9a1b74d3317885290f9c09277f808a77b805a009802226a83a23278ca23368d0e3468d220f99e9e7a89eaa2d289ca47b91f643390da459925a4408d32795812a0d4816934cc53215f85ea17985de7a99dfa78d8da234c80a60e58c961058e8e1d386da79b61df0e8809a34983f1876c12e77e812a77b81fa0498556022818d875c75679d61d349da1cf4ac9155872ccf201a83c5871ddfe870c71279d61bf3a686de00983f986ede7686dc7167aa61b309086dd86bce627a861ab165859a869ddfa7a9814637285317afc6d21b5802632883f97a0cbe23185e4f0e680a616b840d44fd2ee44f41ef3428d8907ac1ea00c81ed791ce9a1cc8f0d78cdeae25d9e75789dad235a9be5160c5827899e461649e4d160c58278c858678a458316a85827985a8f13684ce3438d89679c15230f520f3a68d063c04f5f4839e863d79e81483cf6a3d99ebd43bc14636f8539366cd9a6798d666a350eb4b192ca43a90ee483913628d8b8e0bf61a34b1a19f4a5920d866de36799858279561972fc8b2a31861935cf8d625d25e9b86485b27a98a227a661937958a227944d9b35a8d6267a4d973668c9a365618f2cd8be22f0618b2c3a18729e8af5860c13a150818d85fca4e28f8bc185ec81e1b88cbe14e61773738531828e17639c8e6a82861778088e5e80961733708e2d85bc84a85acfe63f88cd5859e12e0df8dc70cc805529bcd361044a6729b8b9e2994dc33718dc230f61633008319857d2e248a615b2a18b01855d0ee488614327c8a7a85061533f4a14f1418845852cb1627c8afd851c9f2850cb162bd613f3f7906984ecfd2408613778a9e5e11d9e6984ccdca14e4e3f32c8cbe3a88e3641c4e3b38f8cae38e483f30183190c7d14a49592fd0c2c31e2e9830920ec83e30e883984bc2ce0cb837d84ace1a38781e537dc6261134df33418d89379cde637c8cd537acdea37d8cd5849c3360dc61231a6876172ac2620bf4c0b2f787c63dd4b7f2cb8b7e3028b55721e1227219cea1ea9ca9848d8325ff87a25f85c871f387b6721611f77f82f679d611b7a99ea23939e6504dc13604f8c3d845ccc632780920fe61130e685ba20384f5843c2421b6610b0e483bd) (ReplayFast.packedGroup 6 0x4f9dfe1c4800101bd16a006d2d645e40032ad83a200084a646e9e5601b9e8e17b801a0fc801e10f877279b88122ad800246e9e56129806e7a385ee0e8801a0fc801e1118d527a98db210f877279b808a77b812a1d3900e04f9dfe170919a436917e13f406f000900e12983e61fe869d006c13e77f8d227aa8ab600084a68778d0e29987fe79d9e9e3d98cda32691ba795900e7a5806e26a83a2110844602880be77e812e449880e7a3877279b82363a3801a3b0911643251271d3813e77f8d227aa8ab600084a68778d0e29987fe79d9e9e3d98cda40383e61a79e8e1dc912546ec4a60e885de29b83f23268c9e87b500f12983e62ad83a20e6839e7959e6e1778a6e0fc8c9a32784421aa83e929bc01e008844632b85311fec4a62ad83a2201880e79585de0fa852a32780220fc43eb177852d0f9cab68779e960e883ee0f983e91a7c13e77f8ab600084a68779e961a79eaa2d28cf679d83a21fe802200c81260fc8c9a3438d1a1119e9e7a8857e1778f667958dae1409176433929e3ff8ec91fec13e2ad8002129a1de7a5869e7aa9e760e8900e02283f23438d1a7a79ea23d98a6e1fe512779b8e8e1708ec246491174b4929d1feddfe2d28cf679d89523ff8eca4a890d646da11e1fe4a6f3469ea2326869e7aa80021299e760e8874e112844202f857e1779dfa795812e2548ffe29b887d403c13e77f8ab600084a68779e760e89dee403874e2548ac234683f2007843e15f85de3249e55403c13e2ad8002129a1de7a5869e7aa900e87a8ac1403ddfe7aa8b4a01b9e6e08d85c246490ce44591251a7c002129813e77f8ab679d83a234883f20fb808a1cc9dee79b835208d880a1d489521a791c646445c308d869d058c5aa1709e55000c1627a380027aa8d222ad83a240388062029e6e1cca1bd403c3a22ad9e360589e8e4039e561709e76254875a0e5813e77f91ba77b835246f85ea1799ea677e8d3a029841645991c743391c221e51bf0e89e8e63485c315f85c6170a1a546ede362ad9e760589e8e1d680027aa8d220e5813e77f83a2022813a0fc83fa11484c21cc9e9e79b8d3608d869e46590d645a840a15f85c6434c5323729ea5403cab679d81627a3895278d875a0009eaa348839604f9dfe0e885aa2038c9277b808a0fc83fa11484c21cc9e9e79b8d3608d840a1bd869d324c35204a887a29bc4f20dae2024704163058900e0009eaa0589ea20da9e5636b8d2278d839604f9dfe2ad9e760e883fa1cc9e6e08d8756204869e46690da45fa1da13f436b0009eaa0588d2278d839604f9dfe2ad9e760e885e240383f20fe845213087327a79e6e08d87560da8126051813a77e9dee029805e29b916a43590d2465801a32486a50daddfe79b823634d8396769853214a8cc23748dca201882a7a9869e46590d645a840a29b85ca0289dfa01582522ee836a2bc81f1403c08a0268ac11a0e11e09a41632ad80027aa8d220e89da60589e5636f85e2380852e14c900e20a99e5058c0027aa9e3604f8ab679d8162847830a5e0873279b875620497862399789058c13e2ad90e1000de360e5813e77f8ab679d83a2000875a7a381627a784c2343a1de0fc9e96016808a2d29dee0d4a116263868215f85e217f9e567a98db204a911b05784fa88090f9058cab679d875a7a3813e0588ff67ab898e438de76847830a25c978d058de763d98ce204f9dfe11d8d360588d7228387fe3b292aa43791fa3aa813e77f90e27a589aa01b89c9438c13e76989ae0268d2646f427784782751ffcb462d29e96066c9ae0268d26279416379d8f66338813e77f926643590fe44691c649c92a23b28ebe2d28c8e7a581623789ea1058caaa77b835222183520179e761ed826a0058161000de3604f9dfe79d87fe11484c27a78ce23d98d360008b462d29e9626b809a34989e62838d7249a90de46e8199000de361ff84c27a78d3679d8f6633884523aa813e77f9da64389e9626b809a349800235c8a0e46fc9e62f88b71000cf663388396498926649a90ce43590de459911a4a891ba29b8eca1fd8002004887209c50e304f9dfe01b89ba26a87fe1309e9e34d9e763d98ce2114839643890ce459840a06691b643591f24a889c646f8ec9066c19a79d51bf2ad8fee46fa1ff3ff9ea17a6cbea2dd51bf3468e0236e8dbe7a650e326a8ce246f47ff04f9dfe2ad9e768779e9626a8cf601b8b4a1ff9e9e3d990e245990ce46fd1ee27250e379d847634d83961028a6e15f80124385127847826d438ddfe79d868225387f684791be09b90e244961eb04f9dfe77b83527a58b4a33d8eaa2ad83a287a47ff2ada1de0e88d0e0fc808a2b08ab68779e9604f9dfe2d28d0e1ff9e6e0e883ee0fc808a77b83520088cf63aaa1eb769a1fe795812a87a62034b4917587fcdbe14d86aa2de9955845ccf626a9e767ab8ff63d88eca4aa90de47e89c91ffc39604f9dfe2ad9e7608d8e8e1d586a646490ce47b929e1ffa1de7a589aa33d806e2d28ec22718cdf)) (q (ReplayFast.packedGroup 6 0xdac9aa33d8b4a27242772a58c3d09bd0f244e40670199e7508dcc322ae40671709eaa44983a2769919277b8066346823631d8c7a31f8ce233d9e9e7a5a1de885854e7959ebe04a84fa45d917e43390da43e919a09b9dfe1cb9e6e0da88123fd86a27ab874e1d583ee78d426f77b812a0d4805e0574237769800279991261709eaa09d809277f809a7a58b4a09b9e9e4649dee0d489aa016802e0e78ff67ab8066346896e0e888161199e360fb8d4a3648d8e2838f5a27191f647e823643690de79b91ca4aa877221e8ec27a38e8a2038cd636f9e55205c09202688160f798a9205cb7a6b3426f024809a1268f6620583de09b48176bf9e9a6c042770198d1a4649dee0009e6625b91260e88e660fd854e7959ebe0e682761cb9e6e20483e645d90ce47087ff0d388790fbcd4a1128d8e03180ca3e58f8a2f042774649dee0198e661539e5604a839a7af8002799896e4499dfe0d4805e3248816446919277b9dfe017835204a85c27aa839e3fd90023fc8066376912676a9da23208db236d8c2249190f64a1816a43f910243590da499911e09d800279987fe3ab8a0e39d849a35c439f0198d1a4649dee0009e6625b91260e8836a0e78e660fd854e1cb9e5677f812a0d4805e22191ce437910605a439f4649dee0009e6625b85c27aa9126016809a0249e9677f89aa0d48b4a22191ca43691f64a989c63378ec90dac06634685c20e89e6e0da8e660fb80921d1436b0e780660009e6625b91261539e567af836928fc0ca2f0406786e806679547fb4158e31019c0668858002799896e1709eaa7a88ffe1fe8cea4649dee4498a3e79b872e77f835222191ca47390da43792a649e8de2323a23128fc0660009e6625b85c27aa9ea23ff87fa4649dee449869628f927a437a23928fc9ae1709eaa7a88ffe33a800279983a27698de23678e628469e9e34f8cd63638d923cc8a3e3a98c323f58e3238b861a2bd40670009e6625b85c27aa9ea21fe8cea4649dee44983a27a589aa019a1b277f80920fd872e79b8e8e88d89c22838e628469e9e34f8d9188ed1ce0d3888588dc5c27aa9ea23ff8cea449800279991fa43792aa88ccebe398a11a3d69e9e88bcd3e363622b26a89ca3b191fa876d2824aa61b301989aa3ff8cea0d48b4a22189ca86c91c986ed19200084e215ca1de2b051930009e6625b85c27aa91260e8808a399854a1589e567af9ea20e68ffe1fe83f64649dfe1cb9e6e0dac8120f9836a21f51930009e6625b808a39985621709eaa7a88ffe33a854a7958dae4498de249e90de473834a2214e670009e660e8a1da0fc426f6b39e9a6b4423708d8e8e0e791ee47e90ce437919244892aa1a98ec21f1826d170e1ba3488002170854e399622702f8445888d0fe887d2d6463621b15f800279983a2166859687bdea677e814684c61c715f800279983a232b8d5214e9ea605185a677e61c310f844200c8cae14e4a6f3529e9d170e1ba34891260009e660e8a1de0fb83f21ce8732008805a0229dfe79d9e6e77b835225b839e871887a87091c215f90ce29b919278d875617061c70e8880614d8dbe2b061c30e7823621e91c247290ce436919244785c209a87521ef9e8e6ac9abe23a9ac186ecd22449800279983a2795839a7afa1ba0fb83f21ce87320229dfe79d9e6e77b896e2048c9186ecd220008e667958d220e8a1ba201881279b873287880260fd61bb1589dee7af9e560e691260009e66870873a86e9dfd7afde560009e66866858a7af80be77e61c31589dee795839a34891260009e660e883f6007809277f9ebe86ecc9225b9e757afde560009e660e8857e866858e1118d527a952630e89ebd471c812795512787b9126090a1c5449d12647188061b983a249861b74b49165449c6e60e8839a0e79e5679ba1ba79da1b60f487121c59dfe7aa82428788e9a1448516207883620c912586dde761b983a28709dfe02483fa348a1b586ec39a79586e60e8a1ba346854e0fb51c71b991c60e8a21a34683f6024a1c5886d1c686e47fb7a880027998d0e1fe62170e8809a34983f5884ccea26a80662728eba37861bb86e80023488e677a89e663988e668469e9e7ab8d3e883cf8e363620b436916d881c3a20fe8d263468ac1497cc96439925d471d1c687bde6e87ac6ea79d4aef26c80c22bb8d4e28251c71b9800279983a28709dfe02491c60fea1db3438d1a86b9e9d86fcdae13d51c74719e75845ce6e38c90567ab51c78709dfe1b983a2471a10e3a6a1b5471d1c679584520009e6649a83e6679d176433918a4a8c96e19552734319ead49ade56799a19a16187727a351c78709dfe09086e60e891c6498e1e286e51c70f4881e20d883214485164718e9a86e51f345992d246251c71b9912546fc71679d51270e8a10e0908092769843a445c9b630f443b335805610e8cd60158f52432c2de1e6500f01085121b743e70f984f677b8dae1589ea12adc4ae1fece627a7469f3999ead0f9c12a13c413f36e9ea1000de76) (ReplayFast.packedGroup 6 0x3808c921ae8c8a4064c9330c8fca4168cd638c8e2e26c862a2bd4c8b1368d3e41587fa42e8e2e18aa1426a346bb017806600084da13b8d0e36e8e0244983ee8668d3e0e79e3679584520e89b8650e9b66335862a1ae86b23a89dfa406812e0299e4e415916e24f8e2e436835a2b1911206744ef0e780660009e760fba19a78d9e561149e667a98db213b8ab73e586bf0e6916645d840e00384f9146db5a23d88ea49844ef000896e799405f0e79e760fb80028669e36795839a0198452799805e7a98db213b840e0038ab613e44ef0fb9e567a98db20e6800245a90d645e84fa04a9dee158a119017c0660e7800279d83ee8669e36795839a114805e1d3851a102405f019800213683ee8669e560e686be0f9805e13b8c89017c3a201983ca0fb80028669e560e686be0f988061b4824277f9e761149e6613e8dae7a8856277b805e25b8352195a22205746bf019800279d83ee86684526799e650e7c06600084da79d83ee8669e367998c8234e9ea60e786be1d387561d69e6e7a38c8a2add176433918a25b8ab5322c0660f283ee795839a44983a20f984fa201812a04b86d677b9dfa32f8e9a158862a7aa9ea21fe8ffe4099c1d2adc0660fb800286684521959e651afc06678d800279d83ee8669e560e684521af800e101851b14691651afcc8279d83ee000a19a795839a13e9176146d0ce46283ee000a19a01984524a89e650e7de3634e9ea634b8c8a3208c7201980021368d0e79d83ee8669e560e684524499e660e7805a022809a02483d677b8cea7a59dfe6d6812a18a8ab613e9e8e79b9176257875a43391b247b87f63d69a8e28389c62d18b4a7919ea90e7c39e019800278d8c8279d83ee8669e560e68452799896e14684fa0038ff2101451b0009e6679d896e0e783a201984da34383fa78d83ee8669e560e68452449917645e90ce43591b245a87f2101800e2ad9e6e1cba11d0e7c3a201980021368d0e0fe9e3634e9ea634b9e76769875679b839e01486be0938dc2335439f0fb80028669e7601984da3438c723208c8678d8d3a7a983a20fe851a77f875679b87327aa839e2019e6625b875a7a3874e795839a1b88cbe32490ce45d84fa04b9dfa18a87fa2699b65324c0027999e76019896e0fba19a1148ec90e7c002799896e0fb9e560e6912632484f677b917643391c24a7887e0e7a1fd400cf9645d4ec33ff8de10e7d12636e839e2058ec5399dea618a9df92adc3ee000a19a78d9e560e6806611491263208c8613e917a45f90d64369e7645a919a1d5a1f2101469f4bb92b5169cdb27a9459b84787f1152ccbe38c451b1cba1d679b43ef0009e6679d896e146800279983a20fb9e8e1529e36181859a00c813a051822277e95f658185a67a98dca354852e239844d166c54a2ad9e35152c3ee7a3851a79d80020e8854a1d59e6e207859a14a85361858dbe846459b0fb9e8e79d854a1d59e6e207a21a1d383961468066114800279983a201081461b89dfa32f852e19591f2337454b0fb9e8e1468002799854a04e81460889dfa16595f658188f657f454b0e583ee7a39e760198452000859a185861277e8cde45990ce470854a846459b0fb9e8e146800279983a214a85323729ea61669b662399b5d0fbc51a79d8066114800279983a20fb90ce459869e78d8396164875a31f840a1018d3a029a1a51a7cab604e81461a74ab701984ae7a7851a0009e660e88e623959ea27a98dbe18385311a7c06612b9e9e14680027999dfa088859e1a795f50fbd18a0fb80661148002799814677e859e19543ef470800215283ee462806614684520009e660e8853215f8655152c06615283da14683a236f85363b08e01152c51a79d8066114800279983a21528ab612b8d0e78d83fa0228cea18686127a3895e31f916684690ce36f91c23808e663b0cfee449880621f4ceb449800208895f92adc54a01980027999e9e136869f1838b79152c51a00083a2152853236f83ed152cec2146c0664498002799854a0f290021a78512146814677e8cea0889e3658884ae16785a68719e9e7a3a1167a9469f0009e661539ea2019869e2ad9e351a7d0020009e661539ea201983a20ff84da4378dca84c90f61649e8e1a787fb34f87f943dde7601983d215383ca40080020ff84da4378dca34f9e6625b91260e894567058cd643d9e6e1d59c122398f461e350f720786c67a3875a70450f30e587561a850df000a119400c0021539002186a119400c57e0009e6679d896e15280660f2854e114912677e82224c8865646290ce4598cde78d860e8464cdf15f8c7e0299e8e337840d3fcd1663e5d2d23b2d18a1954ec3008813a8814e67008853536dce9a7aa4ceb33a854a44980027999dfa08885965884d734ac91c933ad1260009e660e8a1aa6d64ce30e5857e102840e1d780a67a3861277e4cdf34e86167a94c7f15f83961d6840a1018d3a0299ea61869df92dece567a948173fb8e01170cdce30f43ef372a1190e7cb4a2aa9e95))) (q (q (ReplayFast.packedGroup 6 0x1c38cf201883c6453915645692d24ac92824599276448910644e82a277f835205a84121b886d601082321d2853a84c82723278d9e7a98b463788fee3fe8e423c09eae3e39e9d05ac3520009e160e48cf20189e761c383c645592b244083ae32f816a14e44131509dee77f83520009e160e485467a88cf20189e761c383c645592b2440841205ac12605a44131d3854277b9dfe0d49e760009e160e485467a88cf2018870e0f1914e4b4916644e915a4a0912245492d646d83ae14ea1323278cae3679ea64498ffe3fe9eaa7ab84127a389521668452123a20e7a7459b1669e75104c74e77f8002785806279d83921dc9e361168d3a10480121a051270009e160e48cf20189e761c383c63b1e1fa45542a379d800278583921519ea233c854277b80621c383c644191564ac92760eb82a21cd9eaa3ff91263b1518b0eb87721b8a17a32c80321134ec73ff82420009e160e48cf20189e761c383c645692824aa91564ac92760a68b463b18c8e37845c70e4845a171840944ec00278585de1789e367a3845a31f51270009e1633c80223788d9e368853a17a9ea50a8c2421519ea21509dee4418002785839233c806279d870e0f1915a4a092aa0eb86de8788ca232c8cbe3a29eaa3ff8ec63af8b463d68f660a89e9e008853a1968d8d441c002785839233c806279d870e0f1915e49491fe45592b247288062079e8e254887e21e8ffe0d49eaa77f873609082960a78096441511f45991763e6511b0009e160e48c9213c9ea604b860277e51133208415441de962d190ff26a89c9236c35e23650f70d29dfd43ce20245350e733e9ea9057c34e05750df0009e160e4857e17f85a613d50db2a78c3d435c34a09a50cf0d2834e77f9dee090900302182953fcca9a30f4fab02984153e6c5aa20384f613c8c8200384153e5cdae37849fb27e80553e4c12a05a4f8738d835a2b1819d3b2c3ae32b8cbe1138e6f00d86e133adea67a38c9336ca1112dec032010844e32c86e12adc002785805a01c806a7a59dfe2d982420a949c70009e1601c80627a58aaa77b49c30e48cfa1c983b9205d17645984f613c8c82003840d04fc12a0009e167a3839204f880e13c413f45f90da466813e78d917a435916a453800278580627a380027858392205a10a31c840a1d69e75205c00278586bb1169e7504fd1ee453800278580627a383a604f9e9e35286ba79b87561b988168428b7a7a589c27a88ab67a584523a689c5322de6611f9e75271cd0226a8d8e3648f922838a6227189b22d18dea3c449c326a8002785914e018a10a114926e47b8dae88489c27aa8a0e3418d912dec6e60009e1646f9eaa79d871a77f82420258b660a94ab77aa871e79d48171b980027858cda33c8cfa33f9ea27aa9e963a689ae37a8f122d99e761c69dfd1d5cd4a0e98002785839276983c60ed8cda33e8cfe1149eaa7a58d8e3648f8685f877e03184491aed14e0009e160188392206a1ea0f18c7a0fbc6a20f9c75279d439f1bb9e7504fd14e0009e160188ce6842848e79d40670328449017ce9a84340030009e6601984520fb9e560e69e760e7813e25b805e7a3880e40083e5017c0027998066017839e12b9e9e1ae9dee158a1ad1aec0027998066017839e12b9e9e0fb815a15c8e567a98d521888dba845439f0fb9e560e78dae7a88d1a3678c8e31d806601784ae7a79e764498002799896e1ae9e8e2038e6e3809eae3fb901221f9eaa4758f663af90e64ab46bb01783ee795839e36c9ea63548d9e01984ae7a780027998622845413f0fb9e56000813e79944ef3e68ba23ea439f019805e12b9e9e0009e661ae87567a387720e784ee2018b7a017877201984ae7a7800279983a21888d5211380361b88cbe845439f01783ee795800279983a20e747570fb9e560009e66161880e13b46bb0009e660fb9e5679b881213b813f161813e7a344ef01984ee0f68002799805e79d896e12b9e9e0fb9e560e6912613d917643391c221f8e563988fee7a99ea236e8e0104fc05e0fb9e560009e661639ea6354857e01984ae7a78e6204fa115146c33e0ce805513bc002799805e79d896e0fb9e5644983a26e184ee79b88126e0883a23988ea0e79b5913bc00279980660179e7625b84ae7a783ee795839a44984ee7a3858620384f645d90ce470887e3958e627a99ea23468dba20544ef01783ee79591260009e660e8851a1dc839f163858a7a99dfa35480be37d405f0fb80028669e36795839a01984524499e760e7805e79b8756102916a435917a465881243c8c8e13d405f0e79e760fb80028669e36795839a01984520179e8e1d6840a45a90d645e84ee20383e513bc06611483ee795839a78d8002866839e79d805e7a3875a102916a435917a45990ce4709e6625784da343912620384f686f887e36788167a8405f0009e76799896e017839e0fb80028669e3679580661149126799851a1cc84ee7a88dae2ad451b1469b8513bc3a201980021368d0e13b8d3e36e805e) (ReplayFast.packedGroup 6 0x201812e36c85be140401779d8002785870e0e48452196898a45392d245d819e354801636ddea677e859b36c85be04b84f9067c15a0b9845279d8002785870e26291524b591b605a914e4b4910e45d84b67a7865a19c83ae0e4844e00d80a202f80ca77e812e0679e8e16685be7a98e8a20184fe3678db53a2de760009e161c383ae1b8893a1b48e9a415874a7ab8f5e3a2459b04b8002785839213c84fa2018d9e36c89363e19ea5067c12e22285b6473416b79d8002785870e1d387721fc89527a3415b0eb816a795859a78d819e02f85f2498867205688e3005844d056c15a1669e3606785f205a9e5679d800278587727a3870e254880e70586aa70c415b0eb859a78d819e02f85f229b815a05a9e5679d8002785870e262914e45491564b492d64ac91da46d91ca005844e1d387727a3895220385ba1fc887a7a98e3240a8382238401702f926229b9e760009e161c3898a4569282448914e4b4917632c8cb610a8d527a98db244983ae0009e160e486e220184fe049801604a805677b8086435526329b9e760009e161c3898a45392d245d83ae111843e354877233a51fb17c8d4a12da22529bde760eb800278584521238a6e111419f1669e36056816a79583ae77e819e15f85b616f9e8e7a9877247ccd5211380ca36de18638d419f05a9e5604b859a78d815a79d83ae0009e160e4870e36d91ce17b8772262914e4b4917644384fa13c8db22019ea63548e361a0844e2b18672028819e0d68935262c002785839226251cf0009e160e49e8e20384f245f91764ac92d2455813e0ee9dee33c855e7a84db779d8002785870e1669e36056816a79583ae0e484521239e9e35286827a3895220384f245f91764ac92d245591c204f827221f9dee01c855e7a59ea226b8d0a3ff8db6335459b05a9e5679d8002785845a439859a77e870e46fc0a616b8392473840e31c8c820ee90f246f51cf0e4916645a92d24b5914e45e83ba31d91bd439c002785845a0e49e8e1d6870e44792d2453898b0ee83b633c89c67a8459b79d8002785845a0ff815a05a9e5676991f226290e67a989c216647f70e099e1166deae17e815a79d8002785839278c870e1669e9e34f8e321fd855e7a88cf23fe83ba45491564b592b246d91ca21f880647b47f70009e1679d870e1669e9e17e815a05a83ae77b85760188d0209c91524b591b61fd8f5a3d88d8e7aa86763a68cd600f804a521892e07749c317e90562708e3a2508aea209882230f50e779d8002785845a0e48db216c8d3a1af840a4b4916a45392d645e84fa001870e09c49c317e91cd262c5fa47c83fe05680021d3898a27090e67a991cf1fe90561358e3a06f8f99439de760009e16116816a7958db216c86be4b4914e43989725ec50e779d800278583921ea87b684783ba7058ff71cd90e5270d1f279d8002785845a05a9e5625190567a9897216c9ade19d962d02ec0ba2f0498b7ab91f21d39e760009e1611683ae26291fa1ea87c68478e8a20189c27aa8e9a1cda10d270c9c23fd915a21f92824734e8b09083ae0009e161b88e8a3a69eaa33e89c23fd915a8768ebd47ede762628002785845a5d9867654f51f7208836624d51f32638c6947bde760eb87f61fc8f628479eaa441c24239bc736878459b0e48ce63da83ba1fd91524b591b5056de760009e160569dee1579ea21669e361168e6e1d3910546fc12e16b84f9441c002785839233c9e761c383ba45492d646d89721fca11e09080867a0829939bc16a7958d9e1669e3679d8002785845a0e4815a77b855e7a88cf21c383ba45392d21af9ea645991761d59e8e456928244891564ac91ca32f83ae441867219d865a46488061b8893624e8042093824a39b836d464de7625c8002785870e0e484fe21f887a0058ffe4359eaa1cd90cd39bccbe0eb892239ba1291afc5b21af51070009e160e49e7633c870e11683ba45692824488d9e32f83ae44188061b8912708c824243546bf34e86bd435c0027859dfe01a9e761c3a11e43551070009e160e49e7633c870e11683ba45392d245991761d59e8e45592b247284fe437812e77e81fa3e69eae78c8ffa21f4f9b263868d1d5c75a3e6459b79d8002785815a77b870e1579ea233c8d9e32b816a795839216683c687283ba016800677f845209086827a3895220384fe45d92d2470887e3ff9eaa1cd82951a0c3ae17b8772110459b3678002785839245392d245d859a13f88060a8459b45592b247291524b591b645392d245d9e760009e161c3855e7a88cae0eb812604b9dfa02f81fa17c8446113845219c874e1dc9e8e2548c92203887e1fd9ea63fb8ffa3d6a12a49c42a33678002785839213f84fa203857e0a89e8d056cd9e05a9e5679d80027858392018812a0569ea236e9ea61c3827245392d245d84fe13e8c92201857e16c9e8e78d82a31dc8ec909cde760009e160e483c60ed8ce61169e9e1d59e35056c16a000815a376857505ade760eb8002785839215185427a89dee)) (q (ReplayFast.packedGroup 6 0x262914e4b491662219bae50e880e795913a0fa852a6d98eca00c802205188be1dfa16668048870eb80021ff84d6005867e31f9ea22219e56203960131fc13e114898a456928244891564ac91ca45392d245d8c7e795880e36b919131fc0021ff84d67a780160eb83ea3729109221cdbe0fa47ff11484b678d83ae005816279d875a04f80027858392262914e4b49166447840a7958d3a31f9ea6372852d08cc15a7a3801679d83ae0009e160e487fe116848e08c9e367a79e5647e9dfa16d812e254880e5e284f21ef917a4b591de23647ff7a380161ff9e562039abd1ffde8e04f801679d83ae1ff913a45992d245389891ffdab214a852e058803232b844678d415b04f9e8e05687fe795888608cc01679d83ae0009e16116848e78d9e9e35282311ffc3ae79d895200580027858392769880e6af845a1239e367a78d4a47e9dfa16d812e13c917a4b591de1ff874e23647ff6af83ae6e5844a1f0803603280c66ee86e23018e9e2f0415b1ff83ae79d9e8e25482e604f80161148666262914e45492d24b5916645d91b61fc815a1d3875a7959e362038c926d89ea616d8aeb35489c377e897702f844d1ffde767a3895204f80166eb880e79587fe1148887262914e45492d24b5916646d81591ffde7625480160eb9bae2039e560009e166b087fe116852e78d8cae08c47ff25480027859ac26eb845a2039e361779e551a0cbbe0c54413340826b35284b63634233177852a00c8445056c2e604f9e8e0059e760eb913a14a852e00c8022010804a0518cbe37286e277e9ea61d382ca17387f28599b6222599f104fde760009e161c6871e77f82727aa406b0eb877235284b617b8441005de760009e160e4870e0059e5615185427a89dee33c80620f191564ac927601a9ea6368813e3b09ea904fc15a201813d056ce9a0009e160e49e761c3801679585467a88cf21509dee01883c64569282448815a0b983ae09c9dfe104835208c413f09a8002785839279d870e0059e561519ea233c854277b80620f191564ac91ca04f888225483527a39dfe207827109ace9a0009e160e49e761c3801679585467a88cf21509dee01883c64569282448815a0b983ae1a0813e25488727a3881e09a46833a68002785839279d870e0059e561519ea233c854277b80620f1915a4a0912205682e60eb8806219826b09c9dfe104823309a82321b842730eb910504fde760059e560009e160e4870e1519ea233c854277b80620f191564ac91ca1ff406b79d8016795800278583921c385467a88cf21509dee01883c645592b24728dca01a813e7aa8272201881e7a389521ff43573478f0504fc002785839279d870e33c80620f191564ac92763b0406b0059e563728e0679d800278583921c385467a88cf21509dee01883c645392d2459913a45692824aa91564ac91ca1919daa7688c8e3698daa01a9eae04f9e8e25486827aa8ffe221887e3af83260d58f66308924a4b8928a3a046830059e561519ea21509dee79d800278583921c38cf201883c645592b2472827220187fd09cce9a79d8016795800278583921c385467a88cf21509dee01883c645392d2459913a0eb853a010900e1b88736104413f37283ae207905614e8e3238e81460548d4e2bd406b0009e160e49e761c38cf201883c645692824aa91564ac91ca0eb89763fe888621f83522019dfe090806a39b9ea901acf623af401779d8002785870e05682e6769801678d845a43991be2629dfa453915217e92d24b591b601a8672135819e7a98d3e04f9e321fc874e47d82723678e3238d905a2ba8c3d09cc016000806a1359e3679d9e16116870e262914e4b4819e7a9813e7ab815a0b991524b591b678c88023d89eaa3418e9a1fc874e34f91564ac927645d84e20eb839209c9dee15d812a36e84fe335880601486e109cc002785855e7a88cf23fe8de1067cdb21af413f01a867279d8002785870e0059e36116898a45492d646d90e646f9dfa17e815a0b99da627089721fc874e47d8dc101ade760009e161c3801678d845a26291524b591b643991be77e85fa138815a0b99da601a85b27a9813e7ab898e3e689c207e8dba15d413f0009e161c389762008f5a3d88f6a7aa9e9e341a22d01ade760009e161c3845a26291524b591b645392d245d90e646f9dfa17e839204f84fa1af812a7a99dee07e8f9a7ab9e3201a88024219af104fc002785839279d845a1c3898a45392d2205880645492d646d916643991be77e85fa3678c8236c840a7a9874e01a893a38c894e2638d3e2009eae3da9e9d01ad05678c9ade19e95c9005de760009e161c383ae0e48016067848e7a78d4a47e868277e9e8e04b85b6254880e13c917e45d92b24b49156470813e09c887e77b807201a8fee1579e9677f9ea23428ffa3ff9eae7aa8f8e3a687363c1419f79d8002785870e05682e6262914e45492d24b5917646d816a06785ee17d8ce9067c3ae0009e160e49262110803602f8cb235486e277e9ea6) (ReplayFast.packedGroup 6 0x9e16057c47e057416379d8016799895e0009e1611f816a0589e5505ade760059e662578002785847e05a815d0edc05a00583ae05190ee84ca1190dae21e454416b016801679983ae168859e87b405b79d80027858016799847e0eb88060169e8e257870e01a915245592d64ac91b6472887a0da8592168859e78d9ea677e8d5202f8df61aa816a0b990cd0dac0027858016799806a45492d64639e760169e8e257847e19543531d68d3a17142a33528975058c586057c06a45492d6463865501ade760009e160059e6611f870e262405b2019e760009e160059e6611f839220788262089e561c3898a45392d245d805a7a9858e36c84f5016de760009e160059e6611f870e795898a45392d20e4805a15f86222059e35016de760009e161c380167999e5625b847e26291564ac91ca21f8fee45392d245d9da601a8dae7a8805a049d0da159406b00580027859e560eb839213f84f604ba19a49a8ae9016c0167998d9e36b9ea23808c9a340a1167a7401779d8002785870e0009e160499dee018806a0168392005881e79583b604a91564ac9102057401701a898a45392d245980160589e55005c06a01680160eb80027858392178852a14b80420518cbe37286e24629dfa7a9874e78d85ca0298405058c12677b812a01a898a45592b244080027858062057415b0538c3d049c3ae005805a04981620569e55058c13a34c415b01a812604f898a45392d245d805a05685fe1698161056c15a7a8806a049813e26291524b591b645392d201683ae0a883527a98db21af9e361dc80be238435304c81fa049813e01a805a005800236e86861a2894e2639eae47b874e0d481de2428e323548d3e13543530eb80361b88ca23a88e9a4068e010a8c15a7a8806a049813e262914e4b4917601683ae0009e160e49dfa04b91be78d87720a8859a7a98d521138e360328a9e2bd42330eb8b79058c002785839215f85fa13e812e77e415b36b80027858cf201a812604f898a45592b249d805a0058de23fe8ffe7ab9eaa2638272438412701a805a0059e760009e160e488062079e561c3898a45391564b492b245d927643781267a88cf236b84fe04b9dfa07e8de23fe9eae2638689049c05a208882676990d901ac05a79d8002785845a1239e3601a9e9d016de760009e161c3815a01686aa05880160499ab619f95f9049c15a01686aa1d381622019e8e0059e760eb80027858392116848e78d9e9e47e9dfa049857e1779e5604b823213c91e24a0918108cc94e236412779d8002785845a78d83ae29b9b5a00c85b617390d2795405f15f85de4469e55016c162253815a201801608c8452016805e1b9898a21e8d72455405f01798d5016c05a0d39ded017de760eb80020179e15016c05a058823219f8666114815a2019e8e0059e760eb80027858392860818e7958032010812604c9dfa16d9b5e13c875a45f9e364ac84b611391567a78cb233986da1b983b9016c16208c8666114894e05688067a380160009e160e4805a0da86e60ed91564ac91ca21e834e0d49ded0dac0260079e760eb800278586da32c8e9a1139eaa78d871e1d69b7d0d4c05a007894e2019e760eb80027858392021808e77f9e961c689aa33f83b6454915645792d64ac925246d91ca47f89ca0da8b460979eaa20087f23a68f5a1d69e361138c9a21f8fee3c04233058894e0568806005823250483521b986b62629152455915e4b592b249491b647291fe21e887e43d86e62539e760009e161cd9eaa33e8ffe7a8834e77b8aaa0219e9601c89ca2d18eae0a682e6200435379d83ae0009e160179ab508cc8060059e760eb80027859da6116848e78d9e9e352844211285de19b801e00c803603280c679583ea45f91764ac92d245591c208c86da3288e9e3648d8e2ff8bc108cc94e201800278583921b9887a0639dee01883520f18ff677f41637a3801679d83ae0009e16769816208c89526e69ac21ef875a1f0848e5e39e366f49e9e3018d4a110844a17d80ca0319ea62f08f8a3cd9eae40b9bd90fade760eb80027858392116848e78d9e9e35291fa1109dfa15f812e13c42330569e8e0059e761aa82322549b8508cde76000870e785416305688067a3801679d83ae0009e160e4845208c9e560fa9e361d6816220592d245385ba1aa870e0009e160e483ba0ed8cfa2ad9ea916ede762589b990fac45208c9e56056880679d83ae0009e160e484b67a78ce60fa857e10685f67a98db213d917e4ac91560ee86e6017c71a1c79dfe0179ea90fac0027859e9e3398232795815a7a3801679d83ea1aa89621c39b850fac8067a39e760eb800278583920fa844e3549ea636c85ba13d9b666d7917e1e892b245583b90fade8e79d80be77e85b62549b6508cc15a7a3801679d83ae0009e1620d870e254898a6e1914e1aa92d26e691661d6913a78d9b662339bda08c9ea641c85ce35589c108ccd52372a1e6113415b7a3801679d83ae000813e056823211487fe1358952)))) (q (q (q (ReplayFast.packedGroup 6 0x2c98c611d4c912849471f08083191c2d2c246946f74b091311b4cf3a3cc8cd51afcfd240646bb242906630e83711a9cfda3f58cd51a8cfde2489071190cb362dc45ef2738b69178cb362da412309086d1047c11e0078121173ce1e3898cd5171cbf642a8c6516ec6aa20e45b71aa8841169cc060c445a33839039167c7aa1d8459723e82da0dc459330182310e7d0760e7458f0cc81a20db450347a91ad0ecc3b248a44f736f853113cd2ee4ba44173cf82da104c6aa1e4440b3148f2e2299035101d0c226643ef3148f2e23490350f0cbea0f043eb27c8a690f9d2e24b743c34308c650efd0c20e743bb30183510edc9120b6a1250ecd2e24bc416b2fd81690e7cbf6319436b3018c650d4c2c20c4426b34f906108cc2ca0c4419f495914905ad0b631941630b28f4e1e4415f0b0a12504fcbea3e7412f0cc8371029c0720ef40a32738b6d01bcd5a3558bc101acdca38c40673f7805f3d39065005c3a63568065002d25644d40030029e660059e8e25a9e760029e6615f801279b800278586ee11f86560da8989016cd06363400b0059e8e15f801279b800278583920179eaa1c28cfa3a3805a2069e5617985de17a9dfa78d9ea6029875e34e8416459916a4b492d645391961a9800a1ae83c1016c01279b805e7aa8e8e0009e161c280167a3857e0e4806a795805a78d85f204f9dfa04b850245f92b246683ed016c06a795801279b805e7aa8e8e0009e161c280167a3857e0e4875e1a8919e4a09172460806e77e86027a98db234e805901bc12e0299112140406b0049e6e0179eaa3a38002785870a0059e8e15f839217985de17a9dfa78d9ea61d780a634e86a21bd8415017c0167a3857e0049e6e0009e160e4806a0178cda31c8cf27a8806e17985de1518dbe77e9e36380875e0298fee40484167ab916620286fa25692d2470887d01bc06a01780167a3857e0049e6e0009e16795881a01b9dfa17c9e36057875e45f92b2028415f0059e8e0049e6e206857e44640a331e8c720e4916e466840a0ec86a101bc0167a3801279b9e56206806e7a98002785806a0178ce67a78cf27a8857e0e4819204b8642140841245f917a3e392b24b59e767ab916e477902e028406f01a805e31c80167a3857e0049e6e0009e160e485ea17d86027959e3677e881a1d780a604b841601b850101ac0167a3857e0049e6e0009e160e48c8204f9e361d7806a7a985ea1809e5677e881a029841645a92d645e911901ac01279b80167a3880a15f8002785839204f9e36320801279b80167a3875e36c9e561799dfa029841645a92d64658c8e01a413f17785f61699e55017c0167a3801279b805e0f980167a3857e0049e6e0009e160e4813e7a985ea17d86027959e3677e881a029812e140917e4ac916e1ae840504fcc860059e8e15f801279b8002785839234e9e3617785f27959dfa206812e140917e4ac919a01ac39e1a8405f0179ea204f806a7a9413f0059e8e15f801279b8002785839217a85f61809e5678d9dfa04f875e029917e882841501ac05e7a880167a3857e0049e6e0009e1601a92d6454917a04f9e561779e3679d801279b800278586ee116898904fc392206a1bd028c0167a3857e0049e6e1d4913a2599e5620688dd01ac05e7a8806a3919ead01ad16a0059e8e0009e1601a9e9e3418f8e79d835209a9e3501ad16a0179ea279d80167a3857e0049e6e0009e160e486ee44e848e795881a86f90f20ee405f271801279b800278586fa0059e8e202857e0e483c645392d2459917613d805e7959e36179875e3ea9df9016c4160038501005c0160009e1632280160009e1617b86ba78d40170049e6e0009e160e4805a78d8606188861e7959ea677e859a45f92b24558015016c01279b800278586fa0169e560009e1626291be4539dfa4b4862a0679ea5016c01279b86167a98d3a33891664b4914e0049e6e0009e16005c39e26240130009e160e49e760059e6611f806a45392d2459823278d80120589e8e0169e561848cde77e405b0589e8e004823278d805a04f806a45392d279d80027858016799847e06791be3994013000823278d806a45392d245d916679d9e160e4816a79580121d59e8d004c23278d806a45392d279d80027858016799847e05a9e560679ea6133a19a5059ab245983ae0e4856a36e80121038d2e34d8e327a790564178d023358d8e3648e9a2ff8f9d004c15e77e9e760009e160059e6611f8232133816a8669ab201a856604c9416456928244883ae02880124358242021805505ac15e0ed9df9057c23278d805a04f806a45392d24599e760009e160059e6611f839216591be0299e56103816a34e8d367a39ea67a78dca1fe9eae261815d08cc05a01a914e4b4917600583ae0009e160e481627a3877213c8eca08c83ea14e9dfa795859a47c9ea513cc1627a3806a45392d245d8002785839218186221878db679543eb02f82a2137843d057de760009e16005815e7994163058857e79d8016799895e) (ReplayFast.packedGroup 6 0x45ec336246837545dcb723dd51734048ac145bcd063c0916b32c8d8d275cb363bc89d509acf4a09a51673f1805d457cbbe0c4515b0c4831a09f896944bc9120b687913fecb163184b932e48bf63fe4ff72c18c613d8cf624b94b936f4905e5e387521fb82166f590923598b923fd9bce2c79e813fdcbde3ab8cde31f8f812e4dbd21d48d660859bd6417978e1fb9bc60358b926f38ff67a04b932f7825e337915648a8b924b8912e0bf51572f78eae337915331f8f79452c1a206b8055337cbde3128cdd44ecb1e31851372998a623418d46363513329e911b2c38aad43dc6aa1cf45830a38cf9085c216446858221590f5449c38e5e9511b2fe9119448c2560c4511b0858856446511f2c9961d446c5823188b2658051133f38fca335510f30e9021442d2c248251070e3952943dc38e5e250f30e3979d439cf7e4ad92ee31492ea40d421705a8215434cf3e3b88f9d36dcfc231488ba3cb9035085c5826eb87526f4905e5e38bde1fb8d6636d9bda3f190a24349a0258187526f487ee3198c6a8658ba26f18d9641980d679e89320859b66192a02136ddbd23148fc23c890863df92b64bb92ea40d88ba2319b9a68082da36d50e34288e45437c7c2435cf2a3df48df2fb88dd017c92e0174db73f08c5240d903222288c2382837a36d9b652d4cb2e2d44583160838643550db4a18e81435c58241790d30e0978d433c9ee28d505f2fe8ff940bce86403d2be4b0928d3fecc623fdcb265814fab0e887413afc7423af8745058c91605848df3be88dd3e2c33e2a08c3d3e1cb2e0958b553afc0920fc458305a85826808f661609a121d48f863599a0219490a268690761f995962fe8f228658c626818b062c68bd66828f7e3828ebe4b14f871609a023918f670e397253d8d25648c4e472fe8c65160c16a16047cb4bb92151eccee2406458316083361d48e461f987b21f29ba26e3891216d4e4716087523d88e4516dcfd216d4e470cd838e0ed979e54a97868658f2a5e48d6e2f58f6684983762e982ae06481ba06f88e2318977e5e597a62c188aa3da8e163914f670ed97863ca8336222892224697a65df8c524228f7e4ad92ee46892ea3da903e0ab8e160db81be5e54f6316083361d48bfa0b0815e31888e2319836e222891a2c190761948f621c7c2c21c74f6358595f6359961e3d7cc523c88f5d13dc3aa13d4583160816a6f445833f487523d8978e3d985813dac8ce387458350d83361d48f6a0eda1260dd96062e982d686581ba318843e6f19b66081820203585813dad4360cda1260dd96062ec81ba0688c3e37485313d9cf625e387ee2f78fd22228922244891a6f69b9a6d98f220ad84021da91a24bb92b6581a1966f18d6e3df8f7a41d8eaa4064f632fe83b605788e23188c666e6888a2469bda2c190763ca9b66314864a3598f5f3838e8240f8ecb13c92852e1cb862e087693b0cb2e2f382663ad8c462d545ef2cd85ed028cb360284ebf3a08e8f4a592912dacd663df41631aa8161275c9d62da4e8b248815d399c2c20db831a0c481a23994e6f7f084a284d4e6709e8969391cc5246a91a649592c248892f62b48c1a4104e1f100876937dd2fa378d2964614db70769bc91e3c78e4b74daf2f78c4a2cb825e3ab8b5636acc7e3dd4cdf2cb825e3374da70a482820154d9f0b68d730cd837d34dcd6228d4d3329e8c3d320cc42320406723990b2019478f4b892b91e2c78a2ef878d320cfb23c88b2e2f38eae320480b2028f6d34bcf4e3394cfb0b28ceb2fb8311339d0a62714ce32cb8cdf3ab8b55336cd623a04c932458065323cbee1904c8b2458411321c1068584c832d5922a48c92e249592ba4bc92e63db9032390900531fe15e4ae496b03c80da015495b3ad8f751d4d8a61d499d60e0895a5d5475f2fe87551d4d8a625a82da1d49abe1d79ad225697560e39ac257188fa865837a6b181ba06f9ab26b28c7e42c9ada3658e3a2308e0a358a0c931fcc6a081899d256cbfa2564c7b300831131ccfb20fb4b7b4bb91a11a7c69e4684b7313c92b52bac9ee2add2ee48e8b952a7cf423d28cd529bd2fa272d29648749c73f19065270ceaa1d149771a582b61d8496b6299aba25d896a67549873ca87ae848496b0e183826b097562fe896a0e19ac20e097562fe895e6b595c61d79ad22618fb20fb92ea4bb92262c99e826b389ab2f38c4a262cb2e3ab834a2d549776299aba2568bc62e98ba225d9ac21ff9abe2fc8bfa2f89ac65d59ace2cb825e2629ada42c86b9262c75e6b487c60ad8f2a3148fc222e898640d92ea4bd92ee4b092b644a923e3df82fe2878b95261c75e4219ad125dc38e2fe975525adada42c8c65259cb267a0495f42f8c65256c7565714953248a125238d0a231948df2cd828e2dc48db2f58d623df45a331488d616848873528d91209c13601548173f29019202cb8a28d480323e880202a83790dad0c20da480323e859604b832e01547ff23ba1251fec0561dfc3320db475f571875b2fd8757)) (q (ReplayFast.packedGroup 5 0x2e4978e50d943a0ba9e826f38b2e2f490ea0be82ee1d69bd21f187de6e69b86638838268082da0ed858e6eb923e00080de03d810a0159bc608f836e0dc81be06e888a24b9bca6d99bda31389ee3858f223f080132e592f641040030ed9bae0b6858e004800214a91c548fc2da77f80de03d80560cb86ae09450eb0ba82f65e342eb5e39e826f38bd21d69bd20ba923e4909bd68658c6a6f190764289bda3588f2243a8f7d48fd78e7a09bce09798e1303cc7e2d342eb5e39e826f38bd21d69bd22cb923e0ba92426f5a1963188c6a6f18b9e41d90a26f68d623148f223df92b64ae84f22ada15e28689ee2d49bca3039032381924b29e8af1490de826f38bd23ab8c422d5a15e4ae9241491c9ee2b552438658c6a6f190763588f813c5ce122b54f0b3c58ca23c2523f0bc978d48ec2ce0944dc33708e3548ccfc240d522b0708afd484d0a248452234288c91487c41a1e650cb10990c9482d20a3db52173728535349c09a34983f9484cf4e271520b2e28a311cbcfc641844af1cb84ae1e552031aa878947fce0e233903d47ecfb21684b932e498e147dc07a0208b6d47cc0b62f051ef27785e147ac2d2015515b2fb91593d7d0863d748030b6880133dccf688a50eb2f690e93dacf2e3da4c834218c81029ccfe0294f9b0eaa1c113ec5fe3e6440f0e4a1c90e5c396103439b0e684f913fc39a13f4b5b2cb8b590f1c3920f14b572cb8b552d3cb2e2d3503731490350d8cc560d8503b314903940ccc5240c504331490412b5cc4e2b54acf3138acd2b4cc4e2b451cb49591c9479d2564844b974b08b95478d2c24af51cf4b891cd476d2ee47651df4799201325d2d24968c95308d24e30851db4918c21473d24a3084b9748f8b95472d2422e545ef2f985ed470c2c20dc503f314903d302cf2a30241230eb81210a8c3a60a8459b0e6859946fc3a688950ef0ea90ed46ecd2279151b70eba1e146bc3aa85d51a70eaa1310fec3a20fe43f70e883f5279c9ae2794ea72cf8ea5094cb4209443f30e883f1112c3a6112444f0e9844d14ac3aa14a44470e98445110c3a6110443f0e9843d2dbcb362db4b772cd8b75282c9b2282453b0ea853914bc3aa14b45370ea853514cc3aa14c40130049e6d1b7c3ae1b746e30eb86e11b6c3ae1b646d70eb86d5468c3ae843483f0b2883d44ecbf244e4d9f2448d9d34bc8fe34b519f0e991f9466c53e46e51970af830d464cbf2319518b070a189461c9f62f0518329e8ab945fc1ba) (ReplayFast.packedGroup 4 0xc65a030b283193a9cf323a946832e88681679cc362ae59d70238d1e27958e306d8055629c9e63458ab9073c37e071c1c607380555e3cd6e43757570408309581c1020c655c73cb90e9360cd82335480b44291e2202520f1cf920e1d254572ef831950ec2c20c654373819071505c0b2134541326e8eaa178516742891654c8cbb62c052ef24b8371000c00258152eb1f78f754b8cdaa2d552df281a18d3d8cf6240152d731482b63cb91ca4bf903129bcace29b90314b4cc420988eba2d552c33d3892e41c52bf02a81114acd0923ec929b3c892994abc9224a852ab04492a700d82954a8cfde419514727291453e1ceaa3e1529f38390394a6ce0a40c52972ab808e279520713c9205487c92648752933d186b23a952833069031147c51e211527b2f88c5d49dcfb23c8903120dc83630f52730fb8b72302526b01e8111499c0420a552633418df2495ccb23c050d71f190d547aca822ac480b3ab8d6220242df0b791e9000c0025e387562e7913a6f18b0a6f2a18a06f9255496cbf642d8c5d45cc5ee2739171000cb260005257680838263852532b58a6e40e524f2f888e1490e1564a6523f0b38055471cf2243acfb240d4b930de82eb0db833624e4003))) (q (ReplayFast.packedGroup 1 0x41780016b5d1ca4b25ad30ae8c726b3cf2e2e592f56b2cd0637c9ac732c8f056b0ce963c15abf0b181156aec7ae3dd5ab73f790716acc0ce) (ReplayFast.packedGroup 0 0x3))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,50419776),(2,219929),(4,307644377235823481312541718),(5,26757124263),(6,201515),(22,17075374771368),(23,17626477194911),(25,34276210359),(26,17486885510315),(27,15903245291158),(40,29046968980),(41,20075358734882),(46,8670227178528391),(71,13766483845257),(72,12806297577109),(73,2310119822496472058010),(75,25543126155),(77,33609554571),(79,17625670871253),(86,17208107947659),(87,25550470809),(88,17548613347993),(90,129785),(102,28506688165),(103,219935),(113,3500961729889246852),(115,917894696594268122326148),(122,14179607584911),(123,17073763356869),(133,17411842592797),(140,29039080084),(141,33750622348),(148,12252775786643),(154,17626477220583),(155,221977),(156,32932193941),(157,17211733936794),(168,16036111404687),(183,6838365632402564),(186,2346201994620342971534),(194,40183944),(199,196383),(212,29032788628),(213,8883537143499444),(216,10066995192540174),(218,65372825),(229,10351220965264902),(230,20492643227146),(231,127617),(236,196437),(237,49114783),(238,33461973652),(239,127681),(240,65383105),(241,20079522630148),(249,213885),(250,8177645703238280),(251,13449243308617247),(252,15691170269828),(253,15692244011652),(254,15692245060228),(257,65372862),(258,13449243308622391),(259,20080730589717),(260,8668437381212822),(261,8773990497479327),(270,586227236880787359408919684),(271,12530342776454),(272,15829952975015),(273,15828877659782),(274,15829951401606),(275,15829952974470),(299,2273153327120027823253),(315,34425137384),(316,211839),(317,16309915047562),(318,9058833263841424),(319,20492646372874),(320,222007),(326,6838640511356036),(327,8809174867457163),(330,12805221734026),(331,16105367754923),(332,16103756617354),(333,16105367230090),(334,16105367754378),(338,17487424769198),(352,28636441241),(355,21380014731),(356,33468265108),(357,25952075418),(358,40026002959),(359,2861373215666866762262),(360,13449243308613151),(361,33460399252),(365,8914727985834650),(366,13081847360170),(368,16177315796634),(369,130809),(371,4602202692570930850),(376,32805857988),(379,64072393),(400,32805857940),(416,33191962760),(423,193335),(424,17556546614943),(425,8989294401258658),(430,9024755789545110),(431,34426185915),(436,8777913827689634),(437,16655125670067),(438,16654588274322),(439,16655125145234),(440,16655125669522),(445,215833),(450,215863),(455,7614208122626703),(459,17626478013678),(468,45174824),(469,110737),(470,127633),(471,78481),(479,21380013195),(482,25549431974),(483,195449),(492,17626208793269),(498,211791),(509,3464686354609224217),(510,1792258112351079304324),(511,25953123990),(512,3501596492101915268),(514,1989299136972019497734664),(517,34426185971),(521,2309632869821058452612),(525,7402624618682010),(526,25550480554),(527,33468265096),(545,16042292236455),(566,13238136269738552),(567,34013014681),(568,66976472),(596,34274623126),(598,3470297994296363872309),(599,66433217),(601,109201),(602,3500503712831706249),(605,5590769657777778201),(609,5588725115503012374),(610,6129301867162806813),(618,23381431069213),(624,24340146293),(625,17626478013630),(626,217935),(629,17416820206281),(633,15696547383940),(638,3627909143811658884),(642,15833181032070),(655,8670227170405511),(665,15970888681608),(667,605636479971939107771462),(679,8989020060222626),(685,7444104811786046486),(691,11759150178276422),(692,11759150178276366),(693,11759150178274318),(698,3811381663634458186262),(699,32130567823),(723,11970670340647492),(724,11969020535539732),(725,11970670340647444),(726,11970669802981396),(730,6777925770110070825),(731,29046966420),(732,196473),(733,16796599290004),(734,211767),(735,23380216293908),(737,10913279717174822),(740,4582425151189888142),(741,7588219999861902358),(770,13238136269205017),(771,13272492107934276),(776,7570346339377648666),(796,13449243309403679),(798,27017948308),(799,193365),(800,4477021454903828),(801,27017948305),(802,8988945020709526),(803,32805040788),(804,34426681015),(805,7011619336587609122),(822,6633810580958384688),(823,11971292707437081),(824,6129301867162806804),(825,17557488239294),(826,28628561044),(829,2237909832022910980),(830,28636426900),(841,26488166565),(843,34291942071),(844,33609588378),(845,5912986078203382792),(860,13081841052814),(864,2300987370801761702562),(869,33347178664),(870,8739490763428382),(871,25146769038),(873,3843905110712587398),(874,6147421822285557816),(875,1182847685960440756761),(877,26268053304887),(880,8424898648693914),(881,3500504126356786308),(888,217903),(889,8918308121838754),(890,4566173758381447842),(892,17075374771400),(893,196399),(903,2861373215735853896214),(910,34154060974),(911,4602343701983356590),(913,131225),(921,1995749532796755456657),(923,2142998696647255413286),(930,34274623129),(931,217969),(937,17213353486002),(943,4403547735311077538),(944,23380884744733),(945,20151478309988),(946,196465),(962,17350658468020),(965,11757088457383438),(983,2292093077306236975),(984,6147422097700345948),(985,6062590094752797),(986,5588935808879710742),(993,11979542804607061),(994,33609578123),(996,18422598474244),(997,25030561155115),(998,6556823552086183),(1002,32796664995),(1020,17208106628237),(1021,110673),(1022,56729289),(1024,12389946041485),(1027,193393),(1035,13273318893330480),(1036,13449243308649582),(1037,13449243308649534),(1038,13449243308645438),(1039,13449243307596862),(1040,13449173917031486),(1074,16930540704391),(1075,5912387943879447048),(1076,9024618759286453),(1077,6777925768231022105),(1078,14504772184875056),(1079,6777925768231022121),(1080,66976409),(1081,605636480078045203430456),(1082,13449243309435966),(1083,16311526184591),(1084,8737564460614173),(1085,12875151526036),(1087,22278554290692),(1089,11840188875293),(1090,215881),(1091,34021169307),(1092,8918925657080994),(1093,33609582234),(1094,31729751236),(1095,34146179198),(1096,29031214101),(1097,8948670694720029),(1099,16930138055839),(1100,61972164),(1101,2291817406919859064968),(1102,201),(1103,211743),(1105,171807),(1106,3500504125148569220),(1108,6147175325250924600),(1109,1155105405740649560601),(1110,3843903803834835594),(1111,33208480404),(1113,34291936927),(1114,17075106334888),(1115,8883537141147816),(1116,9059798297449100),(1117,6904026559683801144),(1118,25144671886),(1119,25144671889),(1120,31730015884),(1121,8671258779161238),(1122,27835063953),(1124,131273),(1125,14863981160072),(1126,23801450149),(1127,31319215759),(1128,16654588274325),(1129,16448965138058),(1131,17271987721866),(1133,16861283575442),(1134,17075369240229),(1135,15828877659791),(1136,25543128217),(1137,13449243309437502),(1138,7732335187937758230),(1139,7516303143849202714),(1142,7444245549811274778),(1143,208709),(1144,215929),(1145,219977),(1146,27968739467),(1147,32809267413),(1148,8670227165942407),(1149,29046936197),(1150,13449243309399583),(1151,13449243307568687),(1152,13081847360166),(1153,196425),(1154,910662335332033865887814212),(1155,4548370188807260308),(1156,34291940535),(1157,16448964613770),(1159,8667954730581654),(1160,34291938999),(1162,8388202043367057),(1164,13449243307572283),(1166,12253447923859),(1167,3500504125817818244),(1168,189263),(1169,11759150178275854),(1170,31998451398),(1171,66976469),(1172,605636479688402410175502),(1173,8883537140631764),(1174,66450128),(1175,7335878509758284834),(1176,8883537141147848),(1177,12389946037892),(1178,7047339814490758),(1180,1182883750152150728217),(1181,13449243309437550),(1182,67218128),(1183,31729981579),(1184,13449243307596875),(1188,17212682104501),(1189,4259434681573413005),(1190,13449243308651087),(1191,13449243308620847),(1192,17626476149947),(1193,12389946035844),(1194,3609223354269110916),(1195,17626476148383),(1196,26267918594639),(1199,7047339143139972),(1200,17557083483807),(1204,11971288278264345),(1205,605636479688952568639001),(1207,16936051485831),(1208,605581067610519321735188),(1210,3470297994300122753561),(1211,17548070171798),(1224,17005708940430),(1284,29046925893),(1285,8174891678372487),(1293,17557085584495),(1294,29032788616),(1301,33208480392),(1393,13449243309407287),(1409,14866129955985),(1493,22722979985),(1507,6777925766079606313),(1577,3826384741634218116),(1592,1912738514860599219332),(1653,16864778488461),(1657,31729989260),(1664,29039080072),(1699,4475677003494018184),(1708,29031214089),(1709,17556546616507),(1710,3470297994300122754613),(1711,3608801210791957124),(1712,8883743705385140),(1713,8883537140631732),(1714,8883537141141684),(1715,3534842632115397881366),(1716,605636533169198143663647),(1717,6795586465444695062),(1825,4474338760936452153),(1834,2584132431915209993224),(1929,8739491302928489),(1952,109264),(2088,16248981201464),(2121,25550470806),(2123,25543124622),(2126,34021169339),(2127,17626474052795),(2129,27836125838),(2130,31998186126),(2131,8809174867466906),(2132,8914727983733402),(2134,16383070510219),(2135,213845),(2136,27017948296),(2138,8847113526539938),(2139,2125489689979423114394),(2140,8953285390736538),(2143,8671395410446998),(2146,54365326),(2147,33073499286),(2148,4474618582875257880),(2149,103057),(2151,217929),(2152,193353),(2157,199463),(2163,203557),(2164,187173),(2173,207629),(2176,199467),(2181,26488164517)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35072,get4 s35072 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35072 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d04f633ab8f618d6c3022f0635714e85658d4e0de8128e4e838634f0708e322bc634b38c8b018d1c8e6266634342f8e46844a3398cfd38a358937d8ced30e0e093058cdc67a269482b20a8c3d8ccc52e15a632f3f4901d8cacfd230f4ebf1308ebd8c9cbea2db60770f286721375f777dd86ea1be9f857dddf761c3a0758c8c78a109842a146a16a21062530f287412a1c1aa2a18af53d8cc423d88b5578ade2a894a3227e0849678663238949f698c7c41a24387998c6cb66279440b42084098c5c91e4a84d8335e8d818c4d076269518f2f7918e43547672f78f2a0ad90d61f192b62de87658c3c01e00881f18c2c7360c4630775e8e1675744f704e84f58c0c3ae0ea88498bfcd4a11062e312ea2e18bbc38a61d62af143850a8bba2ae11262fb0e094098bdc8f626462f30e093798bbccb610d80558bad9960e098398a9e2a66a162e72319cc98b8cd4a02c84498b7d10a4335c6b3829c6987dcd5211051d387d91d18b6c0be10f62d701e81158b4c0b211162cf02c843d8b2c67226462c719e89918b0c6ae1e462bf19789918aecf8e3c062b722b88a62269a4d8acc4468abc03e33562ab23488ba69862a722d9d218a8cd52111629f02a81f1187c0be18781f18a6c0b2015629737b8cd5078c1320785b3354f95aa0e09575195c146469458b6cc88666c5401b162801a195629335491bd8a3cd6619287c28084fa73018fa58a2c4861249e5d0b8c3020b8401b00683997c5e28a7c587227db628b1bf86fa7bf6167240a1658a1cf2242190318a0c66e264627f3a686d9891c0ae0c0a24589ecbea3b785e1471d07a47162772958d0a02089e5050c23e05080556f1cfc26f162730b688fa0de452f14b853a04e857989be09a8078e62825626b35893c5899e2661e987aa5dc62675f887be6c0626310088ce7f2625f1f687ae1f7975d876cf22876625b35987c21009fcd267c65e26762578949f827d584727866253894845a1229e39894de7a1179fcd893ca0e362621f35998b96becd626be5e2b78a848611b849e7825e2b88784921189e29887e21e783624b22c84027f65e271d48d66789624701e8119890c74a88fc2421b8623b00880420a6623700780360a6547f51f94822a7623300e803e2a7622f2c38c5d88adbd63636227372852d888c0fa0398055887c47a7d34ce73398ba2257621b01082a5884ceb6454620f2f88c65791cd423d55bcb40a9e466f252333c89231072c1d20728055882ceaa17b6207024809a2db61ff32a802a33382963c1864187ecd3e362a1f33278e3587bcc122b34c1b3068acd87ac37a30d8bba2c061e72f8a1e63a691a287a61e32f885e2878864187acf063478b6d879c6421788242878c0960a561df41e8fb2876cf762dc9031875c06e11361cb2a18055028cbe602861c7021808e2db514b866914a371e19a0de83760b58dc5870c1a606c805586fc0f6037805586ec13207961b330c8aad86bc3360dd61ab28081b62bd61a732f8f0d866c32e0b3837148ecf2e1d851ab0cb9239261c8b60ae89860ca91aa0678361861c8ee0dd618337f901d85ec50620e60d7424a0d541acc3241a523f0b5923d85dc3826a6616706e8375855c34a7cf61432f38bd6610612b42ca1294b3cf2a4b361373ca8f22658613324081ba0de612b3198ba22e986b96b5dad63df612315e90ee159611f42190925b94aeb3138ae9455cf2a455611b4248dad845cbf22ca8c6d454cbce4548b55844cb2631a610f0e09a3d842c1da0dd49870ae8985451d1460d8498722d8985832ceb609b5ebf3ca9e353f6cfda41c5eaf8739101742cf2a3c89d097aacba631942e308e82e17a8ccb23c35e1734883f9687da1e23588c26935a1f68788c6708523728788ba2349a212d6cd623d74a1f23288b22339a6d09bcb2e2d6922648da15e2ad826e4ae82fe2878f796f2cf2e5ff401327b80114b3d086785512b40f8b7f2dc8f7d2d6cb2e2df8b5a7a882fe44a826e2ad92ce6f25ea32868a2a2ad92b63de5e9f1c292f636d5e9b3518d422f05e9742197e96f5cd066f55e7772590867275e6f3c88f2a59f5e673ac91773ec917640d5e4f3c88f2a7405e473c88f2a60144f715484f54c0c67215e4503140930178dcbce3ab8c424b85e33302918f2dc8db5006c01a4635e1745d8db50aac10e0b2a1610a7c2aa009829d77fc7c667e5dfb3ab8f7577bcd4a1135dab0088111769c8f62655da3383903d704c1460155bdb03b80556f5cd0240951af23e833636786aa1e2883a210860a05191ad183cdca1838531451d1462b55bd33f088c240d52eb3ac92e96f3cd223c05bcb2858f796f1c8c24a744132e98ba223984116ebc33616d5b9b3c88f756e1c41a1345b7f03b80fe0154d8735f8d863355b6710784cd6d8cdba3355b5f1998995477c6aa458cfde2104e234779161386ce223868cd56d6c332072836d6bfca0a2f05af32fe83116b7ce1239f52db4b690056b6cb4e31fcc7e3db5ab33ef91d9417d10a2e58a360ab9ab1) (ReplayFast.packedGroup 6 0x3598d626c8650359487ae59b5b1b3599b19461cf5246164ff3d389166ad4b4f2f58b4d93ecef63b58cd593dcdf61745adb2f39ad9482cbf22c58c5d2d3cb4e48ba15e86792ba48264f33598b8193bc8ae47164eb4428a31939cd6243564e32f8864127ec9b227e5c7f1f787c671f64df14485718f4c41a8f464cb0f2865a6e1856a1438d85504d1e24428f825048a3124acf4e24a90718e9c9ee8e963e7196a3e586ac65a932543730e94354b9cf4e41851e72c6a1a928dd0061e392e62e291e628d64db2c69e81935d0c688364d33ca87ba3dd64cf3408d89932c41a8f164c71d28d128e464c32e0900e39d408b022a4096b1cc9a6b164bf1c89f8992ecca63328f0592dc06e11264b332d8cca3d5a2b18d9ccca33089b68d964af32a8cba36264ab3298cb636264a77a68d890a8c4ce0a884dd928ccb6111634b32d89b233089b68d2649f32a8cba363649b32a8cba0e983a236284d14b8cbce4b8649718184d1924c79a1e28f461b7648f4ad84f240f648b359a47d921cdbe14e64830359eb5308cb96308647f3c88fc223190e588ac26a88a409302483f591eca5a36564773b28e7991cc10a136646f3c89da143bc61243b43fb02483f991ac3ca1d262438908741919c2421b764633d48f4637a645f3c8a45e87240ef50580ee137645f3598b7d916ce923c18c9a3d5645710f8442031806d914e0860d79ee5913c4460318791912d2b613c91fd911cbde0ac82fd393ce4e8275b670548539037c0de6d964430e883aa159643f429901d90ec3ca1596437429a405907c4de1338d4a37c5b0b90787ee1f19b098fbd0b28fb643320785696cecd666ce642f2dc88d990ac3ca4c05afb3599af982cc242210609b2f38ce1809e02682c8e5a8264adb2b68c3d909c6722696423197a2f5907d76e1f097f9906cba22e98791905cc9e32f8f056b0ce963fa8c9e6b0635f3eca35d904cf2a3c89b118ffcc9e32f8f010b4c78a1e682d21b752db3ef98e24b6635f8d791c56acce9a8f642f37cb82f27a158e33159ab1346c5128ff43fb34683f906ac1aa638640f1448845902cd220fd5e673c89e65901cfc6407640314186318ffc42601563fb23ca13d505d41613763f73c29f298fce0760f2941750581118fbc8f226663eb23192318f9c3ca6e163e323c92a16aecf2a6ae63df02c81158f6cd223c161a7327a1a58f5c3a21cf628323da2818adc9063395bdb47d830d228cd6235995dd225c8a22259cd94f3e2b64f39a6d0facbf22c583e940bd02e3df49f32fc8b1627c8a5e29a80826f663d324392018f3cbde1fa8f7d484c92a48449c742889c51e3cf6e1e390052bfcc622e78afd8f2cf2a3c89cf18f1c3ca13362b326c8b3a2f0417305c817e01551972fb827e4654c0f2f38c0d887c6b6094c2be094515f2e8915d824c3ae0e987952d2e0b67cb8b4a82453cf225a2b1256cbce25653a74f393d201553a34e993a20154f73358a21d2e0cf722e08f81303cc0e3e05ab30ca9ab1581c2ca5814f632f38f618f0c74a1cf8e9a1b850673198ba241963bf246a1257aadeaa0de50673f189324194ffb2fc8ff98eec37a2e98c618edc89a22399618ecc2da24983798eacb1a8eaa3af2e78c618eac1c238a8afd8e9c6428e78eaa26e8f828688a318c6e31a5a688a659a639b31484f22ad8c16872638f2c68c622e78ba62bd8c360db631b223889a59f576b3598d625da62b3223889a697626f0e9a2b151fcf4e51f60a3828a26d877cf2287762ab2f7a38d8a2c8a68aa5a1f123a28947fcf2e47f42cf0b3836d48dda1e40a9235477c91647751fb41f91f9435cbde4356143422a3996ebcd1e8c6440b3ec84090b8c0ae0b852ef2f7a1414b4c2da4bb4e9f2449bad0e4cbd24b440a70e480a538fce9e38f4c833148c818e8c2c21ff639f2f88b6d2f9cbfa25749d72f989d58e6cfc2226a1c98e5c2ca6bc63233828c1a40e61cb3c890352becafe2be8a0287243db1aa83da0f5a32136aceae36a8b4d322cf4e3224a4302d8a4228263931d2873e3a68f018e3cf2a1f18f798e2c3368ca63870cd836d8e0c2c20c6858e25a637f42fa20d8dbd0ba3b890258d7d2f20f99005202e34226b8cca32983be202a35e3c08f062f8a36e2db635f20283be8d0934e8ce89ae8dd8c564c3a35e4d5a37b42c8e458d7c34a8d7511b26b89b6446480b202a3718ddcbe2178634f26d8cc226c8cb62c6a34e2bd637326b89b62c98aad8dac9ae26c8cb63298bf22ca8a5e298810a363480b0ef88098d8c9ae3328ca62fb8b6e178828e3c1480b3298cc28d08e0226b89b6202a33a06195072c98ab1202e362329a342330913a38089ae391875e2fe907642c93562db8c622c1934e0c2934600b803e033811619c899222291c64bc92f6857880a26a9341202d3c64f4950620263638d08ca626b8cca8d890b28da8be217887563c1a36f0a3a3398dac25600b8052315829a1d7934e8d793558d9cfea30f636300b8052391a20e0a655072f28bd6541635f4d18c82)) (q (ReplayFast.packedGroup 6 0x3aa90126b689ba2ab8ac230d8a8229f81868ea85b54ecd3b284e545733889621e38b264ee983a002896660b8c462f38b2e0c88c5660288c63f0a1ca4bca15e4738a720d28c462d489ba2ab93b337f80014ddc25e2d5536f37f818695e52cb00a804e0a54ce30e0800b258878e315800a5c182b22f7a1968448b261d599824289e822e78ba22e98d62665998a3c88b2e4b29966338994e4db87de4ec4ce32f782b231587c623490d695d8f264ad89ee307913e338536f64b8fd23c893be4ed845295b86aa642879638388d610a903e32592f63aaa52d4b2cf22315832a2318fc287292f64bf8b9606789ee338c36233899853eec10a19d8989002c9624db93765c1992e62d8fba0ac8bde4ee99963c88f7e4b2800a8658b266609e820359caa66253bb46c878d4ecc262832536f258878e315970662d8fba4db82b22f7a19666080d684490a26658f2223692b64b284f2002a4460958a866628b2e6b589ea27b99868eba18a38181c240f88d664253774dd97661f697d54ddc7de1fb9af54dbd7061fb98b5258c38625852db18481f6159522b2c69229497c26a3a1e4ce37c9015258c75e2584b232fe9605258cb222f58a0e1e3835a0e2925e258898235891b25c78f223a1903e4bd92fa4788e8e3db8e8239e8eaa2c18b0a37687567a0970e84e8b9e29ea18a2ae8aae07e81c206089e62508d0a80e525f0e291b25c78f2222b8e86497528b0259bad497e48e236522f2c19e81245c7ba1fa96fd183cf4e24591de1aa9ab620e833e183878946cd0a284451472e78af5439cba251544af13684ae1334f273c890e52c4c18637f8b113c7c9ee2c292413a1ce063838e0a5bd970e379cb1a0708afd325d29237990212c8c75e2c84b4f09ea21d027cc020a2809d1e7c3ae0e9879d225c8ae2254b230e2a1960e197092a1cefa93849db1aa89d929dc91e28dc8e22e889c526fc3ae0ea8839262cb22949487b3be90211e3c87a826878e1d798351fce1a2236478f1d7887a82697061fc97ee1e388765f547f321ea09a44e982635897064978bce3ab8c423ca8f6e4aea15e262478f1b9887a826913a6098f5a84490c61d58ba62c997064db9376497835a1d38a8660a878e32298091e3cd623108eae2c28b4e26e922e26f8bce2cb8fbe63892da4518a361e38a764a28f263c78e86325849646c87f12a1c7569568a85497c75e21ea09a259982d475d2f2451e15e26a4fbb35998b53edc63a02f8449387c2ba2328e1d3e0cb0a27b81963849241338c192862487b826887a0e09991303c0860a6487b0e08879284cb0a27b8196451487b0aca09a3d68c561d5a1122e990c6338887a1f187de6538c8a64b487b201913a6608d621d58be26628eae3108b2e4ec93ba2c98bde3038f8226e89be4aea15e0f9839248b90063ee8fb62849ad63c9925e4758879284d13a6608d6228489ee930a566661657f183883948bcdda2b081860004ce344e998235887562f8998a3108b262f7835a65998e21f187de0bd82fa653992e3388a8648b99868678b0a43358e33ef8eae3108b2e3038f8226e92b64ae98e20f98a724018dda2ab657b0f2867615e65772f787c63ca9ad595cc3ca141856995bd8b68f4992d952c19208965430ae836194cd2f694bd1e23db43b347183b2955514722f8e124514f1727b8f1502ec0c202e64d73b692918eac84a24385318e9c67e264609b95090f7826902a0e28386952894e3d6a4d695390f577ecbce77e50f75c490f695b609b0e1a54a826a3aa94b956e3ca87ba8e982560a39e3656063a755b87ba2fe913a55e8c622f58d622c18b0e94ca3a655f652f1d7a3a95e3cbd65e363ab826838a0e18c565c796fe5478f2a1ee82ba44e8b261d5970a7a08bc635888da5c492b64b18b2e2ad8e8e94b89ee5c3a3aa8eb96f6381864e3a0609b0e1a54a826838a0e1a54a5c7951e1d58ba6322a56f216970195acd625c26567381a3ad826c75e56381628266563280a189887c33a88758a76298ab1957c10219d831a13784ce0b19ded93bc0fa0a183092c4ca7a2c48ab9826c85a1d7957143de4ee4bd91e24bca15e3c88bce3108eae8268f760e1a4d209587e65bf90f65bc83ca5bb62c333f83c52a1c7562e98ba22e78b9a8448b2629ea3ae2a190564118c3e8b08341956cba632249db243a179027c9da47da1c6881809d955cc4282665530e296f9953d0c6391654b952838655aa54a0e283861d796f9952c86e950c38a0e1a541951cb0a3a06543562a53f1d7971994ec1862b065373c2a0b594ccc5655b957e55e95823ca82ba2f58d6227b8b2e6b5652f4bb8c565c4970a5bf8c423588f2a0ae8daa2849ad594ad21a2b56527061822d8ebcb0e8eb9249948cb0e318651f2ca9e81946cb0e945cbfa318651329c8acd277c9de8dd452329f8522375650f21a9979490ce824908ad52b7cade2f043572db8356190456f141856d942caee2f054133588bd647894122e288d95f3c7ba1f487ea5f35b3b3589b398b9c8d28b96507) (ReplayFast.packedGroup 6 0x1768d6206481965ada14a5b1568f01e82a54d0c7a6387533f0ed95b5307d0825a993424cfa08e83196da307968e5b4a5fe41f96d55a3cc1e437e0c68c84c1f560a6065b4a6128af92f6478a5f657990825a9a60e307963a5a390de8bd96715a3cbd69794c1f98196d2984a5f6579968e83196da3f088c2307a609984e5f635995e5983e6065b4a5f6579968e83196da3f0961242096a6197963a2308c1e359a60b55287ee2f78f258afe0c65b6a6065b48f225a38fc242096a658490366f4888a8af9639981d0820ef96a597dd61242096a65a3a42642fa5f5980c7c623660c742096a684a95b642c8e46831643f3f18dfe90f65ff2fd90c28db8ee23ba8f9d97ec90226460c7831954997dd6d6219958191bc11e781632342196d9823d65a5a3885e5604c1f5a38c1e21996d53ebd13a2794c1f4208be65a9497713ca3222de90825a98f228729bd240f8c1e3eb968e823967291b95b68e888ee0cd954a25d8841823d0825a988e6823646f2de913e0aea5aa17283618c8d0825a990a642e96da91b96d14a7cfb24a761530cda151420d0828c895b597acb062c78b0e5ad96c606592458c8c386560508397d967242096d242787ba3caa32297a6153246a1518c8d0825b4909e560a5f659c8f2a4ad84f297e96da967a14258e968e246a32197ed58297e96d6216968e248a323057a32197ed5824288e468c865f756083b6215968d97cc64e2d665ef2fe8143050a599420e5f25a390820ed9671420d58217196da229816a5b5908257192fa272a5f25a38bf60e3954a0b08c628efa5ee8e165f3216816a5b540cb032844597bd13a0648b062c3963a5ad96c6383924597ac8da979d13a5ad63230e395493e7d01a13b8f9e35091118b8d10a0be90cd842d5b6831c3825604eeb3ba9f7b34084ed7c7cfb241f90316d5c17a06280552adc8c22ad4a5b02c8a5a365811e8b585a60b2a2e16d2d05618a8e396d1d54a57980d65ad5b3f2fe8c6d251c01611280c62f042eb0ba894543dd58a561839b42590f50e5c3961c887261be9f1d0e5c3961bf872a7de43977be87027c1400f0e5800e0e640eb30089fa01580ea29859eb67a95e96bac90284259eb6cf977267a9b2e0e398c567adb3e5dc98c60e09aea67a4ad32428ce50d7c4f21f28e0a2b4835e8c85b3f1d795e96c7c0aa86e5b0f0b0831a8e082020cb836d6bae38e6d1a1126ba8b0a44e9b3d6bad0b26d58e0a2b190be6d48fb241d913a1d58b262599b3e2e98bc66d289ee2cb88764b59b026c384126c7838267aa13223e9aea38e88c28315abf0c49abe0c265e300d804207965df08f8341262c8ea8af4107041867a26250af13784d202c844d050c1420dc46bb0b090ae3cd86b9050c31a0c480aa01e81410fdc07e34383f514ac14614a65db2d08b360a965d7975a066394a055975ce5a395a0e9974c2c202a83196f6cbee0a29bd9973ce9a1b565cb060822d1cec32a0ae88b60d840931ce8091369cda6938607b00881e53deceae3de4527000838e634442725995f50f6c8e60f686aa20e878a1cf874210a84263698efe3b6852633543db23983d97e2df8a7de870e81e5f8b1ba86fa7e24ad31f284f22b465c72f787ea3dd65c323e899996fd0b288365bb10085d58c9cf128c98f0596ddf667e0846e7d45aff01b9afd96ccfc6428901996bc94e5f39c8596acf2e1da65a708f8295968cb362cf8f11967c8aa76852830b082ea96643eb04383e92e2cf2a1f08e1d2b4cad62b48b8a4a0638f06fa38d966c2c20de5fdf23384027f765973f790617bfdf2a1c99efd399ce660cba381964c78a6f3c7923d4a58d1d1dbce1d1658f0c6899202c84b2111658b42c8999961c28e938658329b8c12417644f6db8c8209798d1887c78a32c8f4691353cf3829d2147bc03a01181dd3b9cee62fa91ed419d0a2419489722593cd6d9c33a88742cf0cb82cd374cdd26d9505f2f5905d8abc3a68ab426f2f6826d0f6c3a20f661ff013a1fd6b4cc526b453234c8906d375ca7e375442f243a31e1e6842e045657b2479ab58c8d03e2e2a32195bce0a719652f3ec9039949c9fe2bd648f1ef8f69037c66a03746432fa864171fdc7e5f587ae5fb4ef723591c5325cc963b58cd63bd8c95445cb3a44564471f9a4f16f3dbce1cf63d73588e758eacb3e3c3621f1b08251870c3ae8f561a337f9021832cb422cf86e1826c9e22db5cab06596cd6ebc0a209c85ed2e3cb8e2b55af73ab8f6d638cf4e23f906d515c75e00253bb19aa1c208653b33aaa13907cca7a2a081f131fcc7e2d548272ec82c62094ec31928f5d338c9fe2f0431f0c783612adcfc23c9451f146851e015478f35990dd16dce0a661400b258878e0028ce216d97d6865a11225998264bb90a260b8d6260e8ec23ad8f2231f45b7338878e0028962315896660b8b2e2f38c464ee983a3c8a1968448b266098d6251585b65fb82ba4ec8eaa4048f6e6b692b626e8ab62ab89ee29e98294ecc9621e393b251545b73f48f221aa93b2))) (q (q (ReplayFast.packedGroup 6 0x785426b0e790763f1826a4648e8592fd562913c38254a5dff0e7a322000a12a2f98d2e77fa44e54a647341d8c69913e10a1f1a40f0e098d977fda1277f97258e0da123589a057b9dfce7b985ae7fd63230e7a3218c9c3a60e884d18c8d07642798f239190f16bfca3e6bf631f0e195952d5cc422d563170b1831981fc2b69234ebf3af8741792ccb23d486de1e452ab01e92a977dc67e91c45bf79f9e4a16f9df5121dfce1219fbd2d5cbca2d55fbb81f98f5204c40222c88127ee5fc71009fc5188c62287d62f70e19a198b5c44287d8f4a1cb62bf110a2da10f8cb60078dc57f1c8b27f162a301280520d0911589ee112019617f099a17d88ad0925e8621342498f585fcc4688461630e098e5852c21663c5f2f7cb97a1842c38263c60c7426909e701608f5e1838e636607f0e09a157ffd0763915f6f684838663c5f2f0e098f57bfc38a68445f717da2a1221cbee17844b712d8885795c2ca8c74e231968565029ce220295b7b42794556dccb0a6dbc9ee49452c34b48c3a4b05b6b06ea3b16d7cf4e1e6525338592516aec70a2e151773ab8f2245d43532fe83516a5c91a05752933f292914ddcdfe8cb50170978b513b7cb363b7a27a09d901520dc1ba452a1c647d821920cc83220d5323311937541ad06a4c846433bb8641683cb0e2ac577f42f8c6931bcbf64308c6d5b6c66e26856d703e83155b4cc068e04d2342aa315169c2be1694ae32b88e39024cd22024883a1cc8e9a885a3255b1c2c297b56b734880915a9d5f2421907e67a816a57b4db32f08a460c64d3b0eb83a61e245b30cd8fde2488845003cd3a36c85b200356734228f2240f565b7ff8a2a795512b22a8e164228f2244a563b2fd8c6d2c0c932076907230c8c3a2c08bba0df4a1b3ad92e1256cfee0e646f7043a1610bfcf2231498765c9a37e2f79a0e2cb8c46097961267d895a67e82b61f192e23aa90be1af919267f9a0636d92f24bda15e1bd8b962d48a1a0bf56133ad87de4b8495b61d97268df9a0e0978c462f78f2240a90be31a895e26689a62c1841223d864667f99f26f492f24bea15e3a38b563aa90262c38dda2568e7d01ac6aa239920201a883957dc38e000404700e804607955e70eb83aa21355b70b2879a0c68312560c0b28b5554b0b0836d052c14a079533f4cf9aa63ae9a994cfceb23ad9a9d49ccd6a5ae4adb94096a9209c2be209495b3838e126a545273c889590d9c3662b644172448415109c42684495f5109c4266dc8bf61d595f5109d0761499b764cf90b200092721099b6d49cd2725df87ea44e9b6a3588bda3ab8c422e092ba8579376634533f1499b7649c977e6de8426913452749c977e42f852549cc75e57d51fb3509e9a85f89e62fa8d95437c1be89c50833c8a5328fa4ef73f1a2291cadefe1caa4bd339c7267db4c931c09f89307c24246888e61b7497723c8ce5176c056146a40d0fec2c28e14067019a60643796d1019c5da596a6065b490825a98c1e0fe96da23c8ce65b58eb20198c9259c87ae94d46ff0b287910fec3fa1bf96d50fed0825a98c1e0fe88e6176a6060198e465528fd21af901e3448f0e3a688420cda1091bfc5da596887656043fb176965a98196d20198e4655287de25d96720fe96d63c28eb282d43fb0198976176965a98196d21f78bde30790825a98fd21af901e3aa8d126ae8f0e4ad8e9a13ca07e47f86fa1bf963a7e39f2e23aa17a0fe497798190865b445db98196d230790825a991fa23c96da4218ef65b5a6065b485da55290825a98c1e47e88e659c87c623c96da23a963a222806625d92b63028eaa1af4ef730790825a991fa23c96da98196d2176954a23996721f182b623b95b679388ea58e888a3ec907a3bd92724bd8eaa1c2a48e1d895e61a5a25258445db42096a6019899a17695e642096a6307a3a256da6065b4888a23a88e623c963a59c96da2e2870a4bd91c62f996d5176d0825a98c1e019a6065b485da58e91fa23988f259c96da4218e0e47f92fa27290825a98c1e8e895b6019a5ea6cf51fb42096a60198999176c8ea6d74067560907642096a642f96d642c96da019967230785da8e895b631c96120ae88d24bf819e0c883622fe898a58e819694896c5176d54a17696d647ea6065b48d6297951fb42096a642c96da3eca6065b4806659c87c62f78f2a41d8c1e3df8f264ad88d223384f256d963a4ac83366ba96c5019d582019965a17688765b545db42090be5a9406742096a630788e610486aa480883a01982ca1e48f5226485de963406730790825a988e61aa883a480806601ac7424668991019d0825a9a6060198c9a32c90be3c0406755290825a980663d390be3aa8c1e5b5933e98196d22f78c1e42096a623992020ff86aa20e907601a85da307512f23986aa20e92021778991019ceaa98196d25528bde30790825a988e648083fe1aa883a41d912e56d806642f96d601a85db276961101ae6065b496da3c884e258e806a23591fa38392f64be91e23788f6e) (ReplayFast.packedGroup 6 0x32186ba31b8d911aec2c284c874e301831a8b382161d486ba3e98c6f3298caa6c38c6d1aec2c232186ba301a13244191263998cc250a943e38c8e0e1008d6a7f8512709a8cc65098e3238384024309fed441d44e5148e653e9cfee4308fa613b8f320f08f1143cc4ce77b84dd3d9c44e6a34a170d3834a7b0452b636852a0ed88c263745ab22e88ce167d8de45f98d114ad8da6da98d10bfc8ba3cb859e36d4217437852a16a82160bf91b205a960a8e3826a844875e42f800263c98ea63e96f238288a616142ff05a960a865826a1d58bfa44182fe428a12a49780023d98963358a0ad0bfe38e0bf91061d58bfa05a960a2588f2a3d98a1643c9bc1285cf2a2238a1644951071d58bfa05a979e84490be57d50f32298a172f5826a2368d624ad8f261f284f23f08c1a6ec42ff1d58a36000917e109866605a960a8e3835a2e98bfa8e1819243c826a4c6838e467421716a852a0bf90de55882162858a372578ba61ff4a170858666582816a000961663d8bfa6a58c621098b06477961d199c92228d421705a8a16199800208587a21ee8f666e3944a51190e22fe82c297b831a0c4a4ee24e80e609e8056071877d199d60a84a90be2f98c6a2c196161f087c61d4978a5e988ba26986461998b5a1094a17582816a441a12a42f8be62578b228838bc6585826a580961e54a806622e8c523f08db60ad8b2e3118f264bc92fe472a15e2859015441d60a05a826a00096162f591064389602587a31a3f096db3588f253d9c7b61ee979d2c8cf2e3ca9c0916ac2fe16a800257f875e82345ab0bf90de42fa11257f452b14a90de05a82fe09a85aa67e9ba25158be6903978516ad0de14a816a16a8b223d9922b1d7979d3d9d0de05aa1092c8c26a447945516ac5aa258d11e00045ab05a9a123ca960a09a87ba23692b616a972625891b268649630ad826a3ca87ba23692b613c87ca2f588a61618c1a967a39a3819a0a67c89ea48a45ab13c87ca05a9a1258290e22fe9a1a3188c1a2c69a0914ad0de14a8be677f800114ae4be56542ff43782fe14a85aa2c88d2e4288fc60178f660008f5a109826a193960a2838d62497a0662588689497cfc64974f6700098764388f654c6dbfa4c5c64e3588e123c74b2363e9316085931a2c8961d4c6d8fa4c59126000531742fa11258745ab4c585aa34b800205a9f6d4c5d16616a49fb29a8a6627489f916ac16a702452b48498fa513945214a85aa2499b6a5b1910516ad21263ea2f614ad2120008be65e983826869b6a58742ff437852a4c5931a0bf816a63c838e0e0800216a9b6a58550d342d8bf643442ff5e896da4c6931609a9a1600083820bf5a175b6838e4c64c1b27b8b0a3828c1a8a157a35b693166da98f642fa5c15b6d6da6da95615b6d31a61d838a558800219b90be769561b0968c46584531b4c596f24c6800254a9b6a0e197254c6d31642f952a23d96d94a4c45a8084ed73b592914c5d61a5e8931a4c59596639c9265b157a32f99b6a2c8821661d561b2f9826a58694565e8561b2f980020e1956114ad0de14a98e658658f74418001639cf5a10998e663d8be62fe8b228658002318875278988aa2c18ec163dd8e610996f263d80020e1919f467960963dd11e639d52a1098be60008bfa5828c622c191dd586d0de586816a585561b437852a58697a32f98b2205aa149586c16a5e7519f5c991de8e38b0a5e5452b437919e05a852a7bf960a10988aa09a8e0e161519f437852a000816a44782e678585ab09a82fe684452b109826a383852a16a800222a960a0e3816a16198f116ad0be23e9ea914ac42614a8b064968e0e09a960a31a8b0a42f800222a8586585a38e6fc45873c887ea90b967114ac1921098e0e40a826a58283b605a852a586800242f88fa31a8ae2834a01a230858616a9bba81b9fee358919e83e561b582826a22a91de6ee96163f0a38e6db9bf1477c8aa97c50df1a69ba66399a160ed9bbe47797a209a960a63d838e000961a89ca12a4379b6a0649c0e6fd9b763f089ee2308b0a49458e74779f2d1a6d1de5e8869a7ee459f140859d1a6d1de5e882b66399c063ca87c658698e6701960a2f5826a8e39bf631389ee2599c022cb8d626b5459f0ad869a16751df1d796190cfc8f293f91de1aa92020cfa57d6f8c93206ea599681c28e19058e71d69619367c19236757933aaa585582d13a5e4875e582579344e979268180020e398e545ec1da45e5a0744e9a056f7c25e3205a075e4960a639a162681a12a8e39bee6f7911e6faa1124309be64ac92f28578cde2599be1447d0be844426b831826a41d8c6a421911d831c39e91c8b265855dff8c7956109ac39e09a9dfe83180017b9d0768445dff0e7907677fa1125855dff09aa12a77f9076391a22a0e0a21177fd092685426b41da11209aa322000a4728ad842684a89763f1907677fa2063198ba21cba2264078dba2c381ea38d8d527b9620741d91928c880022f9a12a0e7a4be8e05e170e095613a1e206)) (q (ReplayFast.packedGroup 6 0x6d4d25218f2a09b8cc232d803e15f844e38d80190becc868da401b3848c4e92a94be8039fe277789ee2c285ae2e5a529002d0ba4cd845232194d2201826e330804a32d91062838b0a92a800a6da946214e8e36384a00e83884ea139800219da05e0069ef20809eb20bea0a5002d3f60ac8a12518800a53891174219455002d3f60b9800a42492125364a130ca8a11441d4be321a36a4cd50bb4cd8c865348d628da94bd063c9ae00b89b601291922c790c62ac8aae37f818d267c9062674ce77e28ce61c59f89321cc860ef8bf61d5933540ecfc23ef9519321cc8640e8bf61d5930540ec16a2168eeb1d7934d3afc75e4c34e674d7875e4c44d530ad9ace36d4ceb3f08e0a40e4c870e38bf61d5930d270c38e4f4494726b802e014a39e8dd8eee0a5426f09b94c625189c24e04a3b3f486e1270c38e4f249472fe87564ce46e30cd911509bc26e1b894fe3f489464e091164f283362704947321826d1b8d3ca1b8938209b894652283b6270c3824ff49471b89382251826e0e09e824ff933a23ba1ae0818991251c6e24e08d5253e87c63caa11a53d46e33fb826e35494fa3328ca68e893fe8d894f63c089468fb91d61b8494700b80528e5806a0a946e35408946471426f09b94fe52a88664f2426f09b950284a8ce909bcd5253e8be64e08ebe52282b61f190be39994723ca805233286e200b8c524f28a3a883919253d829a53989c209b4ebf52a8eea2f98ebe4f24eeb4e094aa4f2886653f90be0e0a5c24ff4ebf21994fd399d4aa21793c90fdc4c60fd4d534ce90c28cd944133ae3424ff4c878e8880a4ff4a3b26b8256097a39e53d494754088d2522481330a8bc1101dd663849c550f0c3c2240913a10196311e9cbf225743c3240890a0f0840659143c30f0890241f908628e83c205a890242188110f0c40623e890258987a636d92f64788f2e0f0a6020ef89452c8cb0e31a43c310189020f0952e2f9964128ec3be71c43c31e98db64bd91e23cb83c210189021ec83be58f47b32f28d626bd43c30f0840601943c31018902242964688390762f8895e0f087a623e89022228fc21ec9c2e71c8f2e36d8bd635892f63c991e21eb87c63db9c1e5e497c51ecc7a63f083c210188fa240888a1ec89472408813101963d1ece20e41d9e822c18be24718bd63c88d624bd8f26478910a3db8eaa8dd89ba28c8a3a27b80ce50e96261f18b0e5ee47a723b890210196291aec2a6007a0791a6d07a1f1917518ed07a79945d70a38ce9101c63a23b88fa2408406708886664044078e3863a17588ee240890a22286ba1019ee61a683be44e9c5d1a6c2b62f687a61ec869a71d47b32cb8c523cb95c64bd8b9627b869a71947a725983be71b4407101886670f44073ca87c64248dae2f782b62228fb257188763c992f63578d66358870a101a5aa26384260ff87a61349df60f29c191e9dae29479ae51aed92241f8f2e57192f647883be6468bde1f188da45d990e947991518ec902242863a4479c7918edee623b890218e911e70e463b18e869b430a11118ee38e3f085d623e890218e890a2408e3a23e9c2a71c9c6695b895e42f9dea2f18bf24b589ee717463b2228f222f7a1ca4bd91e21c2a11242f9c2e0ad87c61e390d696a88da6bb8d5e0ff9df671845d71d78902175911e5f145d7240875e23b97ae21996f514dc2f60ec44ef41e9175101e20e8459c590ccc4060cc89021094333101874e10981ba45fa16684c866e13b8c2e0cc8ba62ef894632b8d5214d863913bc1ba45fa16619b862e18f8332485440720486ba1d4874e15f840213ba2be1019fca1d486ba13b874e204857e8af840610088b2233a12a6f0a1ae06f9bfa38e8e127f444071ef87c2101979d13bc75210086ba09a888a24288ee3218b221ef87c21e997a65e0979e3cb8db64bd92fa1c28de213b876e0ab869a269864638385d6064836e5bc8c3a21987b2437469b42e869913bc7521ae888a24288ee3218b221ef87c25e787a65e088121a584ee1a6c69a21996f113bd0ba3b8a36e13b8eea3af89a5321c26a5e29bc20ada48e1c292f657182152c8c90a222875210086ba09a8e665e982b60ef8b22702876a2de92b63214e67222875210086ba09a8f2e36d92f61c2876a0ad8e660ef979d399c75209a8db64bd91e2321d78e58248131ae875209a93620ad87be32194463ca91065098402204888a24288ee1da944e7a7942d204d10650987520ea83a60eb8e6650b88127f14e6744194261d486ba4d887be0ea83a60eb83362138fde39951070ea83a606e890219b862d399e2625134c871d486ba4d887be4308e6619b94261008c85399c7521ae90c24d887be0ea83a6321840250981ba240862d321c3a609a9fd51aec2c284c86ba3218d9678984268e887521d384024419fce39987c26ee51070b0a2ce3e9cbfa0c64e67100826a8929fe62638c6f1929fc11aec2163fb82c21638c061ae8c9a32c8cb632e8f3a39996d24568b423c49e9a3e846bb0b08c06) (ReplayFast.packedGroup 6 0x1a6c5ea25486991e9c7ea1ee93651a6c5ea0cd8f361a0801a3d6a4b22f18be21e987fe849937a536948653294e22228699265c9ee49d92fa2728b0a2b547a70068f5a17aa4b22f88bf22f183363cd868209ba3be849888a26590961e9948e4d9949a1fa91751e9c88a25387a61ee909600b8052012803e45d93860e393a5265cc4e4e3950a524946674294ee5468b2e0ad8e1627b8b964bd96711a0c5ea0068f5a0b086823128bfa2654c4b17a8e8a1a0c5ea0b0801a3d6800a3308ca62fea2b23c68c4a5288cda238947e52da3621ee909652b9e3609586822fe82c28ac8e46318905296682024cb4cdb00294ba32d801a3d682c22fea2b23328f5631294a23188b0633694a6477945a6da932d348d21a4bd8c19336e1964cb4c4b0b08bfa8ac8f5a3328cb684a8be652e8f5652da3628e594ae0958c81179c9ae2db873620e85e62644b7726b802e014829692e8b75265c3b692c47a753891064fa46a31e986a1251d2ae1e9cbbe25447471aa874517ac5ea18bd3f64e5838e39945eb1e9940217a940a2f991c917ac9ae1e994028dda39e3328ca60068f5a3fb8f061cd800a4fb9396312826e17a894650345eb3308cb623c90b218b883a26585ea38d49474248f5a3fba3624d78bde26ba3763aa89b63c88fb24ac92f24bd83e647890063db8dda3588aae2c793f91e9d39625187a650249472d1939600293ee0068f5a09b802e330805232d8be642f89760a69192503881b38b908633647a7006800a4fb826e8fb940e47592b118bd0b28fe401b1e983be006800a18b93ee1e9826e3308cb63488e2e50393964fd93124238e0a3308ca625190b613ae37213a8819251c75e00b80524d78946449940118bcebe456862e4cd515b0ef87a53cdc9b62cea329348c7a63308cb63cd90aa9658d2238d50bb0e193ad3afc3863af503f382908e40f4ebf3af90b9006d216456800a4cb801a4c1838e4c3521745687a60ef9335456c75a1e951270a6825e7d1503b126848e78350333828f2e40c4c8735a90cd1e9d3461e98186206c9ae26d95051e9c00a52c87a6501934626d8b3a8e28cc23298e028dc47a74f687a60e093891e9c00a52c8bfa1e994060b083b63a2a4b11e9d3da0e1880a53443430cda185006c04a00f83fa6a581e5002cc86006800a0d090be84493450d0cc86006951221993d9006c00a0d09ffe201909242187a64f8801a4fa47a7421907620187a600691251e9d086424938e546a12a8be43430028c8609b802e014804a00f87a6456881a2f783424e991ca96f93e226ba3763aa8be24fa8f224ac92f64788c623db8b1e89a434309b800a1e98c86456802e330805232d88664858e2e0d0950a0a6950e42f8e0a0d29f450d0d216219826e00287a6321915a2068bde20189ae2ce8052012803e8e7a37647282723aaa366546903a0d08e0a87687c61fb9492508933b23e82da0de878a264a3a617c81e5485c86600287a6321915a206880684a801a8be515b2f9a3623bac75e019481b4e1935a47288664e347a720687a63ba88664d64eeb2d18cca3218ca61e98fee3c08eae3ef802e014881a0a68bce002826e219915a3ba90b24fa8e0a0bda1d9456ceae3209f4a42c93e91e9c02e2d18052206829a0028c8609b915a1e9938e097934e8daa4aa53b8d622c28b267cd47a700b8b46014881a0a6800a321880609b8cc232d90be0068e2e1e98cdb92a921609793928cf8cd9485df3e7d18d6238294f1456d3e242f8eeb464a4aa4f1a26a2c2a0ea2c9930d206c00a2f98eea00288668de93ea32082562029af20b0939513ac186380401b2b48019063c90a470400b321881a8da881a0028c864c3818e13a90e2216934d336ce0a83e481b321800a09b8cda456881a215885a4f8481b206909e92a8806313802e014804a00f8fc6428a2a201792164f1a26a4d693a227b9de24c6c2b695d5217428909e0e3a33e4d987ba82b51cb26b802e014a39e8dd919f3be8295206c81a4f6515b21690e221593e1336c00a3218cda4f6881a1d79345336ccda00251278449355336ccda09b51070e39391336ccda21593e9336e1423c88e0a4bd92fa4788e8e33688564f14cdb42788da2608b0a33650bb0e29359206c38e4e244eb0e39305002d3360028c8642e881a50794d209ba11241da36a13a8d6652f94862f58b0a5e392c686790ce03582f942ec75e09b8c8653494e2002941e00b8cc232d8ca600f937a8da8d8e38b8d6638294be04680d67ac481b4fd862f4ef875e8bc44eb3308cb66da8e364b044e73ab94c9002d33600282fb1d79379002d33632194d2201800a4fd9456424908653694e2006cfc68a8400b32194d200294861f182b63ca880642e8bde4cd826e3138cc201282fa92a94be27b801a14e81ba139881a7719ad5006c26e4cd8c865348bde42e800a52187c60be94be27ba4aa0ad8c4e006946206e866a139862e0ff84ea206d0767aa44eb1f182b63ca8bde6b5876676f881a77344e722289325388fc24218f25)))) (q (q (q (ReplayFast.packedGroup 6 0x2bd8e06064831e41046bb97886b94fecbfa50e43d7007867e0f590f13b2e2220c2430f0b0830d39ddf1e3b28e754fdcbf6430a22d4fbc2c28e1a38a2a0a5d207953eb0a791261d0511b24891194f4c14607941fb07ea1b92facbea27953cb2fa8bc14f1c60a08653834e0959d4efe1f682253a31caa466324538b0e983aa18c52a700792a54e0c38254c4fd70618ab90b4c42a1e6418f0b4818e2198fd54c7c266096982d499c02249950471d796a93f5c18e0b4931e3f78fd621d9c913f5cfd63f782d284aa37a68d83825f44fd706388760b4cfd642c8e460b496fa0638fde21897013f5d31e64b904606342d3171818e4c78fd63f18fde4e0992a64b993e42ca12a61f93a23d388fe4e287ee0b498aa10698fe22fa20e3c2993a3aba0d54e2d31e4e0992e42c818e3f1a5be4e2993d4e8d3824c7992e42c993e0638fc664987c696f938b64e8eae3c2909282d53830b98fc63f793820a78f0a4e2997626199714e5d0b2844538b218818d4e0e5be063931e411cfde21899653adc26266249871f782623ad9f29063c18e3f189864c7a58a66449873f1818e3f7997a4c799924e0904a23f8906242995e647989e17199ca261819631a958a2c699b5063cc3a411938a06393824c78fc63f793914e2d04639190463f1931e4e2a37a42a9d7609b96ad4e2cfc68de9a814cfcd0a34185e1411d3a241190b263893964e293823f185c696f829e3c2933e1f787aa741533f09683824cf9f294e8d3964e2931e3f183826a053974e0931e3f18fde84a93932179d1d4e2d3823f18fde217981d1c6c71a7dc50473f190464e28e4631a8b26554538b4c78fc63f7938a747a12a4e3c38269a538b21793814e1c38256f53834c78fc672b938284a9a454e0cfc6650936a3f1931e8de9cad4dfc026045536b0e097e54c7d31e4da8fc63f7937b7268856650536b3f7931e4c153670e193632fe8c622c9959d4d7c75e56e535b0e297154d1c38a5c5875e56143572f883554ced8de22498d14c7c86e4c753232fe8c622c995bd4c7cfde3f19313214a50d4c1c87221699294a5cb0e29e929646052eb1d795614b6cfee08547932eb8bb21e4529f2cf8b364a752af2cf8b368ae529f4048f014a6e4c640487494a4d8da63e88d261d52778bb80011d4c4d21158751485ca0e364520f2ec8b9a0c64b3b34f8b39475ceba3ac9bfd45ddb8e3ab9b892cecb3e2ce8d026d84dbb36e8e3545acc262cd98a5458cb9a30f44a71298795456cc9a3278e31077c03e01281dd2b9cbaa2b98c3d339c2ca1e54c933248ce531dcd063c3472b1ca87121c387167c144ff31d84fd20ac82e20a51270908299446c336458511772a9641441c00a4418b0e31a90a2006931d441c00a26c89b63308cb638c8b0e2bc50ff4cd864e4c74f7b2f38f792ddcc422dd50bb421929941ec2ca6d750172f4901533cccf23e54cff423a59d265ccfe26550532f49321103c7221034f3741e92753afe34a0024e6f8d38009399d11a0024dab19ca3f110ecd3a10e4cdb581a55d31fc1fe4b64c4b2f38c7d03bc01e03b4b772f38da92c0cbde4ba4ad741ea35d29dd09e9114a3f22ba2e5265c07243f46270318a3d126cdea918848710c879911ec93a0f0894911bc6268a4446b7e0847a7d44467119846a39b849a1259e3911ac46678b9fbe1279fcd119c466121846a11b9e79121c466797847a8084467119847611c9e69115c486115a5b611984767da4487265848611f848e7f049977d49f4e1269f55115c4561189291206c4ce13480fe362480b575955e1e9c86657b465718686551cbc2da924469b32891691a0d09a22a929d179c65a95c44eb38a8b010becb268ee426f7ff9455002c26e00285e60e183820be93350fcc02e3308cca0128cb632988e648086aa8d8883a3c0874213aa26e27683f113ac6aa8f4a25214c439b0f2920d006ccc232984e9002c5e64ef800a09b801a0e693e1002c00a1a0826e006a34253891164cd468309b801a0e1894e6de930d002c00a3308cb629d88e24288e3617acba21cb400b00285e652890ba09b45e7202826f0068f5a002826e00b8cc20148cb617a868217993ae1e994ba26591ca52b829a1a69192206469b1a0800a179936a4eb899642f8699265c5e6002801a17a86821e994ba4eb936a52d89966f794ad265c00a179826e00685ea1a087a652e93ae4da887651a8bde26ba3763aa899626b800a179a39e8dd87361a0936a17a801a012803e1fa87c61fb94a2520933a5064997382a1dd1e9d3ae4daa12a1a6c38e52845e717a83b609b801a17a86821a68ba60cd8f363d6804a00f8ad61e9a12a23ba18606481e6179934e44e8c6641d8c4a2dd9392265937d312d3ea4f1899738289952ddd35638289966f794e92d2ceae87745e726ba3761798b751e9cad61e993352b5c69a270cba61d547a700686821e985ea0cd8f363128ad62538f5a43189ae00b8cca0148ca6883829a2708f022d249c32709385312c5ea3f786e12b5d0964229519) (ReplayFast.packedGroup 6 0x37981f31ff8ba607c4de7793913a5d19aa26a29a9e695a6024ad91e213c8d223cda5666a444132c080a60ed841252a4b030c78eea2c04d8f44b94252c0d13a0ef80a68fb8d8e5c499c266f99c66678bde3588f223798f364bd91e22c090d63db993a6558eaa01a4de73818e0a8eb99ad363c35a0ef8ae60c8913a029a3ee4bb8d8e0e0985e5fe98626108d620ae88d231c8fb23c992fe1f0819e5e680660da83620618b269524d8f029838261788765f7841310481f31d58065029c0a607c8bfa3918be68de8c624309d3a44e9d3e2c18b0e74d9d263148fb23c89d2e358947107cc31e029981665c9d3a36381f27334d8f44e9d260ef9d363588f2a43592b613c806684490b274f91fe7c78de670d41f374e913a74983be74d8d622f78382699a12a23e9d3e3c881f270d8e0e3cd92f64788f7e6ed87ee36341f30e081f26995427239942552dc8fa26454af8b78d2152ad4b668f52c706e82f9200cb0a8f5444f23e8d3a20040a711380a62064ae785d9859206c866085444f02998ed0c7d11e01941f36da8065029ceea02990b246483be07c844e616a4260c7444f02990b246483be07ca11290989a60479b460c7836a52a9e850c7db0a3659b3a82b41f350a80a707c831e0ef844e67198627409d9a2f787c63ca913a2b99d86763a6023588c4e2c289ee1fc92c64c69b4e86783ca28c80a676c444f07c831e0ef913a201844e206974661698424bb8d62019a47e061867a2c99b0a264822e08983ca31f8949206d4ba0e09a566a694ae6a2444f07c831e0ef913a3f08806531985a6f297fa61092ee36d88ba35892f63c991e26c28f6e0f286723aaa2421d293ea2648ca232ca236240844e20654c744e8fc2019818619ea3368e38b26264822622283c20649b4a38394c653287c6463a02a39ca09d532dcf66dc9cf9531dd826dc9d8952ed9be655999e52bcd6246354ab1ef9cfd0c7c06619e83be26488fa22281862c9911e08981920c794aa0e0886661754ab2199a9d0c7d71262594ba0ac832a0c7467f35987ee2ad41f307c867e019911e52a467f7209cc25f78db63cb92f6478913a0ef9cb69809cbd07cc06684490be0a7806652b867a52c81862018f0a19f8b2644e822e08980aa07c54bb671a3ea66f41f3264872a23d819a07c8ab152dd89621d9a9d52cd0c226954af201993a5f7867e84354ab217886267054a730c8ab1526c8662159d6d379ce063828de674b54930658f15523c3b669e548b0479e85385ce163cd548737b850e15c548307680094decaa615e50db0e09a79305cc164de48032fe9a02200807a8e5435f382835e436547f04094392b9c382019a38e6a847f32c287ee1fc8ae526ac9aa6d444631189e2d1e0c7821e19afd51ccd2238289ee960537b3048a6d4b5ce3a80a525323581964944c8729b8c124b54ae72f680d632149976ab838261b479f1e79d923849c791e7ce0e71a472f23b899119fc59630d88fa0b69b6a8e3800a1d58b262e8879e45281822ac808208b867e1cb430f2fe830d052c0c22ea8c3e2b98149029c0a6265531f8e78aa649e51d74c1947145dd1d645d531321b93114c1d3064de4eb74c78eb65c154737249cae219992d51ac22a01d82251c1df227df870681c54673a48f55518e2da8b38219516cfd2212545326c89b62bc8009513c02a013829a87043070c1a5da8d6425b099825a605544b0718dc5349cbee3495447924879a090915d3a1c7be8984d273498e86178471b09797d11bcc02288646ef1bb871a7c646ef1bb86f27c054434219945495cc9a4954d8f0da8991343cd0e3634e273898f4a95e507b23f907917ac5ea319543f0c482be8f0542710482ca48086aa6f3541f3d382da1e692c211b8379506c28e0c2540301ba2d126acd626d0436b0da865e19e867250689aa2fe943a0b09af23918c62263a59a502941e01149ab84a864626a888a26394020ef99e9500d19231a8b0650995f126ae12a266907643090be67a95ee50fa41257294025de96ee76892f285789aa5db9e8244e8b065da8f5d50fd5f25728fb22f795d238387c62338f2682288a23fe8e39506c3b697090be202540f21995d5502d6c62fe803e00b800a50e941a318436b502867a19c940e50a849616084968e582562f9836a67a95ee50bc06632095f150ac8fe96254275728b5a577540f197867a19c95ca574940e56482ba8fb90b2575913a31a95de2c38a12578540f19c867a564865e57288ca19196a657c91fe3cb92f6478913a0ef95de67aa6022d695262c1a515502c67219e940a263940e3918495508cc3a860540f502898e391940d507c07a02a941b2c58115503d40e502890a23e88ee19e86725a995d657c95d20bf9525503c672503454b32c8549502c672502940f19e95cd502c99a19e867242f955e21d95ed501cfd2868472f86682da0de872e79291bd125c49654954035d6975e2339779125d5920e0955d120c48212284967da448380884827e053ff3188c6a2fd90c5410caf2)) (q (ReplayFast.packedGroup 6 0x421858512ec4ba29647b342487b1455c7c6455551b0e9a2bd4d3c26258440c325980c238d46e344e9541030c87203089664d341cf56f838255440c388383ba3d6894e1b883ba3d6894e8839e822f8a5222c990c603081cd26acd6626a484f44ea5226bf41cf3f783360ed81ce25489220dda1e60b593d221341cf0ed81cd543c7ba1fa97314b7cf524b74deb3f8a4d5322c7ba1f49a31277c7ba1f49649210d41234840c332289220cd8fde2cd80c234c81ce45845d70b085d51b8ce8a43140c32cd83363f78c3e29f8a8224895e61b88be203a923e0158d72030a18e88c86b73bf89dd073c91a0cd8fde1b895e62469a960cd8be22cd8fde2108c3e03a8a8248f81ce0a086b646a48438798fde247884104dd33e36240eb0a4a099027cb3646489ce0278b1e45c813603a487b09f9b6520dcdea21e466b24c866a20d549b1939645523d0b68834fb71418fb54eece12951535f173a579378d0b63785163978a12d338cd323f9a16a1b48ce13b7dc3e3849d31094c05609f8251378c3363f48edd174cdee8d543bb17493ba0ee838e42390763919869370c38e37045d321a838e0ee85d2597896b1d797e1174c3ba174896a215969125ac75e0e383ba52345d30e1838e25a83ba5789162549935e5438bfa3188b063f48e9e0cd83fa0b0830e064963e526967638391fe4be8de23a385d239f84e2376884a8c2a139458cfd2553974a546a38e0eda1960cd97c261497fe6118e0e47f8b0a27b92fa1d589ca9449161578d5e20ee93ba57dc94e953550f222815e54355e30e383ba4ee954e574c94e51c55276a5935d546d54e45f97491fec2c21fe81d30b081d10c3cb4e0fe833606ba3020c3543b06b830f0b0858e8e3800a0c3496b0ee93ba0e3986a1d796e1074d4aa0f2943a0748dfe039a1ba4f485750c3c96a01582860c355131aa85ba1e2a41a1e4851601ba26d543c8aa22b9a29542c2860f7873d0eec16a0ee5507770a4567ef46ff3cf86fd540c60613354ff0b180da0c647fb03987f90eec3ba1d68e3553ee52258d54ef0e395390eec87253b875a4ee83ba21a96610eed6e6423894e0ee934f0e195bd3e1c3ca8948f861cf534b2c392490eecb4e4d3934a5b984166a583fa0b083ba59e9642064828638391fe07492fa5b389ca44e93fe5af94f72c1924553cc65a90e41d7075a561032cbc201b80c9388c3ca1418e2153bc8721d68ee92afc5762af8aba2c7819953ac336246a14d481d20643354e72c9a539538c8aa22997a9532c51a0b286aa2d38796015a2d21448d5a20488494eed3ba43893ba171838621c94ca3a29aa5336cbfa33654cb215887275054c737ea29552ec8720854fb73eda40152ac2865b5549b193963d524cb463fb8eba8fd53bb171838e4ee948f21598194eec5c60e393ba0e19749509cb0a52453bb270954d4a6cb0e4604c8b0b68c89436c93213aa19a002944913ac93213a81da2ef8379435ca9230f4cbf32c8cbd173ce2a00285cd419ce1a07a4f4b8748cf10dbcc2e0db4eeb0e3955138dc85621c9695370c3865484cbf32f8e352e1c3ce03d90f12ccc85621c981d074db5a07480552b9cb9a34c40df0f2975604080de93b827a05c93b9271c4022e1878d07ccf2233f40d33ba8ae603490d607c985a42787ba3ca83865d18b325ef89c661891fe50992f5271c9c621598152ccd85a0e197461ee90666188b32605917e01949c70cd90a224889c684f8ba22eb8f4a88b8dc1435c0d22b981f25fe985a0e197464599862019a1968e39b6a610984e5ef8cf72c291dd2cce1424bd91e23c8909e43541f30e380d307c80a62cc982e2b9806675a9ce60ad8fee0344c3b4288c69034c38269ea1968e39d4a8449d5a42880d275c4b330299d6a60b8ae62cc908675c91664364b3330e80a64a6982d034cf223148bde3588b0a27b8d22478910a2e588da3db90ce28c8b321f780d233d4c3b0299d6a60b8bde2b99d160e0806669ea38e6daa1967569c4a7528d622c2916675c8d228b88ab52b9cae630e88726175473431a111509d1e2435c8da44e984130ec38e2b9c0a675a982e2f78ae673987c675b8c3a5099d724318fb251c9c4a2338f2635890d551cc0a673980660e09a7a51c917e74554734638d628459d49509c0a675a8ae630e9425270c9c225454270299ce660b83820199a7a8e39d5a4b19c4a38492d244e9d494b4cc4e3ca87c63588b0a23689ee4ad931a1f2a1ed4b1c9324b14ae70298c3a2b9529b0e0948d435d1927524c3b30e909e4269d9530edd6a4249d6d2b9d2d24a683b62b98c3a0ed895a43552d34a680a6019948e5159d694a6c0a64a698160e39d153c7cd623c74c3b0e3985d2bbc92e0b68f4e2c792d24b0837a30b8c3a2bb805e3168bc14a6c0a652650d70e397453b0cd663b04f7f4a68569336c3ca3364de73ec88d62c0cbde1fba45d268d0b223c89a1104c086449431f30c8c3621040a702981f341da279029ceea0c78b0202984120ef81f26a644132c080a68fb8412) (ReplayFast.packedGroup 6 0x969a0b1422c076505505f0e095b940bc38269f44873d484853f9c82a15c4f6b3cb91fe1409341027c09e09f80a13bac2ca2fe898a239a5913a0c8d63b04e377a08b265944dc31d7983133dcbde3598ab5322cd22358a4e9321d5da035969d31ece0e3829c45306d3ce7444c1738292d12e1d2f61c28f69007c01e2e14bdb14193d12dccf225864b5b21796952cccb0a297cbda3cb8e0a27b8c8528ec64a96e4a1b239899127ec65e97e49c71f089c5260cf22382898227b8c15260cf223148d6234889ee41748733588c49210c7da210486b2409aea076a1e9215c7ae21042d33d482d11abcf2a0ad86ad1c7c42a8f146e30f28c891abc89e1d845e73aa8eae96180d10eecf227688b721e3438f35b8f250e1c7e63c941d309e86ae46a402300889f9030c386030414b4569295030c38e1d780c205281d221595a5030c38e1d783ba21a814a074838e4d88bfa3188b061b880c21f987ba564a3d256840c352e83ba05281d20e388722fe8c622c1886a4d886e2030959237f85e5030c14a0ee88720e38bfa3188b0647e80c20348c462f38f224228652359902e0d28dda4ec92e11b8d59a22a864e2d6913a56b438f05281d21b8838e21597351b8c6e20ee91fa03080d22f3814a0748f22422887221a88060e3a1965cfa1921c788da3db8b322608eaa5caa13a33f8e0e376a4751c7e1965cf8f224ad91e213c8d2233f97425ca8b1a3188b9e46246e30528dc2074c6e21d781d21c7885644e96851c7c1d203091fa1b880d20ee8b2e2fe8c622c191de358871e28687ba215932e4ca98e659a4a1b0ee86e22fe81d23c8908a23692b647884f2348a14294896891c7cb062fe8f22314962a85092f641789ee53e46bb2498d3a3a041d31b88bfa31883fa1c7913a0cd88723f480c221a86e20b083b60fe9a960ee8bfa057888a28686ba8c08c622c196323b081d257746bb5958ffa1ae4a1b3188b063c8908a47796261ee88da4788d2253e41d32d388726a583fa28e8bfa07446bb1ae8c791b8ca1a0e38a5e1b8a196215980d297c38e28680c247e80d20ee8bce21c886a0ed86e2865a38e45f97da5fc983e5ed87ba44a94ba4db9769286c3ba3c8908a286a38e0e38c1a2979b6a33d88da1ee898227597f533dd2b647884f2348a1426044a5f0ee8a1a0e38c1a8e3885629749d72c289d5306e38e3c8908a45f83b65388c1a23687ba26097aa5fd8b0a2d64c1b3c892b647884f23488cfe5ee4a5f6048cf65eb4a1b0ee8872286838e297885654e4a5f3a795361ee8a5d275cd62306414b052875e275430f3f4830d275c14a21c91b22758856052887246c8e360e3982138dc3ba42783ba052917e8e3a1961d58ba68e181920e397ca6129316615414b21c814a38d90e221594ed3a0e59a52096c538dc14a2159699322d3ea91a414b21c8e36438814a38d9a96570414b0528e365268e8a1939599052c8723f4886a0ee91fa2538e362fe90e259995c24d593522d38e9e0b083360fe8c8a0528e82074c1d252e4e83591868e57ca2da359840276d9fc22f0869a7914e370e3887237086665554d872c993fd2ccc7e65cb950e5c8a3d25cd4a1b0e3886a54c487321c8a1a47e902a57d487321c91fa286902a5744a1b2cc875e2868e352ccca1a0e38b3121cc8723ba4a1b0e18d8621c8a1a6a59321286c86a21c8d8628683b66ab81626914a1b361887221a894e2868e8a4c84a1b5b99aae5459cc62869281361c38621c838e61b9552270974d322d67e6979c8e52583fa286cb4e50e49fb2a098a5277cd862c79b7e27e49d70e39751210cc460998a19030c386322886a21080c227583ba42288de2f8894e1d78e825939326567a1424bd9e8244e8b06595941247789de6399621322c38603089d6237886a32290e26924c8b21a80c227588de2f88e464289e8251d947a6c39665210c9d63f980c223793660e183ba32287d22758fe642788413a0cbe226b800a39985e2404a22d306ce0a3a092861f284f23064c8b2758c8a0308fe60e1922245c4c8b0e183ba4278fe603089d62378c8a47288437a08b062f8875e44ea52221051cb0308be223889d63f991731d795c13f9c0c23f489d62f88b360579a960fe9e820d98b264fb49f71938cfe383a4f5275c38e27548374448835275c0c22758efa0ee89f67a08b062f885e226e85ee1d5a52255095462f58d6227ba4ea34849f7030924e2599555275c0c24728be22cd8fe64648b1e27580a217b89ce45c92664a992ca3b490122aba1c60158a7e08e89f5210d5ae21095b13f9cfe62f887563704fe70ee89663f987d21fa95313f9d1fa0ee80c2259838e550909e3588a5e55590a2497a0ad297d09e3c888da4ad91e213c8d228508cfe551953a45e952d27dccd627d9e9a29749df277a5012bed4522be45233f985214c1d3124c152af24b941d13bcbce13b45eb42885e94a7cd124a74d0734192ad1ccc7326ac50173119015549c0a666251fb3d683b936ccc0236c4a5b32691f9147c9be1474587))) (ReplayFast.packedGroup 4 0x526c0c256154978c19c4d520d6ba035954d507d9a2035971545ac0c208598f2256987507dc1f66c7505b416941d364da5a41f9a5d00cc03276a4a5b2958082364916a8918a5951ec3825dd54773449f79514ce928f6543b27381ed507cc3e20a814e4694dd74188dd62a753d33f1a1814f3d62e030956547cc0ae47c53cb01fa4093adceb65f5420b08280768f746d789086d54c8d32254b41fb02f81f94eccc9a3c353672cd93c93b3d8ca6478402657413f3b3813d4d8d6aa42496ad422d6b241f96ad20bd08a137416f3a5882e37341670b78795001c166001816d003e2020034f930188f91080c0aa08081154d5c1ba24c9ea916dc5b666553534d4a3b665f88a66525353659999622e994d4d0d34222488aa65f5343641889a648532f559864e55d4dbf36f8e0a38399114cad456663532751597154c8d63203595c94c5d5aa58b81965a8531363184ee63252cb55f819655952a795a971536fd92238499b9056cdbe374815a14e52976638eae5494c87321953d47ed55a55d838a54751df5638e0e55945c337485c1472e3762a89e81373cdce3fa51ab5159739462cbe29485173030966d44ac296)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,70268941),(2,105667),(3,13706939178176551),(4,157513921144741622433232223254),(6,66160273),(7,3284824958666351237),(8,14596498856075),(12,13764334261897),(17,14179608895631),(25,55648340),(26,16793505459893),(34,16860475116173),(36,4548261677395169445),(39,4566453580198397081),(40,55939732),(41,55673428),(46,16934037429895),(48,33309),(50,4439156312191880854),(52,33341614109),(55,1792600950456353108625),(58,29046958725),(59,4185544539330650247),(65,13838564274833),(77,8741766842919624),(79,17625670870741),(80,3897948924718953110),(82,4584082532642689198),(86,8812407772765355),(89,2272450765371596149892),(91,8954181571673771),(92,3500891359399975558),(99,66975412),(106,3735817411837107844),(114,3735817413582200452),(115,8877339882616861),(116,12599999410835),(117,54353543),(119,13423693340815),(120,7258857692535430),(124,26267917517359),(125,14179603651209),(126,7260167395417741),(128,7367300248048260),(130,7049060357577353),(133,88188),(148,1007656607299790594182276),(150,3825607230377703957),(154,88193),(155,13214712918559),(167,28501422229),(168,3284824958128168584),(170,27025822361),(179,41756302),(180,15899748553366),(184,12528190827145),(186,4582425770742852750),(188,9017388024492057),(190,25543123598),(191,4512334934207001),(193,4438520929086411396),(195,8914521015792273),(199,27296102066),(204,6802426153476663),(207,8985302888442540),(208,25953123982),(212,41759380),(213,8883536733235348),(215,2310318582052708383),(217,4511002735713009295),(218,25950509608),(219,28361698446),(225,605636480077080977243177),(227,605636480075979451559977),(228,23381421615641),(229,16791486146613),(230,2328765536669319647892),(236,4477021452532756),(238,1182883712692788157993),(240,25954172462),(245,1783395803992955359365),(246,1968079840619871425186),(250,15970754450073),(252,2328764198358318148249),(253,31320001161),(254,25140474510),(257,4582918419585228352),(258,26267918565943),(259,39220169237),(260,14592593963661),(261,17136296487583),(265,45701166),(267,1163550204336611122025092),(270,1144975072032787807147140),(275,13357530562201),(277,15966584522793),(280,2995182450250107400),(281,15966584508457),(282,4185192337487710217),(283,32122162831),(286,8949980942916654),(288,8174890991505929),(289,15899748556438),(293,11566118412328),(294,612861466854520491859068054),(297,4437993029292608150),(299,1163393298678892761524872),(301,16042292241063),(302,16039733436553),(313,3825926647516031552),(314,34279874207),(315,4477021452532792),(317,31855302285),(319,20491975284234),(320,196407),(327,2309344500429298928772),(328,16386972546735),(329,6777926182828798005),(330,3104080840179346460),(331,4259643996797228708),(333,2292234983696790041),(338,34155126446),(347,4257989643979802764),(353,2292093488684366873),(354,4546396628218564637),(359,6062657872878620),(361,33460398227),(362,3104080840179346972),(364,34274628767),(365,8951012521705500),(367,4293417964945825288),(368,8282783541188250),(371,8988677133917858),(372,2189296055287284832394),(373,28635905689),(374,1182384384219665763208324),(377,4473949732588546589),(378,66976494),(381,16447755603590),(387,17548613348012),(391,7261128526208650),(392,16449638322343),(393,16934037442183),(395,26222869534),(398,2292234984099442741),(400,33476143764),(405,32126883471),(409,34291938975),(410,1206199545396419499736721),(415,1182883712692383404569),(416,26267918565935),(422,33349817000),(424,34288006815),(427,2861427364484499398169),(429,60140213),(430,24607800985),(437,8601641915344548),(440,4402984784685772932),(443,3429009824908079669),(444,28501420683),(445,27022144150),(447,17136699139225),(449,3429009824908079157),(454,1718795144460206357013),(455,4167777257675641480),(458,32792193077),(459,25953132703),(460,17350658451109),(462,19661703626254),(465,2328765853329476381332),(468,15966586096804),(473,2310107472457124889),(480,3898512979292679847),(483,13238136261865001),(484,28369841842),(487,8954175513229423),(489,8878025981317149),(492,13237930111314505),(508,2310108437757055513),(510,42107054560885078618775073956051358340),(512,6633810580965727817),(514,17342316748840),(516,17281662946454),(518,45119005),(521,4510436548685929092),(522,14458252261035),(523,2143431396337335214221),(524,14458251208363),(525,1196994927547296446241442),(528,2310108438557119005),(531,16934037442198),(533,2310108438557649437),(538,16383069216415),(540,1182775522676794757652),(542,14662395310739),(545,32805062809),(549,8949636802314815),(552,13766481736297),(581,6414017338044956),(586,17557083483823),(593,34426680991),(598,16808968735),(600,9023159384969784),(602,8738113276897304),(605,34291942075),(608,1995009075275844591177),(609,8595173534886425),(610,25953132205),(613,4584534561286322205),(615,17626462248621),(616,34276210352),(618,4548367915143983721),(623,49903267),(624,34274623121),(625,3473576861318355115561),(629,4512343262007856),(630,12875151531693),(631,1144974856106569301042314),(636,2143558378454864438410),(637,2291984841710523406),(638,25949985439),(644,2784589848002070),(645,15962819579933),(646,25953136304),(647,8949633556180527),(653,34007774879),(654,5444222898795205134),(655,6768205724679711),(656,15833180768905),(662,2153160299357043759241),(663,1182883747329690856985),(669,25854794039849),(673,34013014676),(685,1182883713795790499887),(687,8318107499451532),(692,34291942047),(693,2292234987869616190),(694,4474338760934326329),(695,4439965969909390998),(696,17486880005263),(697,33611423386),(698,7444104398663094806),(699,34280402591),(702,4294759441364491396),(703,31998451342),(704,2310319824501756441),(708,34011437713),(712,131279),(716,2310319818867502617),(718,16455825729186),(722,2292234987059063352),(723,25146241683),(725,11971292036370964),(726,8879262948944413),(732,2310319750948076057),(733,2310249386641492024),(735,6904026559680655416),(736,13238136269230136),(737,6903986900071895574),(738,10915477798539807),(739,11759150178250254),(758,3717557481992429190),(761,66421401),(762,8776605868591748),(771,14588969297037),(773,2310319750148025881),(774,4582918421191884858),(775,8527906587371157),(776,295536007888346133676176406),(782,66976464),(786,1182775522678407211540),(795,4185544325091578406),(797,8742593091709108),(798,7261198177066560),(799,3446919290945871497),(800,8744182524436),(801,3609646666648420361),(802,1173551092633128176708),(804,32795871285),(805,2338024973926263515810),(815,32677665966),(822,6380351801078417),(824,603123753764859777477325974),(825,16929599868057),(826,13449243297348667),(828,25030561125925),(829,1182883710699115926041),(831,26267916730927),(833,17694792733395),(835,17073763340453),(838,469947991542374593680974980),(840,28879257640521),(841,14661452909209),(846,49901219),(852,605635974511324186832409),(864,4494115958587740834),(865,34157461649),(867,13288005790361),(868,4584536211359820830),(871,25146768911),(873,4403020863482958982),(874,1097437181592323515031684),(876,8671395410424470),(878,16455824940206),(879,17482441612828),(880,8738937910624280),(881,6838846670838916),(883,8954181570884779),(884,27295046827),(885,1211282291473783519270050),(888,17419503761055),(889,1182883855696002301465),(890,16727470337717),(901,13449174320455215),(902,4602202692574348450),(903,5588619149530911263),(904,6591939339440780),(905,34286171823),(909,14663065567284),(911,8988741414250158),(915,8388188859035697),(921,121027),(923,66684561),(925,1182883855498317189200),(928,4476741061726751),(929,3428585057336185369),(935,17411174394527),(941,3825820273374933013),(943,34142510222),(944,4476741065661993),(946,3500750622851933322),(947,4546043959879683612),(949,34020880053),(951,4582918007268367930),(953,65391317),(954,6803458963888793),(957,9024756743525032),(965,11757088458169870),(967,2310107888001245198),(969,1182883750150548782136),(973,26267918594670),(978,20151478277669),(984,2310249455769659924),(985,1173271872615524254158982),(986,2310315211166077471),(988,13766475698716),(990,6777820216998013496),(991,1215939407795612054800532),(992,2309507622560095775),(993,3139213373390248259669),(996,18422600841229),(999,2365749661964582356130),(1001,40184968),(1003,30657317508),(1005,1126048027819177154534056),(1006,27023200913),(1013,16245766838929),(1014,17556546639550),(1017,2180505944778445249164),(1022,106185),(1029,23376048437785),(1035,4474337103592831513),(1036,13449243308629559),(1038,3176313734648058376),(1039,13449173369913918),(1040,257992979207228885844251915286),(1041,17068240203840),(1044,23380213643801),(1046,4602095143099391147),(1047,8736601314179609),(1049,617697189192352748854124687),(1050,9024754719489166),(1054,17549418646681),(1056,1182883714622579308063),(1058,8954173626319424),(1067,4187445390393037476),(1070,26267917808207),(1076,34022452917),(1077,17208109773965),(1078,17546997218948),(1079,66148476),(1081,64828040),(1083,16312200418959),(1084,3284824958128164998),(1085,8883523541024284),(1087,13426113454129),(1089,51207214),(1093,4546888381588585999),(1094,34274632863),(1095,66421393),(1097,14592593963652),(1098,4510297532808637060),(1099,13288005790383),(1105,14940098106510),(1106,6838846670840452),(1108,1118157804029904973844),(1109,2256064280956516889),(1110,34154072750),(1111,64828052),(1112,7261060746520208),(1114,33331166273),(1116,13218604936221),(1117,8740317011442293),(1118,27832180383),(1121,8142461598002838),(1122,109263),(1123,2310319753499799065),(1125,28628559496),(1127,4566277651749479556),(1130,1773739064046708359192),(1131,6803458964674719),(1132,66976401),(1137,26267918594622),(1138,64084693),(1140,162573),(1141,17343126792244),(1143,17478138781212),(1145,27836097159),(1147,11979107934351),(1148,16934037426823),(1150,13215385853980),(1151,26268053302831),(1153,6903179861900956168),(1154,67215049),(1155,55390856),(1156,34291936943),(1157,16042568011849),(1162,17065553752088),(1163,109137),(1164,13449243308358715),(1165,6556823548657215),(1166,5588936221332890646),(1167,6836922120737924),(1168,1182576869236331274254),(1172,1182883747329690066463),(1173,17350658477780),(1175,9024756743525064),(1177,24199113355),(1180,8739487532241449),(1181,13217266415641),(1184,4582425151189889678),(1186,32935873173),(1188,8949360582229532),(1189,4475043128181817372),(1190,61972108),(1191,17694255864531),(1193,8739488602011672),(1194,7049264363806857),(1195,34273579167),(1200,34288004767),(1201,34271477393),(1202,7259957174745103),(1203,2292093903012917303),(1204,2310107888001248793),(1205,4582917320069378096),(1206,129708),(1207,15902835551367),(1208,1182775522676794748948),(1209,17626477223095),(1210,45167132),(1211,14595412521561),(1216,8316797936027788),(1217,33871718465),(1220,1192326780841504918229020),(1221,3717733470827479055),(1222,1182775028582410907161),(1223,34415650957),(1224,3609013347950812169),(1225,2290860387659874580504),(1226,4474336211313376796),(1227,13217531191836),(1230,6556273499995676),(1231,31332872405),(1232,8949635704192540),(1233,17058553413148),(1234,62496454),(1235,2310108439505037849),(1236,8950049662336540),(1237,17626457521809),(1238,8736185761676828),(1239,4602343636215881378),(1240,8883530004234816),(1241,17144223206550),(1242,4545972073382559261),(1243,17410366460561),(1245,34426156717),(1246,8317900670720676),(1247,7048439057683078),(1248,6344065092184093),(1249,8877338803583513),(1250,16380783058595),(1251,4546183591933524505),(1252,4546396622312991261),(1253,66945681),(1256,8601641914812469),(1257,3824198903642761244),(1260,8742593091184820),(1262,6633809408564682799),(1263,1755725441179191901240),(1265,3176703176267339912),(1266,16860475116169),(1267,25815490606),(1268,34426714797),(1274,8599577370372740),(1275,1196754758810522449949328),(1277,65380033),(1278,41759368),(1279,34157469888),(1280,3898510775968148617),(1281,34021144237),(1282,6696597354001040),(1283,6555857440755741),(1284,3886938240677518021176),(1285,2143431396337335214212),(1286,28635902600),(1287,4474618166246651913),(1288,34426149531),(1289,22962927590943),(1290,66945719),(1291,2346561470732047765524),(1293,17556534015599),(1294,17073763363525),(1295,3897666902537876116),(1296,8949217362208796),(1297,1755797816258837688982),(1298,3501490389229839492),(1299,28501690008),(1300,8883537412712613),(1301,13213634720287),(1302,17411173078170),(1304,3284824957994738316),(1305,8953906156915894),(1306,14317311564933),(1308,17488635068561),(1309,34425133797),(1310,4545549860914347549),(1311,14866131530385),(1312,4474618169488593417),(1313,16172745317004),(1314,2364792042575951327240),(1315,66450133),(1316,2290644072760118110740),(1317,2347211329389639818816),(1318,33323806785),(1321,33743276172),(1322,7612285319457925),(1323,1173551656132973203976),(1324,65372848),(1325,25952084127),(1329,8530935482505890),(1330,40943980072022715955696786556647181444),(1337,31726852753),(1338,17205013863071),(1340,6380420520825484),(1341,11765957433004558),(1343,29031211655),(1344,3446954613702740104),(1345,1995533184918597165094),(1346,12462161474181),(1348,586198552067405525063913622),(1350,6697561039654559),(1353,28476211228),(1362,21381067406),(1376,7048441743351945),(1389,2272847681100047266448),(1410,88136),(1422,67236560),(1430,1921998196476869644842),(1443,14592727393417),(1453,32927468181),(1457,13357122403993),(1462,1182883750148397366328),(1503,66429121),(1507,13238136257932841),(1523,6415945658827321),(1577,7473407698475140),(1593,6838367380127385),(1658,33330098216),(1665,33476143769),(1667,27836123276),(1671,12112909062693),(1701,25144671897),(1710,14818745019035174),(1711,3898158517912150148),(1712,4584540965113787572),(1713,17350658477748),(1716,1182883853432964804127),(1718,1182775522678407211588),(1719,6633809683578380335),(1724,40184980),(1726,7049266503930420),(1734,3609435556244918330),(1740,13215385854016),(1743,67215513),(1749,6837678436326022),(1754,24607800977),(1761,8175373657133732),(1766,6777926182836940856),(1771,28641162419),(1777,26268053304879),(1780,13449243307570735),(1781,34426180325),(1782,28628561029),(1783,4477021452515865),(1784,17546996429457),(1796,3500820990655270020),(1823,3465180459479367737),(1858,8954172278895223),(1918,6777926045398510136),(1930,8174891275718697),(1932,2310319755110411801),(1933,2310249386641485844),(1937,8953906156130998),(1941,8668230683808409),(1947,17479212528247),(1949,4584395751702164532),(1957,4582000871090710552),(1958,16042699105430),(1960,8742591614003380),(1963,150285),(1967,2310249382204698132),(1977,74369),(1989,12254117392437),(2013,16379169266741),(2039,2198591129836156902953),(2047,78465),(2057,8390126317131832),(2077,8176061522465416),(2079,10915890115400217),(2084,33065617046),(2088,16248989638712),(2098,28368792755),(2116,131217),(2117,67211921),(2119,17488607773305),(2120,3356882552702967436),(2122,66945695),(2125,17479206497820),(2128,26267917517371),(2132,17411172293279),(2133,9023162071175197),(2142,13081846046381),(2143,2183901133802596893),(2150,49888915),(2152,34022746285),(2153,17075375286452),(2154,6451201851085448),(2155,25550470798),(2156,33750622404),(2158,7259957204163206),(2159,3500750621911618697),(2161,29046938245),(2165,3898511326529268870),(2166,1182883750152165175352),(2168,16796187963538),(2172,16454885153966),(2173,16448428265639),(2174,8742179559805102),(2175,4548369020710110872),(2178,55939701),(2179,131285),(2183,8562883726761128),(2189,28494080647),(2190,28494080651),(2191,16655125669525),(2192,8601641915345572),(2195,17073763371081),(2196,16791892482729),(2197,8174203805159465),(2198,8174198012534313),(2199,6415121025102389),(2200,3428585057472503337),(2201,4473915582632194615),(2202,13770099577372),(2205,31328406153),(2207,16860746704530),(2208,25952083601),(2210,6768202503454263),(2211,8174885207301673),(2214,3500680253165605508),(2215,7259959083209865),(2217,2346201817042747686455),(2218,13237654558633497),(2219,586198478063903916389377156),(2221,34291942063),(2224,20075361880580),(2225,25953917585),(2226,25953917609),(2227,12530342776457),(2229,4620675443810980007),(2230,12530342776463),(2234,8950045084254239),(2235,11840973453337),(2239,16036111405223),(2243,14179607584389),(2244,50684033),(2245,29031207047),(2249,31184736931),(2251,34426181819),(2252,4259643996797229732),(2253,34410420881),(2254,26212376607),(2257,34410428087),(2260,4295746327951757392),(2261,2161625939176720504970),(2269,64072388),(2270,66945689),(2271,66431681),(2274,17414266386079),(2275,54345361),(2276,4548369845209876628),(2277,48050836),(2279,55937172),(2280,25953123993),(2281,25953915537),(2282,8742591207155380),(2283,122063),(2284,24607800974),(2286,27967176334),(2287,25144671894),(2288,6556824489765010),(2290,8950049109503552),(2291,6777925770114269721),(2296,17626476151483),(2297,8175374328224425),(2299,66945723),(2303,17350658479828),(2304,4294124750164023974),(2305,34426714860),(2308,8949360035687976),(2309,17350658479796),(2311,4476204769075349640),(2312,25952083629),(2313,34410420905),(2314,8316799010820748),(2316,4258131137920064164),(2317,34291964097),(2319,34291942061),(2320,23667754636),(2322,25924455919151),(2323,11840188857885),(2324,8175850111397919),(2325,7614279934628007),(2326,4584540758821137588),(2327,1182883750148394479657),(2329,16655125145237),(2330,16791891169940),(2331,1210773525799164123817992),(2334,17073757835401),(2335,1182883713795790499871),(2336,2365367375773697331737),(2337,16311526184586),(2338,1182883712692385763871),(2341,4186072787429708452),(2342,17069320000163),(2343,33347162275),(2344,13423695974022),(2345,4475784486135107734),(2347,33347178659),(2348,8953901983034518),(2349,3898511325723962502),(2352,1182775451897886187576),(2353,4548370463685167252),(2354,586236432582461677328749218),(2355,17074301029576),(2356,6777925769841639991),(2358,55942801),(2359,8316386022856843),(2360,64072340),(2361,13238136257932825),(2363,24337789573),(2364,13238136269205545),(2366,4566279105339288226),(2367,34288006839),(2369,7050091137651264),(2370,4439965969907002511),(2373,106649),(2374,106137),(2376,110799),(2377,15902170780814),(2379,13449243309431870),(2380,6904026559683809368),(2383,17336802228248),(2384,10066998415078414),(2387,17488635068569),(2388,6343641074253340),(2389,23381431069204),(2390,17552640929461),(2398,17556546614959),(2401,32805055129),(2402,66945726),(2405,17626476174523),(2406,25543127694),(2408,17350251357876),(2411,8738255421866553),(2412,66976500),(2415,66955969),(2416,34410426015),(2417,6777925770117415449),(2418,14317311561861),(2419,16861284100275),(2421,9023170136834159),(2422,28367202948),(2423,12803069782666)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21151c70ee964126acf223aba532471479f07a83b21e78ec268b479f4458e3a36589aa1e79ef1447e4321d05083421a47d401cd664204fbf44e8d953decbce4e596d6219980256c986d0f9d11e4e583e66578b775d799d10f9d3965cba13625980a63108eae3ef8f7a2dd92ba26e83e64018dda539511f5bf971a25980a63ab8bce4b393965c7471b4478862672425b096871931bd91a668840235a8c6d5f4d7d260755e357895555d7d0865d7591755c981a54795865d7956d5b4dc9674a82665b44d6f5a68f2235ba17e79da15535bc45235b58f70e0954d0e3d6ea5c288c60e358e341f9555627d6e659e96de5549696847975d5f4c8765f45897219964d623cbe203a564f21d964d59ac38269b4a1f287923670f4e1f54e966a5a69692387962961acd664555863569838254e585f41f971d616d92210099615cbd72e672907e673572f421972d615d9765c0997a65f99063879949614d97665e84ee65f486b65d997e652992a35997363ac8b824ad84f23cd8c7242e8e06621886a65b584f55988c25634ab72f78ab50bfd9d265799420bf9719612d95e6528862649584756295722189569610d84222c88ce65f584364188ba648583f0d29f0960bcc362ac85622ab4c771a68c75606d58e42195855dcd7724219779605d08655558131929565465d37e46557eb5fa88765c74b4b2f38b49603c38269257fb42191fd5fdd9ce64898a26588b8a2de92b63de4b8741f8b8554cd53221d95513dee1363598f794decaa24de53870e09386570959a568907e1405523555955254d907e5485313562956e5599586387958d4a8d94264f84ee65144434c498cd031ca9e4a84017110843e0058d5688d80c68635443510993d573d55e57b8876573552354b8b8654857f358988d6568450381f88ce14095c52e1c2ba2e18c715e3c8d62349901387e07e233870a4bd91c50e3cbd60e343ef0fb8f2e4bd91e21c28e1e646978e64356b701e91294d7cbee41ed35e41e55131929625426d09a42490866ab535f88596b62db507b88588853afc1de3af4deb0b28f4e0329079176c6c6887453f6be9b0235a9cb9024c53e0244517457935d0f8c9be17642931aa878a0a4803e928429316e851614486aa37a83e21cf87420a482823bf84390f8c5ba14489be0f783e20b795115f9caae13d8ab10c5c27246d937e0c54d6f35b9b195f8c4521f084028b59fd54dfc0364df57df3ca87b15f6c07e01e87495f3c34a31257c36ee8cde5e257bf2179a4528eca3a47f57bb0ed966d3eac3ae3ea57b721996795ebd6925ead69a0ec96955e8dcd273583b27364db3365869a7918db149cc8a249c579f2639fd55e6e28e5e4cec259f5777390a0512d6cb5a59888665934b5b21d8b59327cc9e8cc436f8b6836e915576f77c9eca1289ed5579c3ae32a83a23338f021d054cb32c9256890543f2cd8d31162c0c216253ef0309d0e2199d514d0e23643c505b0d283b1308c1863084e8757a96763a1963d185c61641649f722a89f5487c2da4874f335f39c7d275e5ae57945f3030934112cd086275420b12c820907ec5f207e4d272378d2504fcf3204f47fb51f87f9450c9da5324e776a593ed126cd3a1264df708c943d0c1c07a0c14d7341f8e75071c1da00281c5021c3de1d280861594c2353185790eec8ce0ee4a3b37d8a391cee2da10f82d635c40132f28011050c2c205040130ae8f2e2cb8c521ce80112b2d8a20309a850f5c0f60f5473b0ae8b2e0ca8bca27b8b9630891422b287395dadd7e03099d12dac7ee2da575f359918d5d6ceae80b57572cb8c42473574f3ca87c678d574b8a3a2fe7ef48573ca885541ac93238a81da41a57473269ea15d0d09e4b4573f05a9585422c0c26cc489722590895cdcfb23f099793adcb46030825e3ad57330e096113ede41e3ed572f42499d1339cf3e339572b67280c275d572366d80c275856db6a080c262756d75b5986641f9869426d6da6a94897423909a5b9456f225856d5c4d5c241f95bd5b6d07e6aa56d7424908661b56d335a9e015b3e0928a6816547dd1f602896a7044968b02b80b686350430e2989927ac9ea2c6904152bcd622c294ad5a1c75a431567344e9931595d49a5aa564b030988558cd6820309571586d5aa0309559584da72030988d581d69e57dc0c255e55df65195de5c7538f4e3981d34dcbd634d4d533148d513d8cf623ef997d579dc7e72145e73d685e5578c382570505f553905e56151ab38492d13fad1aa60c4c7b358a061101cc7a1014a3f3fa827515bc56e8a99cf115bca3e15b55df0a78985574d9422619719524d93e67297160989491572d13a6b255b33f088ba91755af2f596d9512c4ce10a81353ede37613784ce2928d4a07b4f438669449389cb26972456f8a29a51148ce26247938a95e8fb63d094c614894c633583d215b535b1d79359551cbfa6805543030957d545c0c2194955d543c0c255a40df0378cd953ec0c254754ef030958d538c38266354bb0349525) (ReplayFast.packedGroup 6 0x19794b2264971624087c244e838d113d6f6271844d1e9c2f2024898a1e9956d231cbde359886b2df8f351e9d51e1e788ee26690c24c4479f1ef955a562958e2e195650bcc09284aa3ee42c899e0bc87a61e7480b0e095a11e9c382618886656f479f8fb85e354e886655442f355b90b254787be5598402005958a42483be56140177f580168b382f1113c3be5c542032338e0e28e40930ef820202488090fbd40e57b420302482023a09585080c3ee908809208088fa23f85e2029844e1e7886656f8bfa231479f08088fe222a39609597a9113c20223f88fa8e5844e1e79589178c3ee90895462fe82ca2cda20e17894022638a491e7c2561e942032fea58a1e7820221a886656f88c75b988c65908ff63b0486b5a58202962a396095969a593858232080a5080c79e9628202113479f34e9409080d58a556a58a551a39601e825621a88c60ec80a67a085e20a38b06080879d21ac99a41da58a8e582562fe8d66218994616080a63108eae44e8c4a3c695b51e9d55a563984e3c183b2287444f8e5825665f990665e93ae1138c8262180a62358f690fbc3ee55787a602483ee575469b67799ee21998710fbc09221a8e8221a8bfa02483ee0d482c284a825692c869a22289020f0836e2418d6654497b673697a237a4a1f48b80a5241c2c21f0840276e8db23b3469b0d493fa01e82c25b18992966812e00e865e0798ffa04543ef0fb95a202483ee21a890622287c2569a37a42688665ef9aae1a68fc235980a62f38f25241c99219789066938866696490796287c2287886668b9aae22c8905287da2269b8a1e241ce0e4efa26121ad586024890684a972e21a956d37ac0a648b8f5d21ac2c22fea12a92c87c237a89020f098120db840221a4deb1f096c64ea93e692788ba37a49070fb955923cd51a7f2486b5e795050fbc86a67a83ee21a836a024835a1b0899224195ce1a695ee0d2942d0fbc86a0da80920d689a641d86c2264890663198ca62b98ce62ca4122188db662a92f61a691e202987b20fb486b024886a23c8e835b78d9b219969123cd58621ac09223c865e26489a6222890641d886a366967a3a080a657a967d366c86a23c865e26990762648906222809236680a63a0c69a2d64d9b1f08bce36696965b98d664204d9b21995ea5a6486b55b88f2197899224189a641d888a02487c221a8d9a1a69845366c0a62f38d9a92299d1366d5ea563486b19789a641d8992241888a024997a21a98521a680a523cc0923a09ffe8de88f241e9e822c18d9941ec35a02997b67369cd648d95e923cc35a8de894a2fe907a0298b3691588f141ed07a22d886647196e541ec35a287834a5eb4e830d680923a0994a64088be8de8f8265880a63dad22e3b04e830d687c28de894a3e0984202985e237acd6682146c326489a642c8949024c98a8e886c22cd8bee02488e61608cfa2869a0237a828a0da9e821788b060808e825568eeb56f88765674e833a095865b788765974e831e78eea3a0962221d96413bad66621d96e51e7ceea3a0879e63f4f073a095653bad9461e7cd661f6a451080c1ea2c58201024c6c28e880921e799ee61c869a21d99d91e7e3a202495ba8e880921b08bee2cd898a178a4561e74ecf3599fcd292cbee1a6907a11540931b08092573869b2fb828e62380a26af43ef44e98b9024e3ee1b08bee2cd898a0fb8092883a456263869a59d45e37a08bee178469b2fb96e258f8e0e7f7a52238e409326286c28fb83ee2fb8b360249e82883a4562c1907626388f236645e31a68d9691e8a4a4cf941a3c185e1366d6263a0967d23cd2ca23c409326286c28fb83ee2fb8b367a0a20e9158b06263809236699023a09961366c7c24b299225e38d667f29f7e821845e91e9e710fbcbee2cd899226990767a0a4560fb8d9a59d96e258f8f6a1928402597828e60f4d9b656913a3658c6d0fbcb0622283ee36697925894d9b1f088f2100864a54148f31f096465908c724bd91e293c8eb217996210fbc88a0fb99023b099610fbd8121f095063b3985a3ec913a0fb479f568a25a5664093024a5864d746c31e78d8e5518eea8e586c25a3479f8e8879e56e879e029a3a22628bce23c836a8fb909a56495c257c913a36695b157cda2e0ee9a5956ccf223118eae5f3559361e98820ee98a123cc79e26289a641d899223ca3a256495b20294f832f3972e3e0978e57a995e0ee991d57acbce57a51c72f387c213b91c557acd6626a4f835b599d11e7c98a1e795ea0da8e4644e8bfa41da5223e055eb269907644e8bfa94895ea3e0d63e5ae96ca49c864a3e0479f029a3a2262879e0daa3ee1918e4644e8bfa2638d969488c6207a8b06359a4521f0967e58997f23d752cb1f084022329fc91e7cbce8e88992269888a23c907644e8bfa9488c622c1879e57b95f20ec89aa0d28f711e7c1ea365979a4b2834a1e752cb3dc92ca6049ee15e6cd965e696455b5d7f61f0996156ccbce56f95c2568959a35988ce26a52cf3f7851a)) (q (ReplayFast.packedGroup 6 0x104c3ca19c89a20e6a23615090f223aa17a1048e21150cd7e2fc8a4603f93ea0a68d06519823a2f0444760397e90c7c19a2ab8562629430b3ab8ad5094c31e5f98839044c1560058672268898a26489a622288ee41d825215083ce44e81121118309044cb362f885966b1a45a044968a18984d9044c1123d945972f88b36878a4e200d823a4aaa1d6136430b55a80a63c2830a0af879a09892a5150c01619c899223b898a13490ae6b18d5635685960a7872a15042530058672269907626488ee22281562688d5e094803644e9aca87880a61118309150d38255a4253005867226488ee0558446357801619c89a641d89a2264898a222815609484c644e8f666b28d423518542165e1e2938823a8634543029830b0af95864bb89a90afd5de673425343c913a49a9aca165415700586722688bfa8e8898a3af873a1e7830a8c982be0f483ce0559ac60948f09055c01619c830a8c98bfa1ce89a28e8898a3af879e0af83ce0558876264888a150a4e2029834a1254543268a3a22628ebe264888a0958496029827e0159b56472a4dd125d6660ec965d0afc6728c98bfa1ce898a43c84d242b80fa3558d5a0c19af20af87650c2c01619c898a268a3a23af8bfa1ce879e12583a20f483ce131851a0c2831a0af80560a985121d19ac689fa16d125c01619c89a22fe8496262a3a23af873a1e790f2150810e0af82e292685da3b2479f0f28b4e93b90f2043a49a1d9c056176c5126d58565055c0162fe873a19c89a28e8898a3af85da055a3266b18f0a42b83d20f382531cc82511cec0e68c54253146a16e1448251055c01619c85da8c989a28e8898a3af87660f3913a202879e0b182be0158512055830a0a99b561ce41570058672268a3a22628ebe176a3261d983ce44e880a1e782c60af8056144851a2ee87a62fe8306938886a144856294880222a381ea055486b6d585711e7c6722699076264888a2fe89a26bc831a095a5da039879e1e6c79a0ec8f2e656480b658994667399aa1eb8eb2358a0a91e9c6722699076264888a2688bbe2eb8f1a45790e61bd8256039879a1e7c0a67a0a37609f9b564728a8a3f9479b1e690ea0ec92f264f99a28578eba2d5479b310996265199ce1eb8eba4b8476713490ae1378d56356830616545db00595ca19c89a28e8898a3af8bfa17683a20f384c60c2831a0b182be01582a614487477a0a3762a9873b4728571176cbfa125867215082c643c82e2165c72a55a45432fe9af21bd831a0398306351a52228244972ef8bae79186f6328a4a511ec9fe856446f8b280150fbc74a09087410eec01619c8a190bcc28e37d42931fb87be59d41cf0ee980104bc0a645b975902fc45a78840937eaa0ae1229eb5005c01602f836a024899223e849502fc12e00580be41d82f2024899a23e854211e412f02f82f2562907e56340bf0bc801602483ee90881ce0ed88fa0b68596266837a04b83be30b8c3602f8ba23c68c622c18292113846e5a596421ce96dd11bc46e219962911bc8663ec969238387ee2f78d6635c8ffe876444f54e952e1ce954d0a4d69a21996e5073c3ee02481ce02482f20fb80169088292578846e0e083be113446f2199539111c8764e042930fb8092005a422239899a430829254c83823ba429323985da0a4806a4808746495a236111444f56e959a3c887ee2f7844d0fbc2f2005809290883ee0ed846d1cec8c23b0446f0ef85e102fc79a11b80be46f80ca07989fe3168af1178d572563951e55995861fb8cf50fbc3be0fb444f3598e0e21a43ef556958a563951e5618de655942f350a8015080c7ee1f5993d005c01608083ee02480160da899223b8495080d55e005c0920058202113865e26489020bc880a17842f3113865e264890222289a641d94b208080160bc8092178989e3a08bde1ce92b61e3473b13c838257195c1113c20200582f202483be6278866387420300582f2024898a080844e1ce907626688ee0e08d911cec20259e962659f8e0e4e188ee26690c259d87ee3c888c5113c0920bc80162628202113907626688ee150c3825c4444f02482f2005898a080844e430899a23b9385113c0920bc801626282021ef938623b873a26485423a1a2622f78d66590878e455844e3ec92b602984f27a090ba2c59635150c7be59196e21008d661d986960d3883a1509ec5080c47a080953511ed8e255442030ef82010eed8665f1986e0e3c7c20ee42030e383420648201113c11e4c88d9679e4203555820254b43bb10091fe23383ba6ae92f50e3d5221f0954d005c2f202487a60e38016658995e3ec907e113865e52c8992656888a2c0444f658995e41f994a64083be44e995a3dc87ee2ad401702482f21e9838e005865e52c99165634017604879e00583be5cb4017610801643098561138b7667240171ef899a005840211e444f1ef88ba100844e00548bb648975e646444f1ef840214088f2673898e5d2438f5c0971a5bf971e22e8fc26178db64bd91e21c2844e) (ReplayFast.packedGroup 6 0x6f584b5055dbc665d414f205a241024c01605a809103bcbde2da4093005814e03b8092005815605b977e2f990be4648b0602b899a9098d9611388fa0a4927282b416f02480ee0558a36005415700595ba56690be07b888a26640ef03b80162f990be464955602ba4265b0811e365927292040ef02480162b48d2e42995ba02ba2b656897e25664093005816a02480165618be663d409303b8016024a42205581de0e0816e2f9952d05bc0ee005816e23581ef5df90be2c18ec202b41df0058be642f85e202b416f005958e2f98382555415700590be8d140930058092053c65e42f89a5024c0ee0d680162f990be46489a602b899a9098d96047894a8cb855a49c809103bc01642989a690d80ae19c8be6464811e05a8ef634b855e5db834e54780ee55b412747b81de41940ef02b87be9098d9603ba0ae22896b9044c4521ef80d6100811e79c9e2e3e686228b685bd03bc0ae90987be035948902bc36a26940337f59e421229f5d005c01619c94b204490b202b801619c80ee52d81260f2a4223af814e2cd8be26239e8244e86b65058fb6926a4a600c82dd053c0ee049a4220058672264814e02b83ca125414f005867228680ed02bc01619c80ee52d81260f280ae8e582ca2fe814e0a3828609e86f626489a6908873a57988fe1048ebe1348056498817a1d0a52290aa1221ac94c67a695be38e91165b996423839dad03bc01604983ca19c816e03b81ee84a89a626489020bc8b362f8988e7a0913a9488fb69268156505800a00c923e7a641ef005867226980ee05b801604986c22f881ee6238efe0b842f30f294ca05590ae0e685424d040ef05b80ee049416f00581260f28672264816e8e885d60b0890253286f6055416f005867204989a60f2816e0bc862505bc01619c812626990b22fe873a2628ebe1e7414f2d388e61aa85ba0fc8d3a480950a3464127049814e02b96962179661053c01619c94b20058672286812600586721cb89a202b898a26489a622290765b796e656f967a590966279b91fe0c887ae0ae92f64bf91e206788da0d896be3fe9115049c0ae56240fb0bf997902bc0fa883801604983ca19c80ae52d80fa2f88b3642c90c262386b68b288e623d82f23af9e8244e816e92694160b7a4a5049c0fa883801619c80ae52da42243090b203e8be22cd80ae00586723af83ba053a1fe11b830649981260f483ce0b782f50d5c5c214e42f744ea5224aaa4a60bd43070d58cb23d1a39e2f88b36028a52250e91f60bdc78213641272f881264aa944a137414f0ee90c242c80fa2f880ae0058672551a3960b2873a0a2827e0aa89927a0a49a015816e12a814e09c94521e5414f7a08be22cda3762a88a8a948817a15c814e30f8dce32c8f46282830505bd0b203e8b36005867205e937a15993028dd816e05640fb0058672269801619c80ae52da42243082f603e40870f286721d283ee88e93ea3038086921a42903ec01603e83ca0ee80ae19c8992125c4968ffa332931a23644e926a90744971d287424fa877a1dd877201e84ad0bdd0b23af80fa43095e600583ca0ee80a602b86722fea3961ce827a0aa8992095888a10484d249882f61d0a5226d586b290a8566373815a12583b236644975b88e3a2198eae3b79de5104c9920b28bfa43087861dc87428ffa3324a7884d0bdc01619c899222280ae8e5825603e827a2fe873a42c8ebe43095e641d83ba0299b5690a8dda0bd83b256142f73d899cd03ec01619c89a64308f0a42c90760ee80a602b801619c899222280fa62582be5618bce32089aa13b82f644e92a503ed0c23c290b241d80a631095468e582ca0aa80fa09582a612582423ae887632484aa1e58f1a10490ea0ec92f2668a15e2d54413673887266a43bb0ee80af02b8113909801502bc11210480160f2880a0bc8be22cd8672430988e1ad886a7a0913a3ed8daa92980ae49a42e30b8886907bc01662390c20f282f28dda24217b8cb207b8da90b8c6b62f88b360f286727a0913a3ed8daa0b8a4a521acb360f2873e8f080a2092a4a636a42f32f882f1202c01619c880a269482f0f293ea021807a540480b00584120f2811219c90c2532880a264890244e8155202c41204486c11d9d7165c787660ec47a765299761f198511d9d6ea5c088b65bf46c318980160f290c253286721b089921d1a23644e926a6a3a41e18180864fa47470f28f7e0e6a495189d0c257980160f286722fea4ee37d86c21ce827a948800a0159b5614294f1048cc920488729096c626219825a72583b2727462761292a25be87c664f41272cd80a217b92669059ac2977853a049a331104c1121048b5a55a441321d886255c415742b8d8a9338c9d044c01619c94b2055811203bc0160f2867244e80ee2f8988e36a81363508d4a5a984cd03bc0160f28672104a07603b882e49aa4c690a44130f2839a498a2360fb926a3038e2243c40ff0f28672104a07603f859642b88ea141a17a176d1263df459732692564faa391))) (q (q (ReplayFast.packedGroup 6 0xbc80fe03e8c46041812e0478fc27508112726412f03f801619e80128b1890a240875e52c88ee25989a623e81862c9822606b822e44e802202b807e04682f241d9d060449c89047cc523cb90364bc8346473410703f801619e80128b1890a240875e52c88ee25989a623e81862c9822606b822e44e802202b807e04682f241d9d9e0449cc503fc01619e80128b1890a240875e52c88ee25989a623e81862c9822606b822e44e802202b807e04682f2029888a03f887609640ff005896619e801252ca2c624289021d788ee26988fa0618b2608981ae08b913a00880ae01f811a0bc8f0a029907622282be1e680fe098814e64f40ff005867a004a2c624289021d794b223b896626988fa0618b2608981ae08b913a00880ae01f811a0bc90765c581125be40df35a920633a4013004801619e94b1009c026014824205940af1748579021c3229504013005867a8c4811e005867a07780ae0048966264808623d8106061913a2c9822608b80fe848408725280860618b2653c86120894087061913a2c9822608b8c7e06c8085004c0ae004811e005867a286898a03799ea061913a2c99462365822608b845603fc0aa021c3de046401300481de047801619e896626480a6222808623d88e602b810603f89960558f223148c462cb938e0c98fc248c92f24bd92fa47391e23a380ee29c97c63838ec21928d662c18e7a3768fd5041c01619e82e1021c01200589660298c4619e8992047a33607780ae021894a0419d0a04b83ca1d1825620b8eaa3128d5e134860606194f104bc01625980a6265812e055d47a1a6412f04b838269a975e696412f005980260787c23de4107252888a03f874609588665e883b27af87c660840ff03f886657a83b2097976103fc0fe219966903fc866608408702b801625980a62f3867a264888a00481de04788ea037808626580fe57c99ed03fd47a0e081cd021c0a64168085037c01619e899223aa33625983ca0f580fe16590ae49893ea0e6408702980de021975261a9a5d037e4126c4977a1f18dad021c01619e838260197ca1f0a28e192812d004c1de047801619e81ee672989a6738c563ec896626480a6222801223d88e66469976055832a4bc92fe5d5819e29c80ae5c582b20d8819206599b22c6a146479822a2bf946a046854a4568f02021401300589660298c422cb888a6738fb26268c5665695c63cb82ba4bc92f6857870a03799760caa1965d599a229c80122f299b227a9ad1037d95a0058966029a33619e88ea64680de5c5a07e2f498c63e183ca0f5881e17640df65680164f593da19e81062fe80de36594fe631843e31b41ef077811e005867a259899222282020a488f602b81ee0b8c3ca021a3fe8cca4c688e81868d541ef00589660298bce07b99d25c6997a632867e64741ef00589660298eae07b82e2633853611042e3029801619e87ee13b99221928d6604ba02107bcbce07b97025c790065ba4293080801619e8992222811e25995e6029a3360778e6e2528292037874620b82563aa82e21e982f66749e3265742f784d83b278d87c665842e31d997190a4c01625980a60a480ae0b887a61fb83e50b8d71e57a9719080c01619e89922228966029811e8cd81de23a88e608082920f28cda0f580fe16590ae37ca4ce447429362b84421f181ed080cbce3e0959107bc75e5bb41df00590b28cd411f005867a269801604781de690993e0e08969077c11e005867a264888a25980a642c907605381de69180ae4da41df005896641d90b2029867a264888a04780ae053905a111414f2f3994265189aa3598d6262a8fba64c411f005867a26490b241d811204788766a983821d79865047c01625980a602b829e5c594921c687aa65d88e6656411300589660298f0a19e89920448876215885e02b829e26197d22399801044c01625980a62f3867a264888a3c280ae0a782be574863a1c483b102bc75e00540937c5870e1c486ea7be4017005816a0058be604782f60249076053895e2fc80ae266a5c227e888a0f0954e59d81125ae414f0058be6417811f00581ee0bd811e0249076080895e2f889a602ba5c2029981a0538eaa31181de79b82920978d66454414f0539025080c20207b82e2024420300581ee024981a0e081dd07be43e00541df2f99815047c09241d801607b8be6077867208082f660682fe0c180ae8df9192029829e31d811e520825e5b49e02217853d0c1c2fe005809207b81de19c82020bd981a2f9907602ba37e46487ee029829e31d825e7c98d6e2179af90bfc0162f9954e024820207786720058be65dc81ee0bd981a41d9e961f6a37e46480a60a78c762178d6d0bdc01602490764dd420307786720058be607b809241d8ad225d8d2e90da5ce15680ae8df829e08093827c5a25e89987d65ff420354782027c595690b8d08657041ef005809241d901a3f286be96c8be640981de19c855a15793a2510a37e464829e365853e28541df8c48091053c55a053416f) (ReplayFast.packedGroup 6 0xf81ee13994d100fc03e014c2020028cc23298e662c38e0200493fd00fccca07b8ca60808f020028cc226c801a0498e66073934a862803e076a12a38084f6415819e15785b28109ff220394a100fccca07b8ca60808f020028cc232d801a0498e66073919241aa12a380a4ce52f803e067855e31e404b3808e6500fc1ee4f680c2534402f08081ee00b8052012803e4f893da3ab93a5080c24e05d862e0858e6e8ce821639b8be6080424f093800a42f8b21093c00a8e38201049c00a3328cd226c8ca64d2a18a1738125085c00a2c38c3907bc1ee0028b1a39b90aa58e42132889e9107bc1ee080d30e030933507bd3f600241df15c8001073c00a26b89b668341af3b89405067d0fe05dc012000406b15d800306780c200083be067806a4b690de06b88766e39b9205d834a32041af4b681ae01a819e030800296f80c200090b2437826a3c291760e0834e21d886657e97827b69b8226882126cf41af4b6806a06790de21d81ae21999f60ed9b8106bd0de030800221d88666e09b8e67da3a2073406b06781ae05d8b4601a881a07382163fb95e60778e463ca8bfa03081765828bce2cb821600090b207b9bc25f7a3a24ad9a1a94882ba2ba9bf907bcf2a2fe817658282163ab8bce09a81ee35889aa3db888a4ad84f2948821600296c64ac9a0907bc8d241641df2fe80c2000817658282166e5a3ee6ea8f221ec91e29488d226e741cf030800207397866e581de3c68f226ea90b28f841df0858176337a15e4ae87b258241cf05d960a08597de0738f2a03081765828bce2cb8216000826a4ad92ba13ca15e31c8f365f08cde5c98e061ffa3ae0ab8aea5e541cf0308176085800207792ba85797c233781cd077c21605d8eae09a8c0a5e281cf8fb97a506bc06a0679ba206b881a6ee41af58581ae684838248a41af030800223b96168e9833101ac19e01a81ae0739bba085886606741cf030800250a82163fb81762d195e607388fa2069bc250c96c66f79789073c21621999fd06bc06a0678382085819e073819e085875e219978901ac19e030800206b88e648089be1aa833e16e91ae0858fee363899201a919a1cf81de2598ebe0f68685077e3fe88e853106bc19e030912e000419f4ba96f206b80028bb81ae000819e55881de636889e223859d077c1ae000819e55883b66da933906bc19e55881ae61d81de63e852a07798fa55881ae61d85aa06741df06ba12a61d41af06795620d681de636929223288b663481ae63741df067888a077a58a63e41df558819e235a28263441af19b89a1067c1ae0ef819d06bc19e558826a63c821658281763588bd626a939663e419f06b98f205d8b2e0858eae06798ea3138002558826a1d796f21fa84ee63e960a27b8d624c68b8263692ba857839221698d618398dd06bcbf61d59561067d562067875e5bc419f558a38e49d41972fda52105dc1760678be21d5819600080c25584197085819657e88765584197085960a7a08b06065956254a81ae073c86658041af085a12a5878fb23588bd609a91ae0d095fe1f18a5e3c9960e23381da109419f05d8f5a45a80022599596558a44e065c96696f961e7a08b065828be209a8982948960d05dc17603098ed05dc0a600041131918112047416709b9331041dd1a030997503fd4de38294c103ed46e030939d010d8ba62f98c612c98cd009c0262cd8bee0b29185009ccb2237875e01080fa059817603f80421d7802604182ca2fb8b3621e8196243868d065cfd23d48cb60f88a062f0417703f80421d78692009416746586dd03ecf520b28bee2cd80f903fc0421d78f5232c81060b28bee23781760599a0203f9abd05dc0421d78bee3d495b5059cc1e6af40433d48cb20b288de10a82d21e580423078cf9010c02601084be551404332682ca059802637f8f528638a06353865a10a87960b48cba32d8cb232b88de05da4661b78352010894214e8fc64288dd505dcf520b2842a1e582d232e8cb621e881e6d58575059cf520b2842a1e58cb22fb88de0599e569198231059c75e1a28025055c17649f414f67880c261c406f975a06e83e8e7283c40270b28bee2cd8026349806e7a68751009cf5232c82ca2fb88de2cd8dfe009a13a323a46603ec06e1e540270418b362fb82ca3d48bc2281806e7a68dfe32e8cb632b88de009857a15a813a015887a14b81860b28bee1e59b8603e40272cd8bee0b28f522f08a0601b8cba32d88de4d787960538026055827e6d541570b28b362fb8f522f08a0632e8cb62db8a9a6d5824e30f900a49e402705e9b562a980262db414f2fb82ca2cd806e3d487960b48dfe15c881e09c823104bc12e812a05a392a05d04bc12e3978e5281a412f5dda04d047e3523968e6a83d41133958e7283b41070b29bd903fd5821e540fb6eb8315005c2ca5118789004c01200590be8cd401300589660298b2e19e801252c89a641da2c622288fa24088ee242875e061913a2c98022089822e02b81ae01f831e0468a72)) (q (ReplayFast.packedGroup 6 0x557472f0098f0d1c7c6d25ac44a3098906111dc4761289e091c6c10e135470703087051c4d3de03094d51c1d63221996ad1bcd57221686ef05d95751bac86221d99651b7c17653e953d02ac0aa01546db0ed956d1b4c17640a86d205a88951b4c17642390865aa46a330b8c2a2cf8b42211884a24486d9194c6521929909173c05e5f543731289039052cb0e8eb9e82052429386681ca0a442bf017992d081c05e59440a70299ca505fc05e05d9c15017c0c255a80c2017987e1d7a551017c0c21b780c205f96fa017992654382be844875a865907608142bf0308e06382994617a86a24c1420764f92d264c417f030875e55a405f030956a1b482da00a80c2253805e65183b6173889a0af9b6a0dc837a63f8c3606f864e3838e3a05fa03e08191d61b8c4122ae405f0b68952017894e42891d51b4c0c259c80c224b892663f86d21b7d9368e3950d1b4c0c2651864e55a84b21d6993d0cac2ce0ca41230fb81210f7c6b20f7401342d8011007c44e00746cb42195ad18bc7d218b438f421838d1b0cb0a3c5407301ca2c10f6c3aa0f646bf51380291accfaa00a46a70eb8e9a080436b93b83691a6d08626043972fc83950eccbfa0b0815e22283b11a4dd4603099991a2c0d265c467703086751a1dd4e03099a119fd9a60309d5119ec72a324829e090a1e119dc87668e402f02a802d19cc7e61f8971519bd3265ba43b344883b119ac0c224541234e881221b28c91198ceda961465f05d865b42291f9073c1ce549463b1048ac10b4c2d2212462f03087a265643db34f83d902fcf3e02f462703087d21f39715188cd0a296460f7748bc1178c6ee1c1411b2838119096c25a41c45db8118a22815447f11f9e69175d6825ac88c258b405f063805d127c48212784927d9449f12784810efe4fe0ef45d309f8055173d92a0309c91170c882030887d16fd9861939911026e11204783a216f809a01f85761418e2516fd0560af411f047a11116eccee3e545ab5168846244a27d047c1765a1a196047812f1048575047c966066411304b8112398811d073d98e66481ce665459f3aa8049165cae694841af4bd870a0f9400306b800115ecfd6000401f007800102bc0ae0004577539800115cd82e000456b85e8001159e122000400b00280010f5c3d600043d30f480010efc3be00045634f48001157cbda000455b1b88001155e46a000439b0e680010dac36a00043630d88001154cabe000454f8948001151d4ea0004543521800114fcb1200043330cc800114dd3760004533854800114be402000452b4db8001148c9da000451f86a80010bdc2f6000451b8f9800105cc17200045138ab8001143cdee000450b1588001141c55a00043cf0f38001139c55600044db1548001062c18a00044bf153800112dc54600044af143800112ac50a000417b05e80010f2c3ca000449b1988001125c57a000448b37e800111bc566000444f19d8001111c65a0004443141800105fc17e000443f144800110ecf8600044278688001104cdfe00043f31c78001061c18600043e72299239050c1c624e8141071c2c252a83121ce827a07183e31df80550f7c33e3e8418306082bd003e1b600343db3728201002c00a6d541cb00281c9031c00a03143d700283e10f4c00a308414300281410f0c00a5b343bf00285210eec00a3d0439b0028835027c00a027439700289dd0e4c00a19a436b00287f90d8c00a450434700298e50d0c00a338433f00286d10ccc00a126432b002a1bd06ac00a06a432300296c50c7c00a93e4317002923d0c2c00a14743070028da50bfc00a32542f7002a4c90bcc00a27c417300281710b7c00a0b742e30028d810b4c00a14642bf00291490a4c00a371426f0028e1909ac00a44442630028a9d096c00a1a9424f0028439085c00a85a42030028cd5015c00a01541ef097974d073cc420c2416700292cd054c4523dc8d6a66840fb1b9872a32482420a580fa8dd800a1b9802a1ca8c9209082c61bc805503ec00a1b9802a1ca8c9209082c601581224688fe203e81660028bb230f88260548069059c72a1b98c9204891a23f880fa2ec827503ec00a00a882214682c644a40bf3018fa100cc03203e847202f40fb7a1845e7e340530309399013d422000402b05d802a51b83aa0eb93b601393f221d885e535949e0cd9459013c17600a93b601394ce0e081664dc404f05d802a4ed946e05a8876535402b05d80fa00a80c24c2402b25983a2013802a0eb82a60148395067e442000412715a8001014ccce32a8f1205a8f0d012d406000403f326a1f100bc00a0ea9c11006de3e7f4848a7d64013002902651d8bf63e7400b004918a002401300680120308cca07b8ca60808f0232d802e4f6909e00f8d8a89aa0fd00fc01a4828009006ce660128012030894e33281ee32982023c0800a26c805200681ce4d28126154855e38a905616c802e4cb910681088924eb4013080803e00494d900fc03e004c012012ccc23298202012403f) (ReplayFast.packedGroup 6 0xba817644e823a1a6c4464df8fa619642eb00d82ce86e82ce17ea1990aad19e0a6414b44e8b0e29ea3ae948814a18091450a4d13a05d81865268292196a51a0aa4293030913a05d864606281861049606563930a12c957e8eb814a17f82910aac0c2196949a5508bfa9458b0653b869a55e404738e803a32ea4ae1af80462828f562fe82ea4a08bc220e856e0aa431f3be831e0b286be0b7431f1a387821e58f520c7930a03081c51e0c3a610a831d1d3ca5689d864236546fb05d90c51bcc6022b846eb2839289164c186125449306f81ba87e90aa38e442f17180c256380be58680c205a958a3ec88ae2fe86d2948913a945957e5818b0638289ee94b92524be93ce2728ace304842e55b9ad22f28066681886e1c9442f03082ca20f85923cf807a10b86f102fc0c256386d22fe86ea1d3932e4f386fa4be89ca3a3a52244e8492945957e58181922c193ba1a6954a96683fa4a08d5e5618c2e1e08592339827202f46fb030868207c973e56246eb6a580c25638bfa948913a945957e5818b061a6958605a849f1bc9589124cbfa948913a945957e53d9605054c0c22fe961a5458e4641d815256385c6238839d054cbfa948a5165508b060d7414305080c2054955d11dd1d64c186e9118c476118446b12786f9118e25611a8462784446b124846904cc29622182a502ac07604c80a91dfdf427d18e427cf46eb1ba9392664426b32c8ca209a84251dddeae0f1474f07180c247747270178e35084c2127a3a0ba28aa0c1084c2127a28a2e82f421328982111c7e03a288a031066d13a066413b04e91e91c1c28a2fb873914ec53a4698fd9123c3825d94477895848e11d4703413a5091bfd05687d9fd91bede7a6879e111b0d45658446ab17793c519fc67e3978e527eb467f7e88e427e945d32cda3a90a2c28a174462f114868d189c45e79f45d70989071168c62666387de5c1459718b998e1eb994d160d9be0309d69157c0c2193991d12ec5c638e44179458c6231a865a2fd90763fa43b35198e924ec439f03090f5009cef23b48026080436b0e782e50d8c16a0b9c2e60d880c275e9ee61b443630b9836242399cd0d8c2e6663434746491322c3927a67542e7427907684481c50b5c2d67e487027dc42d71c986fa82042ab7749dda3909dd50a1d7222c2867d076c1da55d88765ab41db071809e4388659071c09e050c65a5ac814205aa5165aa8b062fea52244e96a21a6969d050d5765ab887659481421df8065050e54e55d96ae21d9652050966e07180be4ff8bfa68084ba33986aa2199681071c14259b8bfa55d871e5ab887659482325ac8fb202795aa1cd86fe07192f2168962e2438705071cbfa55d96ae21d9652050966e68082321cd8ce602c8eaa0a182563cf93328578b5621996065a082aa0d841431d381c5027d5764cc809e01982d65ac871e07696821dd82e60d1874e36d92f6478814257681c605a96aa2f3878d050cbfa05043470b98bfa0b596b255d81da5a087764cc966e0d181d2680962e17583b2434a5165aa8b063b0836a57643b355d81da1c142e707696820b58789076d7ba55d809e01982d61c782e60ec90b65aa96b20768bfa0b0815e6a583fa945888a58b81922c18ec247f95da4be86f6272969e94886c25a841db0b9957602780660ec90b65aa82d61c781d90eccfd2391901a1b78eaa1e7816a5aa42e70b596b255d809e01996ae21d96520b996aa10581c655d809e01982d65ac96ae0b987a65aa42e70ec9bde1b742d7027806655d85c65aa82d65ab87863ab8e8a1b78cde85792ba251907630297b90b5c5c65aa90a239187a1027c09e0b596b1027c09e15783b65a0409f1b4902a55d966e027968236d87764bd879a47882e6160a5861b7409f40a809e1e685961dfda06953459788387a643145831b4902a3aa8eee5aa90c63028e461b7409f59b8f2e1b495764cc965221d96ae3788fd214c96aa2b6962e5fe877e4bd8eaa4788c0a23686de0279605157d02a55d87760b985821b742d71ea85b224883363f78952165a1ae0b5855d0b9c2e61e247ab55d96821e1a5b23be87751e9cbf61b7871e5ab96b23eca52244e96a25a78b3259b83b619641c72cb966e55d871e5ab887659496b23ec93322fea52244ea5165a8969e2c18e0a40c89ee2f292f64be9ad244289ca56a92464fe8192033928243381c635a95d91e2c71e1e2816a07696a91e8c0661b790a296c8eaa1e7966e45986591e7d05285792ba8aa8d6246496051e6cefa1df478b5ab886655d47871c195751dfd48e5aaa4e255d86d2472a13a5a087760a381d91ddc85e59441db55d86de196877e5ac81da1dd96311dfd0a296c916688391923aa966e019969e3ca825e3118871076c65a1b78fc240a913a5a7877e5a8a5222c38a7a2e78af60768412052477f3c88c522f78b0a27b8e0a3488a6e4788c120bbc8da0bb8b951ddc6660cd83b63f496b259b913a165969e30596a11d9cf8e50e4753428a4051d1cc861b7960603080d6)))) (q (q (q (ReplayFast.packedGroup 6 0x660838205bc75e609414b05d814a1d7969d053c1760529a721a19826660814e45f9b6a7439cde05d90762199d524289d56463852a941414f05d969d03ac1762f890c603a90d9052c1766098382660413310287b60ad81ad03fc176030803601f961203f970a04c8e8a04541434b08c2e1c041333d68fee1be8e4503fc0c266787ea03f99aa3828b4903fc0c203f99520ed8117216996903fc1761fa8eae2f380c24258f2a0ada4d221692b665a8b7a44686961d8889e037d90e45f960501fc176259960500dc1761a4401705d801603095da05d807e00d902a3148016030875e2c99766496836a6cb8f222f780de67889668e3a1966ca9b266c88b2e27b8d2247882ed037c17600580c21d7848d01fc17600d902a361403705d80160309b3605d801603095da05d8016030875e5d9807216289c21fd401700580366338073428856100dc17662d80725bb875e5458bfa40a80de44ea52200d407303798c601f807255740df05a801501fc17662d807e63185c642398cd01fc17642798b501cc07286598b901cc17662d87ea3c888da4788d2201f98bd005c17662d98ca01c85c6631801625692ae61c40b71939add01fe38e0e2814d01cc176361955d005c17601c98ca62d8f5a1ee801643198ce22984ee88398c1005d8ca005807e61c89c2557407f05d895a62d401705d801616298b621698c901dc07601f849501cc17662b80c26c1404f80e9e6228aa031010cc92468872900eca7a949400300c90a200040331048126000806a06180b5009c02666387ee5c140270308671005db1603098b1003cc9a32c872d000c176158836a104902601a83463fb8412005800e00c901e30a90260138562000806a062817a061812605d931e46499d686c8e46197803a0df92be1bc8042045807217c84461d19e067ae8026788407305d880e306403b05d82da0c5935232e80c285c80fe045804100cdf327e59ffa009a0cd003c03a391841200e856201a90260d19192005931e6758176061836204980de01a8fee010811601c80323fb9f421df8cf205b926e7c3800e117845291b407305d8fee7e69fb216e8e4249b9faa880816e1669f5e7b7800e17e862d00cc722009a0da01c914e880859a7bd81fa17e81f67fa803200341177eda1020099f45010c04280640df17f8e39010df627c4a006805840e33b8da23b1403b0008016104806a061812600e80420378fc624b873e8f0a0ca0cb8d320ba40df104806a061812602dc17642d80b502adcde73a9ce212c9cf1010c002005841201a818605d865a2fe875208c893d00ec0020058412049806a00e841205d8752250817644e844606281861968bfa6af403b104806a0618176081841201a8126061801600090a205282ea0d4809246d867900dc0420309b366c89b2e12c9b25009cf4a10340031048126009800201a818605d875202d40273f48016104806a062802a00980360b4824a6bc8fd2009833a104806a2d08d32061812605d82ea1964027012841201a818605d8026196841201a802a00280162fe82c60c440273f4833616a4017009803a104806a049801600a818a97690020a9817a061841205d875252387269458e460528aa62a481328e282720c8870613e9f760a48c1a21785b500ec026005841201a812600e800a05e818a0c580de05a80a9037c2aa0a6804a1d0826a1ad839a4b786d502ac4121d4817600282562fe93fa945828e0c8873a44e814a03380aa2c1888a0fe954a30b910e47c8eaa3c682920b981161a181061609b2e7579d7a2f280dd045c2e6941804654998b6659999666199822f380dd011c0d23118c4900ec4121d48026005806a0628186049817600e83ae3318cce1ac82aa3be8ee20b093fa44e814a04584460c78045009c41201a802614d90b61d48186049817602dc2920714027005841201a818a1a68aa600982aa8dd8299009c41201a80161a68aa60498026111816a44e8d96062817a0618bfa0788302045803a02d814204c84261d08d2a09a8fce20486d61de824d050c1e2104806a06281260098446061913a04580b60c08e462fe816a36580161a6817a977875205d827240290d62eb83c224f856e050860d078ce462fe841201a80161a68a9205ea5de0c6920e0b18c3e002900a1ac402709e8fca3f384121d48176250806a06181261a38016062817a1a68aa600983ae09ca23e002824e8dd8d2a4328c0e13290e5009c41201a80161a68aa609e8fce061812607881ea062820a0c7802a0a9900200981311a6de829458c0d0c7c4121d4817601a8186049868e062817a0c7854d09ec41201a8186049801607881ea1d48176250817a977818a10982aa09ca516435879208241e31048752052401710481261d4814a104823e090945a08e803601a8186049817644e82ea07880161a6820b104875205d856e24f816a01a81860498e3a0a484064c59ee9005c41201a812606182ea1d4817644e823e090945a1af8942196823a09e8fa608280151afc186) (ReplayFast.packedGroup 6 0x4d82e602781066639d7a1d7983207d81e28e381ad07dc1763f0838269f9b6a8659cea07acb32008413705d965501dced60b68926146851e48784460cc84862e880760bd813637c8559078c17666c80c275741cb05d947106bc17669f998e0e084162c696a9060c1764ff41171158015027c1760608116030809e69f83820718b26105409f05d80c245f809d060c1763f78116030854669f8382105816f2c996a9045c1766638116626816e05d949a663416f05d935a663415f1d79715045d17e52640ff05d85c666380fe424807266440ff05d957605d803662285c64ca40eb2c289ee3588bd65098e1248687ca442928628c880226e8dda15d403705d802202b85c602d8036664998e358909203f990a03a970604599862c28e1202792d265392c22598aee87e8cbe00f92963c0a0e5045c17602da38e02740ff05d80b600d93b624c832205d80b600d84ea661893202b9992171998e42480225c1809e6da81ba653837a0dd92d22ef943500dc17602d811605d85c602b80b60529d760088d6200d815e60d8bfa0b080fe73b816e8e39be251f97227148016365836e22c8e121009fe21bf9fe505bc17602d809d057c17602d815e2e98756027415f05d85c602b80b60529d760088d6200d8806057a38e259858e84487562c997220a180d22e88c4e27b8b2e4c69cee24b9b6a4b082fa14e8492802880e830415f05d80ae02d96ad052c86600d411741d811503ac17602d875e02740b702d909e00d885a05d80ea02d80c202b802265782da24b958a8e39b6a4b0837a5c8855e38181923c740ff24b82da03f40eb03080ae05280ea02d958a05d802235899c22cba38e5c88c4e27b931a94f40eb05d80ae00d880611d817602d87ba05280c202b80222f89e822c194124a38d624f780ea157991e4eea5225c840eb88385c602b80e9052c85a00d4117844809d02bd0a2844817602790a217180b64978e46459909e008866a258403700d8666045403704580ae03080362709589050c7ea1ab411705d963202b80b60088036030997a030a38e45990e217a996e6529702381974102bc17600d809e27091b2747403705d803602b963103fcbfa39191c2050a59902bc17600d802216c911a1a58e8a02680c202d90960ed866a55b86de3ca82b693992b62de876222784424f3409b05d809d00dc9c205d8022171a38e04180365279d1227b90923588b0a1d780fe73282da6da892e4b0858e0de8e060649242191809a06080ad03fc17617181063ca803635890928e39d12659949e60292d245587f238494ba6c59c322f8839100dc1768e380c265b85c6041909600d92c265280fe38492c664140ff4b4875e5c0403705da38e030996e2c285c60418d624ea9096381875e84489662c9809a5c090561a2a3ba1fa81823ab865600da4c1037c44e005407f05d807d02dc5c6030958605d80b6270810502dc85a03085c667290a2844958501fc65200540373768069008c1765818176008814a03099aa00d85c61a1403705d814a42786c200d835a05280c2669a38e03f4037052909e00880c266aa5b242887524d5a38e4598eaa3198c6a3918dda6438036654866a2f18b0602d8f2a4038f75008c17605280c2037802205a811665a86863f0889a05b807e6678bce14a815d05bc17605280c204580de05a802265a868685092f6478908e01787d21498966667415f42380c20058f720e1411757d8149008c17600880de05280c20af81165c2838a58483b6654853205d80de05a8686052838a58487d240a80c2643864e383838e005957a8e3844e4b5411705d802205280c20af80de05a86861f48f223f4a5162c1811658483b60cd9a96057954a654990e0648e0e33f89f64bd92fa138870a272945a1a886960d983e62e38035045c1760528116037402305d814a030816e5c280220e29611008c176037816a1a1814a42380c205b970a0ed99520ad87b63cb83364f08fd255e917e8e3990e00d8cfe0e392f64be8016478870a3a38c0a0f98eaa1a590225168dda13884f602d89f62c181927a0821e008832905bc17605280c205b9a9664383b665483365528b4e4f080de40a816a2fe830e94586862b887ba0e38e0e005a4ee0729dca39d416f05d80de0529612045d08e05a86865159605037c07e05280c206b817605280c266781e2045886e017816e58483b665480de10292f61c292f285781321a58bd2310a07e10e8015078c14a03099a5045c14a030811666941af5c281761d79605004cee21ac801105bc38a052c176581816e05d99825cc81765818b260529d5266093fe2708866743414b05d96060529982078907642890b675586863c88bde0e09a728e3803601f9d4a311825e4d39ca204b89ba2d4922613c91fe06b9cdd078c176844960506bc1763858f227549bd23a79d0d053cbf6318414b05d969e05d814a71081ae69c81e21d7814e84441e305d9ca2710998245f885e743414b05a8176710969e05d814a69c998245f93ed06bc176)) (q (ReplayFast.packedGroup 6 0xeb8d124b982f60038ed609b836216e82b243886dd003c05e02681c64288c6a3f180664b9a5b21d48d124848f4e17186ee0e685d20e086de2fe82ca0038ade36e4067017806601dc09a19740672fe805e07683120f081c6171809e1bb809a0e6840a23883921628fde2d38c660d280a2005a4ee0f2873a0f58056222891e415843e0bd82d201d8696021922695580662cd8f89021cf2a0ae913e2de80861db819212185ca16b847a3fe8132804a4ce80340a301786ee0d281c60f085c60278bfa238858a0768312026839a0e485e616a8f2a1028d661f0a4f201192b6961828e1988b7a3bf8b8a14582f501dc05e1028dda0028069017c0b613280c2050958e3f0889a1b4930a2168852562805e05490d2027a1423c892f6478817612480a202f82da1b787ea03ba5c68f386ca0058eaa35780220f28076155855a15383ee88ea2365f682f207984d61dc837905dc97202d84ca214805e030885a5628152434809e050958e0e286de23780662f382ca3f0889a1b4a47e1b28d6600886f6005415302d84ca214805e030885a56281425638fc222686d255b8db63cb92f61c2817a12482ba25c865e1da817623783fe02780662f3a47e1b2815235780220f2871905ec14202f86de030958e55b86d202d84ca02880662f48b2e35487b636d92f64788f2e065414302d84ca030885a01c958902dc0c225f897205e80a20ed806655b80b612382ae56385c64468e8a199809e1a586de5628f2a050869e77e42af02d848e05e80a20198b2e03083b655b897225f8c5240a8f2e47f80be4bd86de47882b62f48b96065d13a00888da27b809e065957d02dc17a02880662cb80c20ed956e2559a968ef917a1b782ae55f8bd231380b65638f2e40f92f62e5913a27b802105ec97a25f80c2124865e2fe81760e788e2318958e2c1817a0d7a52255f417b19781760278d6209341531978016359815104ccd5e35883ea00840a303080a212780a213280c2523809e427924e56380be2268fc285086de4bd8bde1fa91e21b29b9a8828021028c0c2028891a6a586de02d958e05e8fd2562856a1a581321b6417b15180a102dcfde15140a30cd8be2030930a2cd817a3f780b61718e8a248911a30f943e3e285ee27380a22c7916238f8a7e1cd96b60e5913505ec24e02f86de12380c256388aa477845e161809e523958a1a092fa2728e8e05e8b06060417b030930a523958a3ec86d239f8dda05e957e2cc9246367956d05ecee60cd8be22cd929a0d0a1c605e831516fcbf200845bb28485b7464802116cc61a180846d10bc4121be43670d980c2624437f66e80c20df417705d842d02ac17602a415305d815102fc17602f45ab05d9361009c17600941cf05d81cd168c176168459705d8595105c176105436b05d8369166c17617341db05d81d9162c1761e141c705d81c50b9c1760b9458305d87110afc1760af457705d976915bc17619b453b05d867514cc17616f452b05d8ac9149c17616d451f05d9721146c1765b644fb05d8eb513dc1763fa44ef05d856d13ac1763cc44e305d89d5101c17610144cb05d9631124c176586448f05d93cd121c1764c5447705d9351119c17645c445f05d932d111c17611d443b05d9455103c1768f2440b05d9331100c17651743fb05d93f10f9c17673c43c305d966d0ebc1765a0439b05d95a90e4c1765ab438f05d99850e1c176756437f05d9d650ddc176711436f05d98290d9c17669d436305d96a10d6c176738435305d97ed0d1c17660e433305d99650cbc176602432b05d994d0c8c1765c1431f05d99910c6c176665431305d96510c3c1765f5430305d9c490bec17670942f705d962d0bbc1765ec42eb05d99090b1c17662242c305d9a510aac176698429b05d9a250a4c17668e428b05d97390a1c17624d427f05d9cb109ec176715427305d9d2109ac46600541ff05d91523c8a2ea2b241fb09f828a002927d07dcb663c441e32ff8be9032c3a691582de032416f05d8b9104dc5c6424809d043ca66008410705d996e0309d11037c10e008409f037809e078816e03081fa5c540df027a51a078409f05b80c24d1809e05b80c26468e1205b80c262681f60378b0a09340df05b809e2b180de064a3ba0418e3a25ca09d041c17605b80362488bf204188e22169729037c13607a816e02780c2646864e2b18e3a8149eee07f9ea6865a51650780dd093d13a00841f705b80c22c9958506bcb1e008416f05d816e05d809e06b81f652581e25aa998e8658e3a0088b0a0d381867b4423305d835a0e0841507dcc3a07d421f8658035081e11600841f705d81f60819a7e082c1ea060420705d94e260c41f705d904506bc1ae05da38e5aa41eb44e8035027c17607a96aa05d81ea370817607a998e02792c640b41eb52680c202781ea626a19602d41eb0309345057d13a02d409f04d81f6030815e05d809e04181f603099ce3f081360b98206078838a6269b6a86581ea656420707d80c207ec1368e3904107dc176) (ReplayFast.packedGroup 6 0x62850a08a40d73fb80ee08240872468569014c0da074805221983b6040405301480c200782ee02880d645982e602140d700780c2095825e2a18301021c0a2030801e459827a3a7805202782da0278f22030801e0bb8bde0938d6203b8c627a0808601180d63aa801615683ca0a2818a04142db030801e459827a01482ee2f780ce09394ae021a5220b340872e794ae0b381be86240530b6801e3e986ba01480850bccd6600542d330c90210b3c01e05442bb02383090adcd3e48542b34858d4634f9249083c20e03842af0a2827d049c1262aa846d07ac80e040417b0af801e05f4157188874d052d1f204641071598221040c24e03b814a04081ea05e809e0558bde52b810629e80ea06042ab06186390a7c29200341eb05581ea00580d609341eb0a280ce003c0ee00341d306ea3b1068e022396a095052c1ea055814a068838205541a30e28331055c09a05540f327b8b0a2f58c8902fc1ba02f400f061800d03ac1861b840db17190d203a40870b280da03c81d202181a2015428f347828108bc28e0708221003c22e0034227089800d042c10a0034187061800d0a4c49a003428f2c6800d03dc0f600341c3070800d06ec1ba003428b113800d06cc1b200341b706d800d06fc1be00341a3068800d036c0da00340f303c800d069c1a600342871b98679059c9be05940c726f80c50a0ca0e279427f2838d95008ca6a0084273298802108dc9ce008421f2748021072ca4e008410b042802106acd7600841932958021057ca5200841570cb80c25c0414b59282a9047c36e030970d040c272030997d014c052100403b110884900dc0a2030801e0a688761488291007c03600e80c2026801e0478101007c01e04bc866028410304b836d007c01e00e80c20408382052410300380c22c68231007c102007411f14f800d040c00e00d803a14f8365007c036030811e055815e0aa8102007415f00380a20a1800e0558b1a0604157003803a03081561d7836d055c03600e812f0e08365047c09a04780a221d8382166411f028803614e41032c3a522956818100dc10200e80c204c838644e80360df836a04781066f192f2857812e052c09a0db412f40589ba0038b2604b8181047c3b6007405b0308059040e38e003405b09f885e09c403b0038b2600e925a016403b00e80eb0a3800d006c01a03a9e1e11c9f8503ac45a18940ab464a0f22c28021016c09e2c9875e2b1857e00e8e3a0308406007841204b815e061815615e82363098a7e01980aa0058d6603a89d20b7805903ac02236580af2c2a0e1016c4260578bf22739186034805a0bf84fa0a79f3900ec1ea01c80a2030803a02b88660aa40af44e801e2b1857e93f85c6027802287e8d622c2800e2c981860d39ecd00ec5c60278072028909244e802203a800d00cc102003401f030801e00c80ae00e814a02780d2003811e02881ee02684f5047c75e865802201c809e030811d052c00e1d7814905ec75a003414b00c8bf61d5865d00ec0ae00c801e030913a008809a052809e171803a0e0834647f92fa272865e08c94262c6836d00ec5c615f80c20fe828a14a948e028853a1408fb23bb86420058b328dd80960a083ca0d9800e2c681aa1138afa152803a0f4411f047828a14aa44a939414b44e801e3d6809a02b80320478022030828a46a8366936865d047c382072865d02bc36a171809e42480a241d856100cc00e15f80c244e8b26259875a8448756087802208280d202782e605e8b9a2e9840e047812e1048c46163803206189ba6799ada167835502ac4121138591007d13a064800e030814a02b83e60da802215f816a8e3809e02a835a2f58d621038d2219289ee2c291e2442801634d8f6e2368a320338eaa26e93fa007a37615684e1052c0a2064800e44e814a0a3cb260604287171809e4248439064c1921d78465064c0c206483820d4426f39a8e4a80a4223088800d08ac7424498749086d65a2888a2e7944207802a0022899e59072c56e03084f505ed0b605e415f0e883aa00040a3003875a00381ca44e803614680a2030800e2c98231028c5820c7809a5c6838a146800e8e3851e057991e6da92c645f81ba65785765cd908e2cc849a0088b2a08a80a2089415f0c7809a5c6800e0e2851a8e3851e15f815e15d855e081875a02742073d684b21be8205057c31e026971a0e2815e14642130029299083c3ca11141db12b81d9079cc0200841db143812503fc0fe0c341c71378016065c46a0dc848211f9e19064d88203082c1045c4d2045417b358809d05dc2120434173965828641b416325ba0ad054d9120308375050cdbe030840504cc96600340ff0af83820a440ef2c9800d038c49643b846d02fc21a00340b71aa800d028c20e0b381720388036060409b1d7800d021c2ce0f8407744e80fd019de82066405f1418ac1003c05e1bb800e0e4806621d8311019c05e01d800e019805e0718162162400f01781c6019809a0e6840a488a5b21d490a23f19212))) (q (q (ReplayFast.packedGroup 6 0x3a84120308dd201a40130a48011002cd0a05581920029215004c0ee030802e0158012020810e78a4013030805600b845603b8056044805a039801200b80c20238cb210c812611481e203c80b292d80c20768412110851209185c628f408f03b80e600b845200481e201680c207683a60cf808e02c82021128b3e2f080fe0b7408f2ee8baa356808d016c05600b80c2065401303b8056044802e03080d20048aaa02d401300b805601680d210d845203b80e6024815e0048119024c0ee01580e600b84520168cb203080d210c80f23558d5a2f08126030851208e824a02440f30308b421448125034c0c2115405b015802e030805a115408f2f08a420708afd016c0c203b805603981da0e9811204b80f20b9842e01b405701680ee4968056060405b03b802e114827e0728c61015c02e114805603b80e6010c0423184057171827e087402f03b80e603081da015808e18c938a18f852e00581061338082064a27600b805a03483ee0488095034cb362d980d20458d7a6b180fa1cf4117080943a1d9813d041c0560308115023c0ee039813202380823eb408f041808e3eb410703b80c2125846e136861208840931cf809103ec24a7a686a5016cb5e2d880d5015c0ee030810e04b810601683a603b80e603081da005842210782022cf80fa050812612a805604d823e3fc414303081da0e984220808b3e125846e12a844204da5de09d413703586a6178873e0254107030810604bc606049410703b80c2041810f023808211b860a08841070e983b903fc4aa04940fb0308ea23a582d61d08095016c3a603b80e603081da22280fa005841a10880f2016821615140fb03e842200540fb22283a603b80e603081da08080f2005841a10784ee110883a08586ce0ae846d03cc26209640e73458d0a04440df00a8e120124093024809502dc0b611b40d71ca874a025401b0508019034c28e3be801d032c33e09886f9030c0ee01940bb44090fa873a20213f83c501dc10e0868205000c00201d40270008025029c002073407f000807d025c0020af408b0008531021c00214940730008f91016c00211d40070008005012c0020e34047000832900ec0020c84033000831900ac0020ba402300082c5002c00a0a2801e0089ac60028d7a044844606181de460844212e402300881862b0402300280220a28039008c03234f8d464928cb2002802a32b82e200784c200880020af80a20278446165871621b909293f85261bea10500cc06600c404316f8be20a0403b061849500cc0020af872a000800a0af80320258c9200a82420a582a607e80e6135403332c842a010400b00081862b0a2160af80461ca8046002803a3ce801600781862b0a21601a803232c8c9a00aa5a23c48b5e27882362ae8a82012846247c814a1698055012c5de03240470618ac232c8c9a00781f60618ac2025803a32681e20028cae0f7400b000803a0af81862b0a216326802a06a800a49f80961ba81e29769e9a0b780f9002c002351803a3ce82be0618ac28858cb2326801e2ae8a821ca8f122789366002809100ec002005801e02882be6b1809e3ac87da3598fbe82a40332b0a2161254023809826e393a01d007c16a03b841206180ea0b480220a4801d008c0ee0aa841203a82d2061918205a80720508e3a02680220a2801f007800d008c0020af85a20278016359a0a631d827e08d401f00082be12593ca0fd8032168a0a1004c1e62fb8281002c02a09282de89f40030028002040807204b400b00081020c9813200480c2111805a2178c523f080a62cb8c46026830e00292264768a7203b80e9002c0c20048132000810221780a6111841241490163aa89ba0b480ee2ab400304c801200780c203580fe0288072104804a14d836a3aa90b602780d28699746311800205e827a38c82662158f224b880460be934e210870e3578d620bb801616f81ae03780220b2811219f8bb6129400304c80fe028853642d80d2311809e004804a5d1a1a63aa80723f48412035802a0308442021856a00e80022438c2e30d833a0ec855203c84e6002808a38b841e18d80ba16f8bfa35884fa13a81fd03fc0d6004801e030809a21d817e04d830d035c09a004801e03080d60638072028887605f854603f40d704c801200780c20da80d60c0817a09e82ee21d80a214d90b62dc809d035c13211080d6028804a14d800242d91b9035c0c200488760c380d6041413702181070e08539036c0da02840f30758211036c1360da405329e91821228ab20208281004c0ee00440372478165004de82004805200d84120aa81860a4819a125403731880127a08bf6034809e31a907603080a208c841621981ee04080360b04053026801e030829a0e082ed004c01e030805203b8186093820a2b080724a680da00489ba09e82ce03c809d036c29206e8225014c0ee014801e0309e8203580a230e816a31aa5160938c620b9809e4048ba603681ba06f82fa05082ee4b482cd036c16e0a48226) (ReplayFast.packedGroup 5 0x208041003c18600e8182061803a082818600e80a209380120038032088804604080222168029011c19e015848a14382623f79ab60118252013857212f8845013c46e07182b60f686c60a840473f7819e015848a14382626ad80c62a580c211b81c634f8b3a0f6a24e20c8f8e3a940230678056122850e00e880615980c252985d60308806028844621683ca008807e0ad88be0134033061819e015848a143800e00e80a2093801200c846e030857252988461758102024885a00a802222f84460f2807e1c7a03500cc186089824e06180120519e82014a29d003c186004800e015848a143803a067824e31780da1718b9a0278d62011846e03085725298d3200c84a1011c24e171809e358800e3178b9a061803a036801201584be01186162a58a7a00cc03202ca0ea2c28089011c5c6061803a036819e015848a1438262093801201b84a205c827e89380e60fc818d003d056003403b1048055003d04a0618012015800e29e924a2ac8baa00e80c211b403f0d9838a047400f061801200f846e0308ab22a0800d00fc48a4128186004803e04e800f003a29e089403f09381860048a9600e8b360a080828c3822100ec82a0564037030805d00cc03e32f8d3e0f68dba01a8ac1009c5c606040130538036027809a0a4818602d8dda10480da01d80ce004804603084be15c94a601e8d320098846212888a247873210ba37616d80b20298d62058402712f841203680a20278102111885a0f2803a01280162f78d66009808610b803252b85b5021e0ae7fd9056203a085011c0120a4818616c8225004c0b610480da028848a0a481860678542026809e00d801201b94a61be892a0ef85d60408446216803a01187c602180e2089408702783ca0bc808d01dc0b610480da1228292061819e1508036088822e02f81a601d801201b94a61be83be175861e083826901dc61a18a85b2030857205d94a601d884607a407b3098ab100dc14e01e80361318fbd00dc18601e80c22ac8a7a529857202d84be10480da0a480a208881b203283ca0f38096111886e2118036012808618a842e02a40cb343827e35185be09c407b0a4818606780b61438d02104846e12a829e03980ca026807a3e39e8245b9256893810901ec0d60a1807a02580d25a28305039c09a49e8c5e16d8bf609fa24e03d9256034d3ea03540b70618292015c0562b0406b030806902cc5da819409334f84c6485408f068a0a5016ca0206d8af5015c0c2125402f)) (q (ReplayFast.packedGroup 3 0x12d8d6a7e7a00a7b3806201c812a21b885a02e4007008800e09381860048ac2002828a0058d6a000801a3fb80ea00782d200b86e63aa8ee2201809e29d92b613c80327b3800647485c100ccb0a054875207c837d006c012093800e008800a061828a000801635a8036028801a00acb0a026820a00f401b8379ece7e78dde001886e0188775000c01635a8002037804a38e80ad002c00e0a281862b08d0a008800e0938012005827e0ad921600d8d4a00285c60064023061929a008800e0938d020a282b1008c00e0618a7a2ac929a345802201680668eb828a00585f61184023) (ReplayFast.packedGroup 1 0xee0008006003824e0ab84120094003008800e0938012002828a000400b0018412008824e00a8006003824e061828a10480a20058036))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z691:=zu 13 0 [5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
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
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u30 (zu 61 0 [57,45,29] (by decide)) 30),(zp false [20,33,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z941,(zp true [14,41] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1439,(zp true [11,26,61] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z184,(zb 5 2 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z184⟩,⟨Z1068,(zp true [38,62] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1606,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1606,Z1606⟩,⟨bk113.1.2.2.1.1,(zp true [26,41,62] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z386,(zb 33 5 (by decide)),Z386,Z386⟩,⟨Z1184,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22),Z1184,Z1184⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2782 u120 120),(zp false [3,9,51] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,(zb 62 5 (by decide)),Z593,Z593⟩,⟨(R u30 Z1314 30),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2048 u111 111),(zp true [19,25,59] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2993,(zp false [9,17,30] [] 0 0 (by decide)),Z2993,Z2993⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z984,(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),Z984,Z984⟩,⟨(R Z1515 u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.1.2.2.2.1,(zp true [22,31,35] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 14 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1124,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z1124,Z1124⟩,⟨Z1622,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1622,Z1622⟩,⟨bk113.2.1.2.2.1,(zp true [28,59,61] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 42 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1200,(R (zp true [7,22,61] [] 0 0 (by decide)) u8 8),Z1200,Z1200⟩,⟨Z1867,(zp true [14,25,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2841 56),(zp false [3,18,63] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [19,35,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zu 63 0 [62,61,31] (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1001,(zp true [26,28] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u30 (R Z1544 u22 22) 30),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨bk49.1.1.2.1.2.1,(zp true [25,26,41] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u102 Z286 102),(zb 20 3 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1149,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u78 78),Z1149,Z1149⟩,⟨(R u16 Z1642 16),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2669,(zp true [35,41,59] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z495,(m.conC 3 (by decide)),Z495,Z495⟩,⟨(R Z1249 u120 120),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp true [14,31,61] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2865 56),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z778 16),(zp true [11,38] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1403,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z1403,Z1403⟩,⟨bk43.2.1.1.1.1,(R (zp true [21,25,28] [] 0 0 (by decide)) u22 22),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3078,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R u112 (zu 63 1 [59,47,31] (by decide)) 112),(zp false [30,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1028,(zp true [31,38] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨Z1587,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk113.1.1.2.2.2.2,(zp true [25,41,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z336,(zb 29 0 (by decide)),Z336,Z336⟩,⟨Z1165,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z1165,Z1165⟩,⟨(R Z1754 u38 38),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(m.conC 8 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1292,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z1292,Z1292⟩,⟨(R (R u102 Z1995 102) u110 110),(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2970,(zp false [5,9,51] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z907,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1422,(zp true [11,22,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,23,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 61 1 [63,57,53] (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z960,(R (zp true [19,21] [32] 0 0 (by decide)) u22 22),Z960,Z960⟩,⟨(R u30 Z1471 30),(zp true [11,28,38] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk45.1.2.2.1.1,(zp true [22,25,26] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 6 2 (by decide)),Z189,Z189⟩,⟨Z1076,(zp true [59,61] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨Z1610,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z395,(zb 35 4 (by decide)),Z395,Z395⟩,⟨Z1188,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22),Z1188,Z1188⟩,⟨Z1838,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1838,Z1838⟩,⟨(R u56 Z2797 56),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u30 Z1319 30),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u102 Z2079 102),(zp true [19,26,62] [] 0 0 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2997,(zp false [9,20,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 62 1 [63,58,30] (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z989,(R (zp true [21,62] [32] 0 1 (by decide)) u22 22),Z989,Z989⟩,⟨(R u30 Z1520 30),(zp true [11,38,59] [] 0 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [22,31,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 17 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1131,(R (zp true [7,11,61] [] 0 0 (by decide)) u8 8),Z1131,Z1131⟩,⟨(R u30 Z1626 30),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨bk113.2.1.1.1.2.2,(zp true [31,35,61] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z455,(m.conC 4 (by decide)),Z455,Z455⟩,⟨(R u56 Z1219 56),(R (zp true [7,25,31] [] 0 0 (by decide)) u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1878,(zp true [14,26,31] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u56 Z2846 56),(zp false [3,20,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u30 Z688 30),(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1361,(zp true [11,14,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2177,(zp true [19,59,61] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u56 (zu 63 0 [61,59,55] (by decide)) 56),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z1005,(zp true [26,61] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1574,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨bk49.1.2.1.1.2.1,(zp true [25,28,31] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z300,(zb 24 0 (by decide)),Z300,Z300⟩,⟨Z1153,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z1153,Z1153⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2677 u120 120),(zp true [38,61,62] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z505,(zb 55 3 (by decide)),Z505,Z505⟩,⟨(R Z1253 u120 120),(R (zp true [7,28,59] [] 0 0 (by decide)) u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u102 Z1973 102),(zp true [14,38,41] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1409 u92 92),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3092,(zp false [17,30,57] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z156,(zb 0 1 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z156⟩,⟨(R Z1037 u92 92),(zp true [31,59] [32] 0 1 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1591,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1591,Z1591⟩,⟨bk113.1.1.1.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z344,(zb 29 4 (by decide)),Z344,Z344⟩,⟨Z1172,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z1172,Z1172⟩,⟨(R u102 Z1770 102),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨bk113.2.1.2.2.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1301,(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),Z1301,Z1301⟩,⟨Z2020,(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),Z2020,Z2020⟩,⟨Z2978,(zp false [5,39,54] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z922,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z922,Z922⟩,⟨Z1426,(zp true [11,25,28] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk43.2.1.2.1.1,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z969,(zp true [19,61] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1504,(zp true [11,28,62] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(zp true [22,26,28] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z193,(zb 9 3 (by decide)),Z193,Z193⟩,⟨Z1083,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z1083,Z1083⟩,⟨Z1614,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1614,Z1614⟩,⟨bk113.1.2.2.2.2.2,(zp true [28,31,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z402,(zb 38 4 (by decide)),Z402,Z402⟩,⟨Z1192,(R (zp true [7,22,25] [] 0 0 (by decide)) u8 8),Z1192,Z1192⟩,⟨Z1849,(zp true [14,22,28] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2830,(zp false [3,17,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,25] [16] 0 0 (by decide)) u8 8),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u30 Z1324 30),(zp true [11,14,19] [] 0 0 (by decide)),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u102 Z2088 102),(zp true [19,31,35] [] 0 0 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),(zp false [23,51,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(zp true [22,31] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R u30 Z1526 30),(zp true [11,41,62] [] 0 0 (by decide)),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp true [22,35,61] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(zb 17 5 (by decide)),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u22 22) u78 78),Z1140,Z1140⟩,⟨(R u16 Z1631 16),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2645 56),(zp true [31,38,61] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z475,(zb 51 0 (by decide)),Z475,Z475⟩,⟨Z1230,(R (zp true [7,25,61] [] 0 0 (by decide)) u8 8),Z1230,Z1230⟩,⟨Z1885,(zp true [14,28,31] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2853 56),(zp false [3,23,30] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,(R (zp true [11,21] [16] 1 0 (by decide)) u22 22),Z750,Z750⟩,⟨Z1383,(zp true [11,19,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2196,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z2196,Z2196⟩,⟨Z3065,(zp false [17,20,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z88,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z88⟩,⟨Z1009,(zp true [28,31] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1578,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk113.1.1.1.2.2.2,(zp true [25,31,35] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z328,(zb 26 0 (by decide)),Z328,Z328⟩,⟨Z1157,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z1157,Z1157⟩,⟨(R (R Z1676 u80 80) u92 92),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z509,(zb 57 1 (by decide)),Z509,Z509⟩,⟨Z1276,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),Z1276,Z1276⟩,⟨(R u102 Z1981 102),(zp true [14,41,62] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1414,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z1414,Z1414⟩,⟨bk107.2.1.1.1.1,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3102 u92 92),(zp false [17,39,53] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z174,(m.conC 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z174⟩,⟨Z1042,(zp true [31,62] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1595,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u78 78),Z1595,Z1595⟩,⟨bk49.1.2.2.1.1,(zp true [26,31,38] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z348,(zb 30 3 (by decide)),Z348,Z348⟩,⟨Z1176,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1176,Z1176⟩,⟨(R u102 Z1775 102),(zp true [14,19,31] [] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R (R Z2759 u22 22) u38 38),(zp false [51,63] [40] 0 0 (by decide)),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z559,(m.conC 7 (by decide)),Z559,Z559⟩,⟨Z1306,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1306,Z1306⟩,⟨Z2032,(zp true [19,22,35] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2985,(zp false [6,23,51] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z927,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z927,Z927⟩,⟨Z1430,(zp true [11,25,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zl 62 0 [63,60,58,54,46] (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z980,(R (zp true [21,28] [32] 0 1 (by decide)) u22 22),Z980,Z980⟩,⟨Z1509,(zp true [11,31,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(zp true [22,28,31] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 11 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1091,(R (zp true [7,11,25] [] 0 0 (by decide)) u8 8),Z1091,Z1091⟩,⟨Z1618,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨bk49.2.1.2.1.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 41 4 (by decide)),Z406,Z406⟩,⟨Z1196,(R (zp true [7,22,35] [] 0 0 (by decide)) u8 8),Z1196,Z1196⟩,⟨Z1858,(zp true [14,25,26] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2835 u120 120),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1342,(zp true [11,14,26] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [19,31,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,30,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z997,(zp true [25,38] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R u30 Z1535 30),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨bk49.1.1.1.1.2.2,(zp true [22,59,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z276,(zb 18 3 (by decide)),Z276,Z276⟩,⟨(R Z1145 u94 94),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u30 (R u16 Z1637 16) 30),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨Z2652,(zp true [31,41,62] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z484,(zb 53 1 (by decide)),Z484,Z484⟩,⟨Z1238,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1238,Z1238⟩,⟨Z1890,(zp true [14,31,35] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2859 56),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,31] [16] 1 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1397,(zp true [11,19,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R Z2204 u110 110),(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3074,(zp false [17,24,30] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z1021,(zp true [28,59] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1583,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk113.1.1.2.2.1,(zp true [25,31,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z332,(zb 27 0 (by decide)),Z332,Z332⟩,⟨Z1161,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z1161,Z1161⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,27] [40] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 2 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1284,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),Z1284,Z1284⟩,⟨(R (R u102 Z1991 102) u110 110),(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2959,(zp false [3,51,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z898,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),Z898,Z898⟩,⟨Z1418,(zp true [11,22,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.1.1,(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z178,(m.conC 11 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z178⟩,⟨(R Z1063 u22 22),(zp true [35,62] [32] 0 1 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1602,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1602,Z1602⟩,⟨bk49.1.2.2.1.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z352,(zb 33 1 (by decide)),Z352,Z352⟩,⟨Z1180,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1180,Z1180⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u102 Z2777 102),(zp false [3,5,63] [] 0 0 (by decide)),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u16 Z576 16),(zb 62 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1310,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z1310,Z1310⟩,⟨(R Z2043 u111 111),(zp true [19,22,62] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2989,(zp false [6,51,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z932,(zp true [14,31] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1434,(zp true [11,26,35] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R u30 Z3165 30),(zp false [20,23,57] [] 0 0 (by decide)),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zl 61 0 [60,63,57,53,45] (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z957,(zp true [14,59] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1466,(zp true [11,26,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.2.1.1.1,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 5 3 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z185⟩,⟨Z1070,(zp true [41,59] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1607,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1607,Z1607⟩,⟨bk113.1.2.2.1.2.1,(zp true [26,59,61] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z389,(zb 35 0 (by decide)),Z389,Z389⟩,⟨Z1185,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22),Z1185,Z1185⟩,⟨bk107.1.2.1.1.1,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2787,(zp false [3,9,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z606,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),Z606,Z606⟩,⟨Z1315,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2049,(zp true [19,26,31] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2994,(zp false [9,17,57] [] 0 0 (by decide)),Z2994,Z2994⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zu 62 1 [63,60,54] (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z985,(R (zp true [21,59] [16] 1 0 (by decide)) u22 22),Z985,Z985⟩,⟨(R Z1516 u94 94),(zp true [11,35,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.2.1.2.2,(zp true [22,31,38] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 14 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1125,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z1125,Z1125⟩,⟨Z1623,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1623,Z1623⟩,⟨bk113.2.1.2.1.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 44 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1201,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z1201,Z1201⟩,⟨Z1873,(zp true [14,25,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2842 56),(zp false [3,20,23] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2155,(zp true [19,38,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u56 (zu 63 0 [62,59,55] (by decide)) 56),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z1002,(zp true [26,31] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨(R u30 (R Z1545 u22 22) 30),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨bk49.1.1.2.1.2.2,(zp true [25,26,59] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u102 Z289 102),(zb 22 3 (by decide)),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1150,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u78 78),Z1150,Z1150⟩,⟨Z1643,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1643,Z1643⟩,⟨Z2670,(zp true [35,41,62] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z499,(zb 55 0 (by decide)),Z499,Z499⟩,⟨(R Z1250 u120 120),(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,31,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2866 56),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z780 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1404,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z1404,Z1404⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3080,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120),(zp false [30,39,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1031,(zp true [31,38] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1588,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨bk113.1.1.2.2.2.1,(zp true [25,61,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z340,(zb 29 1 (by decide)),Z340,Z340⟩,⟨Z1166,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22),Z1166,Z1166⟩,⟨Z1755,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 59 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1293,(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),Z1293,Z1293⟩,⟨Z1996,(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22),Z1996,Z1996⟩,⟨Z2971,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R Z908 u22 22),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1423,(zp true [11,22,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2242,(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),Z2242,Z2242⟩,⟨bk109.2.2.2.1.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110),(zp false [20,53,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z962,(zp true [19,22] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u30 Z1474 30),(zp true [11,28,41] [] 0 0 (by decide)),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨bk45.1.2.2.1.2.1,(zp true [22,25,31] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z190,(zb 9 0 (by decide)),Z190,Z190⟩,⟨Z1077,(zp true [61,62] [16] 1 0 (by decide)),Z1077,Z1077⟩,⟨Z1611,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1611,Z1611⟩,⟨bk113.1.2.2.2.1,(zp true [28,31,41] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z398,(zb 38 0 (by decide)),Z398,Z398⟩,⟨Z1189,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22),Z1189,Z1189⟩,⟨Z1840,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1840,Z1840⟩,⟨Z2807,(zp false [3,17,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1320 30),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u112 Z2080 112),(zp true [19,28,31] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2998,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 62 1 [63,54,30] (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z990,(zp true [22,25] [32] 0 1 (by decide)),Z990,Z990⟩,⟨(R u30 Z1522 30),(zp true [11,38,62] [] 0 0 (by decide)),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [22,31,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z244,(zb 17 2 (by decide)),Z244,Z244⟩,⟨Z1133,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z1133,Z1133⟩,⟨(R u30 (R u16 Z1628 16) 30),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨bk113.2.1.1.2.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z459,(m.conC 10 (by decide)),Z459,Z459⟩,⟨(R (R Z1222 u8 8) u22 22),(R (zp true [7,25,35] [] 0 0 (by decide)) u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1879,(zp true [14,26,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2847 56),(zp false [3,20,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u30 Z691 30),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1362,(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),Z1362,Z1362⟩,⟨Z2178,(zp true [19,59,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3047,(zp false [17,18,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 63 0 [61,59,31] (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z1006,(zp true [26,62] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1575,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(zp true [25,28,59] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,(zb 24 1 (by decide)),Z320,Z320⟩,⟨Z1154,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22),Z1154,Z1154⟩,⟨(R (R Z1673 u92 92) u94 94),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2679 u120 120),(zp true [41,59,61] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 9 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1254,(R (zp true [7,28,61] [] 0 0 (by decide)) u8 8),Z1254,Z1254⟩,⟨(R u102 Z1975 102),(zp true [14,38,62] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1410 u92 92),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3095,(zp false [17,30,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z161,(m.conC 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z161⟩,⟨(R Z1039 u92 92),(zp true [31,61] [16] 1 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1592,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1592,Z1592⟩,⟨(R u113 Z2521 113),(zp true [26,28,61] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z345,(zb 29 5 (by decide)),Z345,Z345⟩,⟨Z1173,(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),Z1173,Z1173⟩,⟨Z1771,(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),Z1771,Z1771⟩,⟨Z2731,(zp false [30,53] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1302,(R (zp true [7,41,61] [] 0 0 (by decide)) u8 8),Z1302,Z1302⟩,⟨Z2021,(R (zp true [19,21,61] [] 0 0 (by decide)) u22 22),Z2021,Z2021⟩,⟨Z2979,(zp false [5,51,63] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z923,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1427,(zp true [11,25,31] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z970,(R (zp true [21,22] [16] 1 0 (by decide)) u22 22),Z970,Z970⟩,⟨Z1505,(zp true [11,31,35] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.1.2.2.2,(zp true [22,26,31] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 9 4 (by decide)),Z194,Z194⟩,⟨Z1088,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),Z1088,Z1088⟩,⟨Z1615,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨bk113.1.2.1.2.1,(zp true [28,35,41] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z403 u80 80),(zb 41 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1193,(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),Z1193,Z1193⟩,⟨Z1850,(zp true [14,22,31] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2831,(zp false [3,18,20] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,25] [16] 1 0 (by decide)) u8 8),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u30 Z1325 30),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u112 (R u102 Z2090 102) 112),(zp true [19,31,38] [] 0 0 (by decide)),(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),(zp false [23,51,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z994,(zp true [22,61] [32] 0 1 (by decide)),Z994,Z994⟩,⟨(R u30 Z1529 30),(zp true [11,59,61] [] 0 0 (by decide)),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp true [22,38,59] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(zb 18 0 (by decide)),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1142 u94 94),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1632,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1632,Z1632⟩,⟨(R u56 Z2646 56),(zp true [31,38,62] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z478,(zb 51 1 (by decide)),Z478,Z478⟩,⟨Z1232,(R (zp true [7,25,62] [] 0 0 (by decide)) u8 8),Z1232,Z1232⟩,⟨Z1886,(zp true [14,28,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2855 56),(zp false [3,23,39] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z764,(zp true [11,26] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1384,(zp true [11,19,31] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2201,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z2201,Z2201⟩,⟨Z3067,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zu 63 1 [62,61,31] (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z1016,(zp true [28,35] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1579,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1579,Z1579⟩,⟨bk113.1.1.1.1.2.2,(zp true [25,31,41] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z329,(zb 26 2 (by decide)),Z329,Z329⟩,⟨Z1158,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z1158,Z1158⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 57 2 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1278,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1278,Z1278⟩,⟨(R u102 Z1982 102),(zp true [14,59,61] [] 0 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2942,(zp false [3,39,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1415,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),Z1415,Z1415⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3103 u92 92),(zp false [17,39,54] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z175,(m.conC 5 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z175⟩,⟨Z1056,(zp true [35,38] [32] 0 1 (by decide)),Z1056,Z1056⟩,⟨Z1599,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1599,Z1599⟩,⟨bk49.1.2.1.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z349,(m.conC 5 (by decide)),Z349,Z349⟩,⟨Z1177,(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),Z1177,Z1177⟩,⟨Z1781,(zp true [14,19,35] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u102 Z2768 102),(zp false [54,57] [40] 1 0 (by decide)),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z565,(zb 61 4 (by decide)),Z565,Z565⟩,⟨Z1307,(R (zp true [7,61,62] [] 0 0 (by decide)) u8 8),Z1307,Z1307⟩,⟨Z2035,(zp true [19,22,41] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2986,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z929,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1431,(zp true [11,25,61] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zl 62 0 [63,60,58,46,30] (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z981,(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),Z981,Z981⟩,⟨Z1510,(zp true [11,31,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.1.1.2,(zp true [22,28,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 11 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1093,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z1093,Z1093⟩,⟨Z1619,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1619,Z1619⟩,⟨bk49.2.1.1.2.2.2,(zp true [28,41,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 41 5 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1197,(R (zp true [7,22,38] [] 0 0 (by decide)) u8 8),Z1197,Z1197⟩,⟨Z1862,(zp true [14,25,28] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2836 u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1343,(zp true [11,14,28] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [19,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.sepC 63 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z998,(zp true [25,62] [16] 1 0 (by decide)),Z998,Z998⟩,⟨(R u30 Z1538 30),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨bk49.1.1.1.2.1,(zp true [22,59,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u102 Z277 102),(zb 20 0 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1146 u94 94),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u30 Z1638 30),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨Z2662,(zp true [31,59,61] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z485,(zb 53 2 (by decide)),Z485,Z485⟩,⟨Z1239,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1239,Z1239⟩,⟨bk45.1.2.1.1.2.1,(zp true [14,31,38] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u56 Z2861 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,31] [32] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1398,(zp true [11,19,61] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2205,(R (zp true [21,22,61] [] 0 0 (by decide)) u22 22),Z2205,Z2205⟩,⟨Z3075,(zp false [17,24,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R u112 (zu 63 1 [61,59,47] (by decide)) 112),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1022,(zp true [28,61] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1584,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk113.1.1.2.1.2.1,(zp true [25,35,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z333,(zb 27 1 (by decide)),Z333,Z333⟩,⟨Z1162,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z1162,Z1162⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 59 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1286,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1286,Z1286⟩,⟨(R u102 Z1992 102),(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2962,(zp false [3,51,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1419,(zp true [11,22,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z179,(m.conC 6 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z179⟩,⟨(R Z1064 u22 22),(zp true [38,41] [32] 0 1 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1603,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1603,Z1603⟩,⟨bk49.1.2.2.2.2.2,(zp true [26,35,41] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z380,(zb 33 2 (by decide)),Z380,Z380⟩,⟨Z1181,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u22 22),Z1181,Z1181⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2778,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z577 16),(zb 62 2 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1311,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R Z2044 u111 111),(zp true [19,25,31] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2990,(zp false [6,53,63] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z933,(zp true [14,31] [32] 0 1 (by decide)),Z933,Z933⟩,⟨Z1435,(zp true [11,26,38] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R u30 Z3171 30),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 61 1 [60,63,57] (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z958,(zp true [14,61] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u30 Z1467 30),(zp true [11,28,31] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z186,(zb 5 4 (by decide)),Z186,Z186⟩,⟨Z1071,(zp true [41,61] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨Z1608,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1608,Z1608⟩,⟨bk113.1.2.1.2.2.2,(zp true [26,61,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z391,(zb 35 2 (by decide)),Z391,Z391⟩,⟨Z1186,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22),Z1186,Z1186⟩,⟨Z1833,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1833,Z1833⟩,⟨(R u56 Z2795 56),(zp false [3,17,18] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [7,13] [16] 1 0 (by decide)) u8 8) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1316,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R u56 Z2055 56),(zp true [19,26,41] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2995,(zp false [9,18,23] [] 0 0 (by decide)),Z2995,Z2995⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 62 1 [63,60,30] (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z986,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),Z986,Z986⟩,⟨(R Z1517 u94 94),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.2.1,(zp true [22,31,41] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 14 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1127,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z1127,Z1127⟩,⟨Z1624,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1624,Z1624⟩,⟨bk113.2.1.2.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 44 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u56 Z1208 56),(R (zp true [7,25,26] [] 0 0 (by decide)) u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1875,(zp true [14,25,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2843 56),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R (zp true [7,61] [16] 1 0 (by decide)) u8 8),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2175,(zp true [19,41,59] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zu 63 0 [62,59,31] (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z1003,(zp true [26,38] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1572,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk49.1.1.2.1.1,(zp true [25,26,61] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨(R u102 Z292 102),(zb 23 0 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1151,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u8 8) u78 78),Z1151,Z1151⟩,⟨(R u16 Z1644 16),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2675 u120 120),(zp true [38,41,59] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z500,(zb 55 1 (by decide)),Z500,Z500⟩,⟨(R Z1251 u120 120),(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1970 102),(zp true [14,35,41] [] 0 0 (by decide)),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2893,(zp false [3,30,33] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1407 u92 92),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3083,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 0 0 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1034,(zp true [31,41] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1589,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z341,(zb 29 2 (by decide)),Z341,Z341⟩,⟨Z1167,(R (zp true [7,19,22] [] 0 0 (by decide)) u8 8),Z1167,Z1167⟩,⟨(R Z1756 u38 38),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 59 4 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1296,(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),Z1296,Z1296⟩,⟨Z2012,(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22),Z2012,Z2012⟩,⟨Z2972,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2972,Z2972⟩⟩,⟨⟨Z920,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z920,Z920⟩,⟨Z1424,(zp true [11,22,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110),(zp false [20,54,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z967,(zp true [19,28] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1477,(zp true [11,28,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.1.2.2.1,(zp true [22,25,35] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z191,(zb 9 1 (by decide)),Z191,Z191⟩,⟨Z1078,(zp true [61,62] [32] 0 1 (by decide)),Z1078,Z1078⟩,⟨Z1612,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1612,Z1612⟩,⟨bk113.1.2.2.1.2.2,(zp true [28,31,59] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z400 u80 80),(zb 38 2 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1190,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22),Z1190,Z1190⟩,⟨Z1841,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1841,Z1841⟩,⟨Z2827,(zp false [3,17,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1321,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨(R u112 Z2084 112),(zp true [19,28,35] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2999,(zp false [9,24,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,(zu 62 1 [60,54,30] (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z35⟩,⟨Z991,(zp true [22,28] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u30 Z1523 30),(zp true [11,41,59] [] 0 0 (by decide)),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u112 Z2478 112),(zp true [22,35,41] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z247,(zb 17 3 (by decide)),Z247,Z247⟩,⟨Z1134,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u78 78),Z1134,Z1134⟩,⟨(R u30 Z1629 30),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u30 Z1629 30),(R u30 Z1629 30)⟩,⟨bk113.2.1.1.1.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z471,(zb 48 0 (by decide)),Z471,Z471⟩,⟨Z1228,(R (zp true [7,25,41] [] 0 0 (by decide)) u8 8),Z1228,Z1228⟩,⟨Z1882,(zp true [14,26,61] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2850 56),(zp false [3,20,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z724,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z724,Z724⟩,⟨Z1365,(zp true [11,19,22] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2179,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z2179,Z2179⟩,⟨Z3052,(zp false [17,18,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u56 (zu 63 0 [61,55,31] (by decide)) 56),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1007,(zp true [26,62] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1576,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨bk113.1.1.1.2.1,(zp true [25,28,61] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z321 u8 8),(zb 24 2 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1155,(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),Z1155,Z1155⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R Z2680 u120 120),(zp true [41,59,62] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(zb 55 4 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1255,(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),Z1255,Z1255⟩,⟨(R u102 Z1976 102),(zp true [14,41,59] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1411 u92 92),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3100 u92 92),(zp false [17,33,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z172,(m.conC 2 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z172⟩,⟨(R Z1040 u92 92),(zp true [31,61] [32] 0 1 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1593,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1593,Z1593⟩,⟨Z2522,(zp true [26,28,62] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z346,(zb 30 0 (by decide)),Z346,Z346⟩,⟨Z1174,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z1174,Z1174⟩,⟨Z1772,(zp true [14,19,25] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2734,(zp false [30,54] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 61 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1304,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1304,Z1304⟩,⟨Z2026,(R (zp true [19,21,62] [] 0 0 (by decide)) u22 22),Z2026,Z2026⟩,⟨Z2982,(zp false [5,57,63] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z924,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z924,Z924⟩,⟨Z1428,(zp true [11,25,35] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [21,31,62] [] 0 0 (by decide)) u22 22),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.sepC 62 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z971,(R (zp true [21,22] [32] 0 1 (by decide)) u22 22),Z971,Z971⟩,⟨Z1506,(zp true [11,31,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.1.1,(zp true [22,26,59] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 11 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1089,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22),Z1089,Z1089⟩,⟨Z1616,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨Z2574,(zp true [28,35,59] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z404 u80 80),(zb 41 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1194,(R (zp true [7,22,28] [] 0 0 (by decide)) u8 8),Z1194,Z1194⟩,⟨Z1853,(zp true [14,22,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2833,(zp false [3,18,23] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,28] [16] 1 0 (by decide)) u8 8),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u30 Z1326 30),(zp true [11,14,22] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u112 Z2093 112),(zp true [19,31,41] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z995,(zp true [25,28] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u30 Z1531 30),(zp true [11,59,62] [] 0 0 (by decide)),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp true [22,38,61] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(zb 18 1 (by decide)),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1143 u94 94),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1633 16),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2647 56),(zp true [31,41,59] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z480,(zb 51 3 (by decide)),Z480,Z480⟩,⟨Z1233,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z1233,Z1233⟩,⟨Z1888,(zp true [14,28,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2856 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z767,(zp true [11,28] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1385,(zp true [11,19,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2202 u110 110),(R (zp true [21,22,35] [] 0 0 (by decide)) u22 22),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3070,(zp false [17,23,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R u112 (zu 63 1 [62,59,47] (by decide)) 112),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z1018,(zp true [28,38] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1581,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk113.1.1.1.1.2.1,(zp true [25,31,59] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z330,(zb 26 4 (by decide)),Z330,Z330⟩,⟨Z1159,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z1159,Z1159⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.2.1.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 57 3 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1281,(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),Z1281,Z1281⟩,⟨(R u102 Z1988 102),(zp true [14,59,62] [] 0 0 (by decide)),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2946,(zp false [3,39,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1416,(zp true [11,22,26] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3104 u92 92),(zp false [17,51,63] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z176,(m.conC 9 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z176⟩,⟨Z1057,(zp true [35,41] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1600,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1600,Z1600⟩,⟨bk49.1.2.2.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z350,(m.conC 11 (by decide)),Z350,Z350⟩,⟨Z1178,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z1178,Z1178⟩,⟨Z1784,(zp true [14,19,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2769,(zp false [54,63] [40] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z570 16),(zb 62 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u30 Z1308 30),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2038,(zp true [19,22,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2987,(zp false [6,30,54] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z930,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z930,Z930⟩,⟨Z1432,(zp true [11,25,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3153,(zp false [18,53,63] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zl 62 0 [63,60,54,46,30] (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z982,(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),Z982,Z982⟩,⟨(R Z1513 u94 94),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp true [22,28,61] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 11 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1094,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z1094,Z1094⟩,⟨Z1620,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1620,Z1620⟩,⟨bk49.2.1.1.1.2.1,(zp true [28,41,61] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 42 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1198,(R (zp true [7,22,41] [] 0 0 (by decide)) u8 8),Z1198,Z1198⟩,⟨Z1863,(zp true [14,25,31] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2837 u120 120),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1353,(zp true [11,14,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [19,35,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,51,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 63 0 [62,61,59] (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z999,(zp true [25,62] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨bk49.1.1.1.2.2.1,(zp true [22,61,62] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R u102 Z283 102),(zb 20 1 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1147 u94 94),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u30 (R u16 Z1639 16) 30),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨Z2663,(zp true [31,59,62] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z488,(zb 53 3 (by decide)),Z488,Z488⟩,⟨Z1241,(R (zp true [7,26,61] [] 0 0 (by decide)) u8 8),Z1241,Z1241⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [14,31,41] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2862 56),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,31] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1399,(zp true [11,19,62] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R Z2206 u110 110),(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3076,(zp false [17,24,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zu 63 1 [61,59,31] (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1025,(zp true [28,62] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1585,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk113.1.1.2.1.1,(zp true [25,35,59] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z334,(zb 27 3 (by decide)),Z334,Z334⟩,⟨Z1163,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z1163,Z1163⟩,⟨Z1731,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1287,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z1287,Z1287⟩,⟨(R (R u102 Z1993 102) u110 110),(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2965,(zp false [3,53,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z905 u22 22),(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1420,(zp true [11,22,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z181,(zb 5 0 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z181⟩,⟨(R Z1065 u22 22),(zp true [38,59] [32] 0 1 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1604,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1604,Z1604⟩,⟨bk49.1.2.2.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z382,(zb 33 3 (by decide)),Z382,Z382⟩,⟨Z1182,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u22 22),Z1182,Z1182⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u102 Z2779 102),(zp false [3,6,39] [] 0 0 (by decide)),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u16 Z582 16),(zb 62 3 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u30 Z1312 30),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2046 u111 111),(zp true [19,25,35] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2991,(zp false [9,17,24] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z934,(zp true [14,35] [32] 0 1 (by decide)),Z934,Z934⟩,⟨Z1436,(zp true [11,26,41] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨(R u30 Z3173 30),(zp false [20,30,63] [] 0 0 (by decide)),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 61 1 [60,57,53] (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z959,(zp true [14,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u30 Z1468 30),(zp true [11,28,35] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk45.2.1.1.1.1,(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z187,(zb 6 0 (by decide)),Z187,Z187⟩,⟨Z1072,(zp true [41,62] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1609,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1609,Z1609⟩,⟨bk113.1.2.1.2.2.1,(zp true [28,31,35] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z392,(zb 35 3 (by decide)),Z392,Z392⟩,⟨Z1187,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22),Z1187,Z1187⟩,⟨Z1837,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1837,Z1837⟩,⟨(R u56 Z2796 56),(zp false [3,17,23] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u30 Z1318 30),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),(zp true [19,26,59] [] 0 0 (by decide)),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨Z2996,(zp false [9,18,63] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 62 1 [63,58,54] (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z988,(R (zp true [21,62] [16] 1 0 (by decide)) u22 22),Z988,Z988⟩,⟨Z1518,(zp true [11,38,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,31,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 17 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1128,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),Z1128,Z1128⟩,⟨Z1625,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1625,Z1625⟩,⟨bk113.2.1.1.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 44 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1210 56),(R (zp true [7,25,28] [] 0 0 (by decide)) u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1877,(zp true [14,26,28] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2844 56),(zp false [3,20,30] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R (zp true [7,61] [32] 0 1 (by decide)) u8 8),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1360,(zp true [11,14,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2176,(zp true [19,41,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z1004,(zp true [26,41] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1573,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1573,Z1573⟩,⟨bk49.1.1.2.2.2.2,(zp true [25,26,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 23 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1152,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u78 78),Z1152,Z1152⟩,⟨Z1660,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1660,Z1660⟩,⟨(R Z2676 u120 120),(zp true [38,41,62] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z501,(zb 55 2 (by decide)),Z501,Z501⟩,⟨(R Z1252 u120 120),(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 Z1972 102),(zp true [14,35,59] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨bk49.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z789 16),(zp true [11,61] [32] 0 1 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [21,25,59] [] 0 0 (by decide)) u22 22),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3089,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z141,(m.conC 0 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),Z141⟩,⟨(R Z1036 u92 92),(zp true [31,59] [16] 1 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1590,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk113.1.2.1.1.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z343,(zb 29 3 (by decide)),Z343,Z343⟩,⟨Z1168,(R (zp true [7,19,25] [] 0 0 (by decide)) u8 8),Z1168,Z1168⟩,⟨(R u102 Z1768 102),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk113.2.1.2.2.2.2,(zp false [30,51] [40] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 59 5 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1299,(R (zp true [7,38,61] [] 0 0 (by decide)) u8 8),Z1299,Z1299⟩,⟨Z2017,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z2017,Z2017⟩,⟨Z2975,(zp false [5,39,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z921,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1425,(zp true [11,25,26] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [21,31,41] [] 0 0 (by decide)) u22 22),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z968,(zp true [19,31] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1503,(zp true [11,28,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp true [22,25,61] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 9 2 (by decide)),Z192,Z192⟩,⟨Z1082,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u78 78),Z1082,Z1082⟩,⟨Z1613,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1613,Z1613⟩,⟨bk113.2.1.1.1.1,(zp true [28,31,61] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 38 3 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1191,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u22 22),Z1191,Z1191⟩,⟨Z1847,(zp true [14,22,26] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2828,(zp false [3,17,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,22] [32] 0 1 (by decide)) u8 8),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1322,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨(R u112 (R u102 Z2086 102) 112),(zp true [19,28,59] [] 0 0 (by decide)),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨bk43.2.2.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 62 1 [58,54,30] (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z992,(zp true [22,31] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R u30 Z1525 30),(zp true [11,41,61] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp true [22,35,59] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(zb 17 4 (by decide)),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1137,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u78 78),Z1137,Z1137⟩,⟨Z1630,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1630,Z1630⟩,⟨Z2628,(zp true [31,38,59] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z472,(zb 48 5 (by decide)),Z472,Z472⟩,⟨Z1229,(R (zp true [7,25,59] [] 0 0 (by decide)) u8 8),Z1229,Z1229⟩,⟨Z1884,(zp true [14,26,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2852 56),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,14] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1371,(zp true [11,19,26] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2195,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z2195,Z2195⟩,⟨Z3063,(zp false [17,18,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z87,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z87⟩,⟨Z1008,(zp true [28,31] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨Z1577,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk113.1.1.1.2.2.1,(zp true [25,28,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z326,(zb 24 3 (by decide)),Z326,Z326⟩,⟨Z1156,(R (zp true [7,14,25] [] 0 0 (by decide)) u8 8),Z1156,Z1156⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2681,(zp true [59,61,62] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),(zb 57 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1275,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z1275,Z1275⟩,⟨(R u102 Z1979 102),(zp true [14,41,61] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1412,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3101 u92 92),(zp false [17,39,51] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨Z173,(m.conC 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z173⟩,⟨(R Z1041 u92 92),(zp true [31,62] [16] 1 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1594,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u22 22) u78 78),Z1594,Z1594⟩,⟨bk49.1.2.1.2.2.2,(zp true [26,31,35] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z347,(zb 30 1 (by decide)),Z347,Z347⟩,⟨Z1175,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1175,Z1175⟩,⟨(R u102 Z1774 102),(zp true [14,19,28] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u56 Z2745 56),(zp false [51,54] [40] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1305,(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),Z1305,Z1305⟩,⟨Z2028,(zp true [19,22,31] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2984,(zp false [6,17,63] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z926,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z926,Z926⟩,⟨Z1429,(zp true [11,25,41] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk43.2.2.1.1.1,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 62 0 [63,54,30] (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z979,(R (zp true [21,28] [16] 1 0 (by decide)) u22 22),Z979,Z979⟩,⟨Z1507,(zp true [11,31,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.1,(zp true [22,26,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 11 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1090,(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),Z1090,Z1090⟩,⟨Z1617,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨Z2575,(zp true [28,38,41] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),(zb 41 3 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1195,(R (zp true [7,22,31] [] 0 0 (by decide)) u8 8),Z1195,Z1195⟩,⟨Z1856,(zp true [14,22,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2834 u120 120),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1341,(zp true [11,14,25] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [19,31,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),(zp false [23,54,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z996,(zp true [25,31] [16] 1 0 (by decide)),Z996,Z996⟩,⟨(R u30 Z1532 30),(zp true [11,61,62] [] 0 0 (by decide)),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp true [22,41,59] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(zb 18 2 (by decide)),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1144,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u78 78),Z1144,Z1144⟩,⟨(R u30 Z1636 30),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2648,(zp true [31,41,61] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z483,(zb 53 0 (by decide)),Z483,Z483⟩,⟨Z1235,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1235,Z1235⟩,⟨Z1889,(zp true [14,28,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2858 56),(zp false [3,24,39] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,31] [16] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1386,(zp true [11,19,41] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R Z2203 u110 110),(R (zp true [21,22,41] [] 0 0 (by decide)) u22 22),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3073,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zu 63 1 [62,59,31] (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z1019,(zp true [28,41] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1582,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk113.1.1.2.1.2.2,(zp true [25,31,61] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z331,(zb 26 5 (by decide)),Z331,Z331⟩,⟨Z1160,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z1160,Z1160⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z512,(zb 57 5 (by decide)),Z512,Z512⟩,⟨Z1283,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),Z1283,Z1283⟩,⟨(R (R u102 Z1990 102) u110 110),(zp true [14,61,62] [] 0 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2958,(zp false [3,39,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1417,(zp true [11,22,28] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3105,(zp false [17,53,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z177,(m.conC 10 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z177⟩,⟨Z1062,(zp true [35,61] [32] 0 1 (by decide)),Z1062,Z1062⟩,⟨Z1601,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1601,Z1601⟩,⟨bk49.1.2.2.1.2.2,(zp true [26,31,61] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z351,(zb 33 0 (by decide)),Z351,Z351⟩,⟨Z1179,(R (zp true [7,19,61] [] 0 0 (by decide)) u8 8),Z1179,Z1179⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,19,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u102 Z2770 102),(zp false [3,5,39] [] 0 0 (by decide)),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u16 Z571 16),(m.conC 6 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1309,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2041,(zp true [19,22,61] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2988,(zp false [6,39,54] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z931,(zp true [14,28] [32] 0 1 (by decide)),Z931,Z931⟩,⟨Z1433,(zp true [11,26,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.2.1.1,(R (zp true [21,35,62] [] 0 0 (by decide)) u22 22),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3158,(zp false [18,54,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zl 62 0 [63,58,54,46,30] (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z983,(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),Z983,Z983⟩,⟨(R Z1514 u94 94),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp true [22,28,62] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 14 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1122,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z1122,Z1122⟩,⟨Z1621,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1621,Z1621⟩,⟨bk113.2.1.2.1.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 42 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1199,(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),Z1199,Z1199⟩,⟨Z1866,(zp true [14,25,41] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2838 u120 120),(zp false [3,18,54] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [19,35,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u56 (zu 63 0 [62,61,55] (by decide)) 56),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z1000,(zp true [26,28] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨(R u30 (R Z1541 u22 22) 30),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨bk49.1.1.1.1.1,(zp true [25,26,31] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z285,(zb 20 2 (by decide)),Z285,Z285⟩,⟨Z1148,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u78 78),Z1148,Z1148⟩,⟨(R u30 (R u16 Z1641 16) 30),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2664,(zp true [31,61,62] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z489,(zb 53 4 (by decide)),Z489,Z489⟩,⟨Z1244,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1244,Z1244⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp true [14,31,59] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2864 56),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [11,35] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1400,(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),Z1400,Z1400⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3077,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R u112 (zu 63 1 [61,47,31] (by decide)) 112),(zp false [30,33,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1027,(zp true [31,35] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1586,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨bk113.1.2.1.1.1,(zp true [25,41,59] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z335,(zb 27 4 (by decide)),Z335,Z335⟩,⟨Z1164,(R (zp true [7,14,61] [] 0 0 (by decide)) u8 8),Z1164,Z1164⟩,⟨Z1745,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1745,Z1745⟩,⟨bk113.2.2.1.1.1,(zp false [20,51] [40] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 2 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1290,(R (zp true [7,35,61] [] 0 0 (by decide)) u8 8),Z1290,Z1290⟩,⟨(R (R u102 Z1994 102) u110 110),(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2968,(zp false [3,57,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1421,(zp true [11,22,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [21,28,61] [] 0 0 (by decide)) u22 22),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z183,(zb 5 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z183⟩,⟨(R Z1067 u22 22),(zp true [38,61] [32] 0 1 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1605,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1605,Z1605⟩,⟨bk49.1.2.1.1.2.2,(zp true [26,41,59] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z385,(zb 33 4 (by decide)),Z385,Z385⟩,⟨Z1183,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22),Z1183,Z1183⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u102 Z2780 102),(zp false [3,9,39] [] 0 0 (by decide)),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z589,(zb 62 4 (by decide)),Z589,Z589⟩,⟨(R u30 Z1313 30),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2047 u111 111),(zp true [19,25,41] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2992,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z936,(zp true [14,38] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1437,(zp true [11,26,59] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u30 Z3176 30),(zp false [20,33,39] [] 0 0 (by decide)),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
