import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 950350789967396872) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709622460577) (lf 738668408241160206) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10268778631) (lf 3359063) (lf 10268778631) (lf 10268778631)) (node (lf 33538124898341) (lf 113260301500446) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 129756533358700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 96767761154096) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023082331250696) (lf 1135014318145765392) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 12550824083) (lf 13690830894) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 96763399077936) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 1062940778772791334) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560971784) (lf 112163273293900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622809) (lf 9298059838636526469184) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 720654014831771656) (lf 8120901705) (lf 8120901705)) (node (lf 8389566525) (lf 1044942872669356092) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 864774699795087384) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1062972116733624328) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 828740400788733966) (lf 1876163) (lf 1876163))) (node (node (lf 1171595) (lf 3342691) (lf 1171595) (lf 1171595)) (node (lf 15906250925) (lf 954857684640055340) (lf 15906250925) (lf 15906250925)) (node (lf 12249052440094493458500) (lf 1044957720103157796) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925227) (lf 127554087092284) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252850312) (lf 1134996726899245086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134152768077972) (lf 136347898544174) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728707) (lf 950367285460631602) (lf 1728707) (lf 1728707)) (node (lf 16980549875) (lf 855777391849996330) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579275) (lf 16644333688) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 138551351017536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (node (lf 8523849825) (lf 8707908152260916215888) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 15637815461) (lf 94568603549726) (lf 15637815461) (lf 15637815461)) (node (lf 8412634141899923931268) (lf 1004407180038225934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 738671706776043540) (lf 7047258149) (lf 7047258149))) (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 34637770743823) (lf 8265096202707324796972) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 1044951123167608870) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 7231889378995314442276) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295408787) (lf 138551552344110) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 122608297689148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 801737494722134064) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521357615247) (lf 94567664025616) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211759) (lf 116561923440716) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 8781442887394336833544) (lf 2056403) (lf 2056403)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 100066161770526) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 1044957719029415956) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1062939682751217700) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3383707) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369121227842879504) (lf 1135007169977434158) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523156041) (lf 950373881993625642) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324271) (lf 7674728330355460833316) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 112162668904506) (lf 12416639129) (lf 12416639129)) (node (lf 1728663) (lf 1062972120357503038) (lf 1728663) (lf 1728663)) (node (lf 1121531563521802424) (lf 828760191998033970) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805780625) (lf 864770301748576272) (lf 10805780625) (lf 10805780625)) (node (lf 106115691405495) (lf 1135023662786642004) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 8707745983091911983112) (lf 14832804045) (lf 14832804045)) (lf 3195157)))) (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 1315106069256880132) (lf 6863008534118911098904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 11806208975238779568176) (lf 950356287525617672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714698912) (lf 8781397854696597929998) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 950352990869733412) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 97867272781874) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14026940559) (lf 10939990040) (lf 14026940559) (lf 14026940559)) (node (lf 8929061901273685835922) (lf 1135020364117164078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556881) (lf 1004410480854859824) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 7010555475006696325162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969714099905612644488) (lf 14228414548) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527069) (lf 1062963868517138492) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3326257) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 113259898847256) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 950340894765252622) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 882783596854083598) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3260777) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994347) (lf 94566456082476) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 1071979317867429924) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1071961175657136190) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1071979318806954034) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 1062942977796046890) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319067) (lf 16913031292) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 1135012667670364224) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 6494019600652427411464) (lf 1007643) (lf 1007643)) (lf 8523620417))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 819741997224280094) (lf 12416589961) (lf 12416589961)) (node (lf 5302198343) (lf 1062972117136277518) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 792714902304587796) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 9298167914032467279916) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 1098994318696153126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 792723698397610020) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295441557) (lf 12215148598) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 122609505796156) (lf 680007) (lf 680007)) (node (lf 2039929) (lf 855780690384879664) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 9664053264) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956079) (lf 13691240524) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 855758700152324104) (lf 2056347) (lf 2056347)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 8264979101420431556638) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 122606553661476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 792727003643379754) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394321764486) (lf 3506559) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686289) (lf 1008908577555300398) (lf 11879686289) (lf 11879686289)) (node (lf 44535523123217) (lf 1062965521945559082) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538450182190) (lf 8707800041680603316260) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671546503) (lf 12886237248) (lf 10671546503) (lf 10671546503)) (node (lf 12416639129) (lf 954865384040333370) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 1098994320709419076) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 882806686598266936) (lf 2056315) (lf 2056315))) (node (node (lf 15100813457) (lf 9150512881256066826256) (lf 15100813457) (lf 15100813457)) (node (lf 864796144299327646) (lf 9298276029010826690656) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810637) (lf 9002947931467330224136) (lf 1810637) (lf 1810637)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 1876133) (lf 102264782405656) (lf 1876133) (lf 1876133)) (node (lf 106115288670369) (lf 1004403881100640264) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 7674611224670521081870) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 136350046027806) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 950360687451242532) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 855785095008075832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559503) (lf 1135014318682636312) (lf 114910844559503) (lf 114910844559503)) (node (lf 16443138213) (lf 15033172014) (lf 16443138213) (lf 16443138213)) (node (lf 941365585509941392) (lf 1044957720908464176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306045013) (lf 9002803834970951778346) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822190145161560200) (lf 15033172003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124557991190806554) (lf 9150539929242110165056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711950553) (lf 882793497022201864) (lf 16711950553) (lf 16711950553)) (node (lf 139105000063196) (lf 1071984262045827132) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 136349643374616) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 950352989393338382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1071934784022216718) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3195245) (lf 13624500363) (lf 13624500363)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 1004399485067329574) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1062977066146562152) (lf 15906726059) (lf 15906726059))) (node (node (lf 46730922074117) (lf 107214866432046) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 9150449851752004452406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1004407182856798264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 7674728333653995716650) (lf 16980549845) (lf 16980549845))) (node (node (lf 1810581) (lf 138551552360572) (lf 1810581) (lf 1810581)) (node (lf 11658900736126696767532) (lf 123158724870216) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810635) (lf 7674611221371986198536) (lf 1810635) (lf 1810635)) (lf 8120967233))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 828759099600830600) (lf 10603577374) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503843527) (lf 1004396185324437524) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 936830091722719252) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 11543756844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 950360687853895722) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 855774093315112996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080579607) (lf 107214598553654) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 7379562422871689527354) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 129757338239036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 1062946276330930224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805829785) (lf 100065222246416) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705591) (lf 138552290541646) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 1062924286098374664) (lf 8389402717) (lf 8389402717)) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578930204834) (lf 8265006123018195828766) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035269) (lf 116010289201200) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 855777398426681386) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 107212047761424) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 102263037575214) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1098994318964588586) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877774) (lf 792724797909237798) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1253401) (lf 107215269642304) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 136351925076026) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 1062977070374420584) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 1071957873766400056) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 136349106503696) (lf 303139) (lf 303139)) (node (lf 105565935550622) (lf 16644030584) (lf 105565935550622) (lf 105565935550622)) (node (lf 778319) (lf 792721504877281294) (lf 778319) (lf 778319)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 7822284261949826400280) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115624206496) (lf 950373879711924232) (lf 106115624206496) (lf 106115624206496)) (node (lf 106994141370981130044981282) (lf 7674638246268285353998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 1116979577463177246) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 950363985986175012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 1098979474886524984) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879587985) (lf 878307491057238046) (lf 11879587985) (lf 11879587985)) (node (lf 16443187349) (lf 16643981358) (lf 16443187349) (lf 16443187349)) (node (lf 1728595) (lf 1071979318672736304) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 7674674290458467172394) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269907) (lf 1117015865977405536) (lf 1269907) (lf 1269907)) (node (lf 138001528610987) (lf 9150593972437638709312) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 6493992579054663139336) (lf 16711884953) (lf 16711884953)) (node (lf 8523800687) (lf 8560172060188781084734) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630814725) (lf 3227961) (lf 4630814725) (lf 4630814725)) (node (lf 15637880999) (lf 1134990677437808664) (lf 15637880999) (lf 15637880999)) (node (lf 125907840344261) (lf 950360685974847502) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069))) (node (node (lf 1679499) (lf 3342701) (lf 1679499) (lf 1679499)) (node (lf 61026184060943) (lf 112161729380396) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 1004407181648838694) (lf 15906480325) (lf 15906480325)) (node (lf 16846250155) (lf 6494019616045590200356) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243039678253408260) (lf 116559171977262) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802505339063) (lf 9298059833138968330294) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 1062965522885083192) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 8707800044979138199594) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 13422805064) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 792708305234821128) (lf 1827019) (lf 1827019)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432230536) (lf 6863008537417445982238) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453701) (lf 116008409333780) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 765702107344224292) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 837769590141796398) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125297806) (lf 950363986388828202) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930401964) (lf 1062939679261163556) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080563207) (lf 13087752250) (lf 2080563207) (lf 2080563207)) (node (lf 11511308769138242404376) (lf 9298023806540972556346) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2023641) (lf 134155384815676) (lf 2023641) (lf 2023641)) (node (lf 136905641238713) (lf 7674728336952530599984) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677910169) (lf 102264245534736) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638307647519) (lf 136353669906516) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 8560145008904202862600) (lf 15101305045) (lf 15101305045)) (lf 3440913))) (node (node (node (lf 9740205143287027277828) (lf 3391829) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 864777998329970718) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 14161281084) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 1062942981286101034) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851336) (lf 918841536031588368) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11289920815357025861650) (lf 1116998268757737518) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12396644407632368042000) (lf 950360688256548912) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 131407344877774) (lf 855775192826740774) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573011789929414664) (lf 109964250038344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622809) (lf 1116994970625966138) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1071986468652433516) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 1044939574134423612) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351843) (lf 1116971880881782800) (lf 1351843) (lf 1351843)) (node (lf 35738356260913) (lf 1004384089891045384) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 1062937482520002574) (lf 1827023) (lf 1827023)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 1315075282931302404) (lf 864774695634190360) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 4362575929) (lf 1004393985495842824) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764496) (lf 7674584203072756809742) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 9150512888952648220702) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 129757338665068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 855780696961564720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956873) (lf 107212048416784) (lf 9731956873) (lf 9731956873)) (node (lf 16308986035) (lf 1008919572671741998) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573265) (lf 122607358148656) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 1071947978161750054) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954912905) (lf 13825761358) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 900825487046672448) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 639585917903945736) (lf 5973286937) (lf 5973286937)) (node (lf 8389500989) (lf 1062957271447273532) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 109961363914776) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1071979315988381704) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 7010591488410552565774) (lf 1876131) (lf 1876131))) (node (node (lf 1269899) (lf 3178857) (lf 1269899) (lf 1269899)) (node (lf 15906218149) (lf 11543101484) (lf 15906218149) (lf 15906218149)) (node (lf 12249124497688531386436) (lf 1062965521542905892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976939) (lf 129753110380604) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1204243) (lf 1204243)) (node (lf 1098979476094877844) (lf 138546921832494) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1990867) (lf 1004410480989077554) (lf 1990867) (lf 1990867)) (node (lf 139104933028069) (lf 882798990016872490) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550660251) (lf 16643981379) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998013082) (lf 12885934144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 680011) (lf 8707601867903835865096) (lf 680011) (lf 680011)) (lf 8523849793))) (node (node (node (lf 1220741) (lf 3244349) (lf 1220741) (lf 1220741)) (node (lf 12416491657) (lf 9150359766565317345310) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 1004410478573158414) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 6494019607249497178132) (lf 7852630117) (lf 7852630117))) (node (node (lf 1679493) (lf 3539315) (lf 1679493) (lf 1679493)) (node (lf 61027123585067) (lf 116559775957036) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 1062965521677123622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 7674611236765148987428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268876933) (lf 13087260718) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778329) (lf 116011630624828) (lf 778329) (lf 778329)) (node (lf 16577880247) (lf 828759092486406192) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521357582479) (lf 774698309201002512) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 123158993305676) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 7674647250169005228040) (lf 1728667) (lf 1728667)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 9150404802561591132190) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1062965520469164052) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 765703206855852070) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381430800) (lf 100064014286894) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750412365) (lf 1004417077522071594) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 8560172045895129923620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12282175639) (lf 954868679756480547) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 113262180548666) (lf 16711622839) (lf 16711622839)) (node (lf 1827015) (lf 1071979319612260414) (lf 1827015) (lf 1827015)) (node (lf 9187586568371679461560) (lf 1062947375842558002) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329817) (lf 109960827043856) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405471) (lf 136354475212896) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 8560226073697495678984) (lf 16980353237) (lf 16980353237)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3211559) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 1004399483054063624) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 6494019603950962294798) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 9150593953745941037086) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 1004396186398179364) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004680) (lf 855781796473192498) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 88520417992841) (lf 10201096216) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416606373) (lf 113258154016814) (lf 12416606373) (lf 12416606373)) (node (lf 123709085524113) (lf 950373882396278832) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 7674638261661448142890) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624059232307) (lf 9150512907644345892928) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 765699906710355976) (lf 16711885013) (lf 16711885013)) (node (lf 1139548161054703836) (lf 1071971067906097212) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 122606285078542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 936826793187835918) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 100067101294636) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432139) (lf 950352991003951142) (lf 14027432139) (lf 14027432139)) (node (lf 16040960235) (lf 936856485370658884) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9150422830154240180278) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 116010825252920) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 1071950177185005610) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269909) (lf 1335422) (lf 1269909) (lf 1269909)) (node (lf 68723570860077) (lf 112163608428616) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608356753915930) (lf 765686707470549000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389599329))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 15637881009) (lf 837756396002197534) (lf 15637881009) (lf 15637881009)) (node (lf 98531217785703672605851654) (lf 1071979316391034894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8707655917696434176020) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3309941) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 1008900882987483180) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 950356289807319082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 7010555471708161441828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220741) (lf 13087719478) (lf 1220741) (lf 1220741)) (node (lf 1515577) (lf 12214845494) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 127557509644348) (lf 679959) (lf 679959)) (node (lf 8121147497) (lf 882802288551755824) (lf 8121147497) (lf 8121147497))) (node (node (lf 8191075032088930599054) (lf 1116971880478523408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 116562057658446) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 882780298319200264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529))) (node (node (node (lf 40133315338245) (lf 3457357) (lf 40133315338245) (lf 40133315338245)) (node (lf 102815948431499) (lf 102265185058846) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 122606687879206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 801734202898137130) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 3539327) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766673) (lf 12482723886) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412305) (lf 1062972119015325738) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503516619794991923246) (lf 8707908128071660404772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12282224791) (lf 13087801408) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 1099000917779185732) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 936849882932019256) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075617) (lf 9298086833846011674640) (lf 15101075617) (lf 15101075617)) (node (lf 105565935583414) (lf 1117015861346893920) (lf 105565935583414) (lf 105565935583414)) (node (lf 2072797) (lf 8707908112678497615880) (lf 2072797) (lf 2072797)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 869299194036617376) (lf 116007604027400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 876647) (lf 8707628892800135020558) (lf 876647) (lf 876647))) (node (node (lf 13490069641) (lf 3440993) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 138549069316126) (lf 11879686315) (lf 11879686315)) (node (lf 13758980235) (lf 1004403882979688484) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 882806692772347960) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 107212585287704) (lf 10805715081) (lf 10805715081)) (node (lf 16443138197) (lf 1117015860944044078) (lf 16443138197) (lf 16443138197)) (node (lf 1008921229322190992) (lf 1062965522348212272) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329300565) (lf 801734196187250730) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9298113881832055013440) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 936836692550746120) (lf 15101272217) (lf 15101272217)) (node (lf 1139548161054703836) (lf 1099005860212703292) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 138548666662936) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 1004396184921784334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1098956382189092878) (lf 1990851) (lf 1990851))) (node (node (lf 1187979) (lf 3244397) (lf 1187979) (lf 1187979)) (node (lf 61026184060967) (lf 837764097147093036) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432133) (lf 1004403883113906214) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 1099005863165591656) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243006692703223812) (lf 109962102112302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 9298023804341949300790) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 950367285863284792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298276040563618513108) (lf 8560172049193664806954) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120957017735316) (lf 83572547584016) (lf 120957017735316) (lf 120957017735316)) (node (lf 1423205656064114732) (lf 9298167929425630068808) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056413) (lf 8560054936911655288840) (lf 2056413) (lf 2056413)) (lf 1729450434685042752))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432230564) (lf 1116979577059917854) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893165191) (lf 950356288330924052) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1044916484390223892) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 9298276000423524368428) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1004403883382341674) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598604) (lf 882795691481989156) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677910023) (lf 878307492936286266) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 7822284280641524072506) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 130856044576828) (lf 1777875) (lf 1777875)) (node (lf 8121032761) (lf 1071953475719888944) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805829777) (lf 9297978747454954586128) (lf 10805829777) (lf 10805829777)) (node (lf 34638576082975) (lf 13825458254) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 1071931485487333384) (lf 6241820749) (lf 6241820749)) (lf 3162383))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053936882281627786) (lf 105563719991326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 122607358967856) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 882798996190953514) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398543) (lf 878304191582781456) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289668611578869858322) (lf 954868679756480558) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750363153) (lf 1099000916034355242) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040935654) (lf 7674638259462424887334) (lf 16040935654) (lf 16040935654))) (node (node (lf 13745439023113) (lf 13423108168) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 138550948364346) (lf 16711688377) (lf 16711688377)) (node (lf 6510288981) (lf 1071984269629177960) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 1098979471933276216) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 105015844192414) (lf 16912466044) (lf 105015844192414) (lf 105015844192414)) (node (lf 1040479) (lf 828750301896310798) (lf 1040479) (lf 1040479)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 105563317338136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115221553312) (lf 1004417075240370184) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892581) (lf 8707655914397899292686) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 15906218155) (lf 819749693805674540) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 1004407181514620964) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 104464342564924) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 900827138461597726) (lf 14027071633) (lf 14027071633)) (node (lf 16443023509) (lf 16912449582) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 1098994319367241776) (lf 696403) (lf 696403)) (node (lf 139104933028083) (lf 8560118005998136262698) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 1135030264486920288) (lf 1269899) (lf 1269899)) (node (lf 138001260109995) (lf 9298167925027583557696) (lf 138001260109995) (lf 138001260109995)) (node (lf 9150593986187708924056) (lf 738665109706276872) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523735103) (lf 8781532989073698357310) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1122437) (lf 3277113) (lf 1122437) (lf 1122437)) (node (lf 15637733513) (lf 774706000413687838) (lf 15637733513) (lf 15637733513)) (node (lf 125908377215173) (lf 1004403881503293454) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 765699907515662356) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187973) (lf 3162479) (lf 1187973) (lf 1187973)) (node (lf 34637770743847) (lf 113261241024556) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906611405) (lf 950367284655325222) (lf 15906611405) (lf 15906611405)) (node (lf 15772246187) (lf 6789167521225479897124) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 1335342) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 112162400469046) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 1071972722139840568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 9002947950159027896362) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399822) (lf 9150296708473952649232) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244527) (lf 1117002667207360584) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 7010555456314998652936) (lf 2056415) (lf 2056415)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 1044936280432214152) (lf 7084369466302363254814) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259987013) (lf 1004407180440879124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 792723705108496420) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 864791188308672558) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 1004407181917274154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 1071946878650122276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691241495) (lf 1135014320964337722) (lf 3691241495) (lf 3691241495)) (node (lf 1405189058732695576) (lf 864793391492759610) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1777815) (lf 1004410481794383934) (lf 1777815) (lf 1777815)) (node (lf 136905641107641) (lf 8560226095687728234544) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 106113677910161) (lf 105562780467216) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672815) (lf 138552693194836) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 8781505937789120135176) (lf 15101305037) (lf 15101305037)) (lf 3457297))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 109961766567966) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 14966587452) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1071950180540858410) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 1008913528579162128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12550856883) (lf 1135012667535654958) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1004403883784994864) (lf 114912858317001) (lf 114912858317001)) (node (lf 1990771) (lf 882796790993616934) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 13691805772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 7822320312737077985344) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 1099008065611399276) (lf 6510288969) (lf 6510288969)) (node (lf 1135045111048913082) (lf 1062953972912341052) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 122606285029384) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 1071944681774759950) (lf 1826975) (lf 1826975)) (lf 3522847))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 1315106069726666786) (lf 10200924184) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 4362575921) (lf 950352988990685192) (lf 4362575921) (lf 4362575921)) (node (lf 8302034753247350751392) (lf 8707601871202370748430) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13490004103) (lf 3473751) (lf 13490004103) (lf 13490004103)) (node (lf 59927477723179) (lf 9298086841542593069086) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 130856850292846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 882802294725836848) (lf 1908841) (lf 1908841))) (node (node (lf 10805715087) (lf 878288798956634136) (lf 10805715087) (lf 10805715087)) (node (lf 16308920467) (lf 13825065006) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 1004407182319927344) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 6789194546121779052586) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349897) (lf 13826023502) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638710399027) (lf 112163071557696) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 7674485120582419595272) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 1071964470836232252) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 9150485864056349065240) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 1098994316682887176) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8781478919489890746382) (lf 1925351) (lf 1925351))) (node (node (lf 1400971) (lf 3211625) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 1116987273641312300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285802504266) (lf 1062972118612672548) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742763) (lf 130852622024764) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 107212987940894) (lf 3422724115) (lf 3422724115)) (node (lf 134152365310100) (lf 7084387493895012302902) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728659) (lf 1044951123972915250) (lf 1728659) (lf 1728659)) (node (lf 139104933028053) (lf 936842186350624810) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 9298276011418640646208) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 747672308961034248) (lf 1007691) (lf 1007691)) (lf 8523817057))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 15637880997) (lf 9297933719155262193694) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172895966150788) (lf 950373880114577422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 765693304540315668) (lf 7315693637) (lf 7315693637))) (node (node (lf 1679533) (lf 3178869) (lf 1679533) (lf 1679533)) (node (lf 61026049810447) (lf 123156845821996) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 1062972118746890278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 8560054952304818077732) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253525) (lf 878307492667850806) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651925142) (lf 1008906380545622070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 122608700391484) (lf 729159) (lf 729159)) (node (lf 16577781943) (lf 7674674293757002055728) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282383) (lf 819734300642885648) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956087) (lf 136353133035596) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 828737102253850632) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 819742002056183838) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 1062972117538930708) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 91270203015206) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 3441023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369129474381414416) (lf 864793387331960878) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535523155985) (lf 1044951123436044330) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438094895) (lf 8707745998485074772004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 116560715481146) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 1044951125180874820) (lf 2023647) (lf 2023647)) (node (lf 1121531562716496056) (lf 1071954575231516722) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813465) (lf 112159850332176) (lf 15100813465) (lf 15100813465)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 8707800026287440527368) (lf 1810645) (lf 1810645)) (lf 3293461)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 1417381) (lf 9297978751853001097240) (lf 1417381) (lf 1417381)) (node (lf 106115691389089) (lf 950357387037261832) (lf 106115691389089) (lf 106115691389089)) (node (lf 843877) (lf 765690006005432334) (lf 843877) (lf 843877))) (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (node (lf 59927477723173) (lf 9298167906335885885470) (lf 59927477723173) (lf 59927477723173)) (node (lf 99740291179273090748661770) (lf 950356289404665892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361843598311496) (lf 1044932980823097394) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 97317584773263) (lf 13087473688) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443187379) (lf 14227767342) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229322191048) (lf 1004417077924724784) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159701) (lf 8707655929791062081578) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822186296669536392) (lf 1135023667417153620) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576115755) (lf 8265096213702441074752) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 828750301493657608) (lf 14564368537) (lf 14564368537)) (node (lf 139105000128748) (lf 1098992666072973372) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 9298113859841822457880) (lf 11208532105) (lf 11208532105)) (node (lf 46734143692805) (lf 1004392886386851854) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 1044913185855340558) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 819749698637578284) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980293) (lf 1004396186532397094) (lf 13758980293) (lf 13758980293)) (node (lf 16846266603) (lf 1044942876427747396) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 837769594705231926) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 122607895019576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 1098971775351881770) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1319061) (lf 1597566) (lf 1319061) (lf 1319061)) (node (lf 68723839311917) (lf 8265069196502723313736) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827037) (lf 7010528434717234380808) (lf 1827037) (lf 1827037)) (lf 8389599297))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 15637815433) (lf 864777994169073694) (lf 15637815433) (lf 15637815433)) (node (lf 13893181639) (lf 950349691261059092) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 855765297222090772) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 61027123585039) (lf 136350985551916) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858300559) (lf 1004399485335765034) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 8707655926492527198244) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1745045) (lf 1135014320695902262) (lf 1745045) (lf 1745045)) (node (lf 35737953558553) (lf 9298276005921082507318) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 127558314950716) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 936845484885508144) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191210140627843104918) (lf 1134986279256440848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148527) (lf 123159127523406) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 936823494652952584) (lf 6510321749) (lf 6510321749)) (lf 3227913))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167038635) (lf 837756400565698590) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 116009886548010) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 828755800662409258) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3178881) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1116994970222805038) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 1071972721200316458) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538449985582) (lf 765703200144965670) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 9298167921729048674362) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023575) (lf 1071979320820219984) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 1044936275599523896) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454617) (lf 116557896908816) (lf 123708011454617) (lf 123708011454617)) (node (lf 864796144299327646) (lf 1135030259856408672) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 666610814203101198) (lf 1826911) (lf 1826911)) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 837753102030815256) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624272048) (lf 122604673794056) (lf 106115624272048) (lf 106115624272048)) (node (lf 942183) (lf 6789194530728616263694) (lf 942183) (lf 942183))) (node (node (lf 13490135177) (lf 3473761) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 10604232734) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 116009483075620) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 1044936279357980728) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456905) (lf 107212987285534) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 1135030259721961518) (lf 12416491669) (lf 12416491669)) (node (lf 1008921229322158224) (lf 1062972119417978928) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936103172250681444) (lf 828755793951522858) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959676955) (lf 15033172035) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610995) (lf 954868682575216704) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 1062937482117349384) (lf 16711885001) (lf 16711885001)) (node (lf 139104597410012) (lf 1071986461069115452) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 15637815463) (lf 10201579544) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115943859833552900) (lf 950356287928270862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8781505941087655018510) (lf 1990819) (lf 1990819))) (node (node (lf 11611021451) (lf 3260781) (lf 11611021451) (lf 11611021451)) (node (lf 34637904994319) (lf 105564659515436) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832771277) (lf 116009617293350) (lf 14832771277) (lf 14832771277)) (node (lf 16040943819) (lf 1099008062188847212) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981044251920580612) (lf 112161125400622) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 864791192469504054) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 950373882933149752) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 8707746001783609655338) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 711647909048991760) (lf 1302559) (lf 1302559)) (node (lf 1423205656265465900) (lf 136352864600136) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810587) (lf 8707628889501600137224) (lf 1810587) (lf 1810587)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881714614408) (lf 1134993975837835294) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503777927) (lf 1004399483859370004) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062930883168141332) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 1116987274044571692) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 116009885728810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 936838887815741476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691192343) (lf 1008913531397734458) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331224) (lf 105565599039546) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827033) (lf 130856849883196) (lf 1827033) (lf 1827033)) (node (lf 113643491687329514818043960) (lf 1098975073886765104) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12953329823) (lf 819734305474789392) (lf 12953329823) (lf 12953329823)) (node (lf 69823216705583) (lf 1117005965742243918) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369941) (lf 7231979435594699227144) (lf 8389369941) (lf 8389369941)) (lf 3375377))) (node (node (node (lf 9740205143286557491204) (lf 3293521) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 9150449838557864919070) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 116010826072120) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 936842191719497770) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 878307490117713936) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920815357227327522) (lf 1008911876090232878) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12396576851988690042896) (lf 950357389721616432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040935630) (lf 801731997163995174) (lf 16040935630) (lf 16040935630))) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 12483280954) (lf 1515673) (lf 1515673)) (node (lf 5973385289) (lf 1099005866588143720) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 882809985133166652) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 9664708624) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1135043453995942008) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 87970460172302) (lf 778271) (lf 778271)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 1044951121154342920) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 801718803024461838) (lf 1925349) (lf 1925349))) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 11879686309) (lf 837764092583591980) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 950373881590972452) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016073) (lf 107762877497404) (lf 16712016073) (lf 16712016073))) (node (node (lf 14027202705) (lf 10940039198) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 1032238) (lf 101167016476820) (lf 101167016476820)) (node (lf 942163) (lf 1099000916437008432) (lf 942163) (lf 942163)) (node (lf 16712114419) (lf 8707691958588081111082) (lf 16712114419) (lf 16712114419))) (node (node (lf 1532059) (lf 123158389571680) (lf 1532059) (lf 1532059)) (node (lf 855786745484361882) (lf 1008911878103760960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778333) (lf 7231862342004387381256) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 8707800059272789360708) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 6715389548831227346974) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 116008006680590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 87970862825492) (lf 7852597349) (lf 7852597349))) (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (node (lf 25841409253391) (lf 9150512896649229615148) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1004410480183771174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 765702100633337892) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 1597486) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 113261912113206) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 1071979319209607224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 8707908131370195288106) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777367054) (lf 9297870661063897497616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 1135017065716875336) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 7674638242969750470664) (lf 1826971) (lf 1826971)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7600878300367170224158) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1004410478975811604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 90170691387428) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132681342992) (lf 12214255662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8781650092016033906830) (lf 950367284923760682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413527748780) (lf 1098968476816998436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893331) (lf 107214866989114) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 109963645616186) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 950373883335802942) (lf 1728711) (lf 1728711)) (node (lf 1121531563521933528) (lf 8707800048277673082928) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123705863954577) (lf 9150449830861283524624) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216672799) (lf 14228111444) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980386013) (lf 7674728314962298044424) (lf 16980386013) (lf 16980386013)) (lf 3522833))) (node (node (node (lf 9731907719) (lf 3473749) (lf 9731907719) (lf 9731907719)) (node (lf 33538393350187) (lf 112160789856286) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 122608298491966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1098971778305130538) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023082331250702) (lf 10939924496) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 12282388627) (lf 105561572507694) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 96762593771568) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 936839987327369254) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252196339615170568) (lf 1117004870861127756) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 1099008066416705644) (lf 8120967257) (lf 8120967257)) (node (lf 2072701) (lf 1071961172301299772) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 7822194189957278826520) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 950349690455752712) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 1098966279539032078) (lf 1843297) (lf 1843297)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 1134990677302951960) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 1004396184519131144) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764448) (lf 747675607495917582) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 116558836432926) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 1004393987374891044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598311524) (lf 1062946279820984368) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11879456911) (lf 10200834072) (lf 11879456911) (lf 11879456911)) (node (lf 133603213631667) (lf 1117005965339246638) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724066449) (lf 950367285326413872) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 792726996932493354) (lf 16846315699) (lf 16846315699))) (node (node (lf 6789122479188201341064) (lf 1008922877850550356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638710399019) (lf 9150503900445091135552) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 666607515668217864) (lf 15101272277) (lf 15101272277)) (node (lf 139105067245805) (lf 1044949469739221052) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 112160387203096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 1099000913752653832) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 855761998687207438) (lf 1990887) (lf 1990887))) (node (node (lf 1663115) (lf 3228009) (lf 1663115) (lf 1663115)) (node (lf 26941189349415) (lf 1135001672419229740) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504260) (lf 1071972720797663268) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449960523) (lf 134151156957244) (lf 7449960523) (lf 7449960523))) (node (node (lf 10134659219) (lf 94562496659500) (lf 10134659219) (lf 10134659219)) (node (lf 134152767963284) (lf 8264979114614571089974) (lf 134152767963284) (lf 134152767963284)) (node (lf 1744981) (lf 1062965522482430002) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 1044928579018129450) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 1116998269160849472) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 7674593206973476683784) (lf 614427) (lf 614427)) (lf 8523817025))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 15637717129) (lf 774706005782396958) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 1004417075643023374) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8707628896098669903892) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648376964) (lf 3195253) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 34637770711055) (lf 9150593961442522431532) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1071979318001647654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944442740780) (lf 8707628904894762926116) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 136351656640566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 116012436029500) (lf 729111) (lf 729111)) (node (lf 1117028513516142774) (lf 8707691961886615994416) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 105014032031887) (lf 837748699420803088) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 138552156323916) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 7674674271766769500168) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 7084387480700872769566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 116009483894820) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1071947981517602854) (lf 7986815079) (lf 7986815079))) (node (node (lf 927828394321764490) (lf 3473791) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12953460909) (lf 927843783054671918) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 1044957720505810986) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 8560226089090658467876) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 9298113878533520130106) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826967) (lf 1062972120760156228) (lf 1826967) (lf 1826967)) (node (lf 1121530463204868280) (lf 855785088431390776) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12953329809) (lf 113259361976336) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 15033417824) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 8781587002582412951560) (lf 16980353229) (lf 16980353229)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351813) (lf 7084387477402337886232) (lf 1351813) (lf 1351813)) (node (lf 106115691323553) (lf 950360685572194312) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 7010528438015769264142) (lf 876645) (lf 876645))) (node (node (lf 10268844169) (lf 3375457) (lf 10268844169) (lf 10268844169)) (node (lf 11068532859376786292772) (lf 1008893186406088734) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893214411) (lf 1004399484933111844) (lf 13893214411) (lf 13893214411)) (node (lf 1621361843598295112) (lf 101165807665208) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 114909770817679) (lf 1134990677303123992) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013838485) (lf 1117009263874179118) (lf 12013838485) (lf 12013838485)) (node (lf 8265082710607389065360) (lf 1044951123838697520) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 68727597867093) (lf 8781442906086034505770) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822190145161576584) (lf 116561319805012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550600218) (lf 116561118134336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 87970057519112) (lf 15101272265) (lf 15101272265)) (node (lf 139105000128732) (lf 1062977062656868412) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 123155503644696) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 1004393985898496014) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1062927584633257998) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 7822257251347178405932) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480331) (lf 950356289538883622) (lf 15906480331) (lf 15906480331)) (node (lf 15906726091) (lf 1062957274937262148) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074131) (lf 13087637548) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307680295) (lf 105565330604086) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 950363987328352312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549861) (lf 8707718980185845383210) (lf 16980549861) (lf 16980549861))) (node (node (lf 1810593) (lf 1135043458626453624) (lf 1810593) (lf 1810593)) (node (lf 1423172670715281452) (lf 113263120072776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810643) (lf 7231889363602151653384) (lf 1810643) (lf 1810643)) (lf 8389402689))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 1008893184392413214) (lf 15637880969) (lf 15637880969)) (node (lf 13490512007) (lf 950352989795991572) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 882786895388966932) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858267791) (lf 950357389318963242) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 828752495416639524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 100066497904694) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 1116992771602710582) (lf 66524816023607) (lf 66524816023607)) (node (lf 974871) (lf 129756532932668) (lf 974871) (lf 974871)) (node (lf 8121131065) (lf 1044931877553012784) (lf 8121131065) (lf 8121131065))) (node (node (lf 8191210140627843104910) (lf 79173293293584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576148511) (lf 136353267253326) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1044909887320457224) (lf 6510321741) (lf 6510321741)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 837764100167843978) (lf 7822284265248361283614) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311039013061) (lf 122606956314666) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 93469226270762) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 878288798419763216) (lf 26939175854089) (lf 26939175854089)) (node (lf 105564995944592) (lf 1135009369000722478) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388905489) (lf 1071979318270083114) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584176538181550126) (lf 7674611237864660615206) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6715326495144419672198) (lf 1135014321366990912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581241) (lf 1008908579568877626) (lf 1581241) (lf 1581241)) (node (lf 9076798002143725928598) (lf 1062977069569114216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 1062950674377441336) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671624741008) (lf 123154966773776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105565935583390) (lf 138555109113976) (lf 105565935583390) (lf 105565935583390)) (node (lf 794719) (lf 738678309348737038) (lf 794719) (lf 794719)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 7379562404179991855128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624272032) (lf 1004407179635572744) (lf 106115624272032) (lf 106115624272032)) (node (lf 942187) (lf 792711603769704462) (lf 942187) (lf 942187))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 9298275992726942973982) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 122606552842276) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1062950677867495480) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940553) (lf 878304192522305566) (lf 14026940553) (lf 14026940553)) (node (lf 16443187365) (lf 123153758814254) (lf 16443187365) (lf 16443187365)) (node (lf 1008921229187940496) (lf 1071972721602969648) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724936101522781798484) (lf 7010591503803715354666) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 6272631650169745866760) (lf 14564270233) (lf 14564270233)) (node (lf 8523833455) (lf 1099008059235991612) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 9298275989428408090648) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 1004399483456716814) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 8707800029585975410702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1417355) (lf 3309933) (lf 1417355) (lf 1417355)) (node (lf 61027123601455) (lf 109962706092076) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906513101) (lf 122606687060006) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 747687702123823140) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678052057092) (lf 113260637044782) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1044951124375568440) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523817079) (lf 8560226092389193351210) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 8781415865796572561416) (lf 1827027) (lf 1827027)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 86869874688030) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 950360686377500692) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1071938082557100052) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 3539321) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 1135001672554086444) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191291231262545068174) (lf 122606955495466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 1044925280483246116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080563219) (lf 12483584058) (lf 2080563219) (lf 2080563219)) (node (lf 1405189058732695606) (lf 9150449853951027707962) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777863) (lf 134154579509308) (lf 1777863) (lf 1777863)) (node (lf 136905775554793) (lf 8707718983484380266544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15100813471) (lf 8264979093723850162192) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705567) (lf 123159530176596) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 7674701293364533772296) (lf 8389369933) (lf 8389369933)) (lf 3408145))) (node (node (node (lf 9740205143287027277830) (lf 3375445) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 9298023791147809767454) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 122607895838776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1044928582776586282) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225005488064806920) (lf 900827137522073616) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11289920813158002606098) (lf 12885426222) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12396644407632502259728) (lf 1004400585250062384) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040902862) (lf 828753594928267302) (lf 16040902862) (lf 16040902862))) (node (node (lf 10330428896601853558792) (lf 1135017070347386952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2039993) (lf 9298276008120105762874) (lf 2039993) (lf 2039993)) (node (lf 8120901717) (lf 1099005867393450088) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 936853181466918972) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 9298275985030361579536) (lf 417827) (lf 417827)) (node (lf 35738356260921) (lf 116009886015530) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 1044923084010487822) (lf 1843423) (lf 1843423)) (lf 3473695)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 9298023787849274884120) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 1062965519663857672) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 8781451897892126474254) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 130304007577765) (lf 864785690750468140) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1004417077119418404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 114359947362364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114909770817673) (lf 13087522846) (lf 114909770817673) (lf 114909770817673)) (node (lf 134152768077988) (lf 1135043453861691438) (lf 134152768077988) (lf 134152768077988)) (node (lf 1745107) (lf 116010422599730) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 9002839863767970807850) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579283) (lf 16643981347) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078634) (lf 136352327729216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 7674584199774221926408) (lf 761931) (lf 761931)) (node (lf 8523849849) (lf 8707908145663846449220) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 6862963501421172195358) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 122605076447246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1062937482922655764) (lf 7047258181) (lf 7047258181))) (node (node (lf 1679505) (lf 3342703) (lf 1679505) (lf 1679505)) (node (lf 61026049810471) (lf 9298086849239174463532) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 1004417077253636134) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 7010528450110397169700) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220755) (lf 138549404860462) (lf 1220755) (lf 1220755)) (node (lf 135802505322675) (lf 927841587252805686) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 116011227922492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 9003074050948594499626) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 711647914417700880) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 113263388508236) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 8707655911099364409352) (lf 1728715) (lf 1728715)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 32438747504683) (lf 8264961087021922041886) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259986953) (lf 1004417076045676564) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 936838893184614436) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369129474381430828) (lf 1116992771199516718) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712209) (lf 1004410480452206634) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8707718976887310499876) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 1515703) (lf 900822188511789114) (lf 1515703) (lf 1515703)) (node (lf 2023635) (lf 1044957721847988286) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933496) (lf 9003074054247129382960) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123708011454623) (lf 9298023783451228373008) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216607263) (lf 1117009264277127252) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843421) (lf 8560172030501967134728) (lf 1843421) (lf 1843421)) (lf 3178773))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 8265069173412979130398) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 116012436684880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 828759099197292592) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 13087408144) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 13422362670) (lf 16308953267) (lf 16308953267)) (node (lf 114912858316945) (lf 116010288382000) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395719213236274) (lf 1044926379994873894) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330573028832560988168) (lf 1135019269370642508) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136902151184537) (lf 9150485886046581620800) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510288921) (lf 1099009165123027054) (lf 6510288921) (lf 6510288921)) (node (lf 8389566573) (lf 936856480001851452) (lf 8389566573) (lf 8389566573))) (node (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 1004392885984198664) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 6272631653468280750094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p32364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac00080091b860c3c18883091b1237346f486fb080218641da8713026d24b6134800b1fba37340058db1205e084400982691b7a30647ef8dc3061e0c446c48de90f022a9c3c686ab1bba1b5c55084b9097615023dac7b5001d20ae0058db104d236f41858dcd1fbe370a005c2691b7a002c6e3882b113f10046e6482b814a20ac6eb889f1b4e083481782691b7a07e413782730d6e379c55a8aa307c20ae44188d84913f20ac6eb820d0016371c0fc889f0656370c1c9826f1056375c0058dc7113e0cac6e18393065208340fc8023061218b4138489f814a20ac6eb820d205e09a46de81f904de09cc35b8de705662a7c1f08a9a90570294106902f04d236f40fc882b154520c603082730c4a089a415c2b71ff51fbe15b82de8f2b07cc19582f480171e5435b800a8f2b08ac6d381f3048a378c8178de7041a0c5c1858dcd1bd2370c31e86fd00161ac46f28785125a1e52005c00b041a0e0c0fc82708017002c3f747bd8cb61b52005c00b076708ac6d381f3062e0c546f48d890dfa049417c400b8456369c1348dbd03f2002c15882b31b0a379c05586b7041a09ca005c00b1ff907260e480e0801708ac6d3882d0f72202c0f982451bc619ac10d80551b0a02ac00588310f7a227c41587b7108240bc0fc863d0dfa18643508273053237346f28785076540be13c82691b7a07e46e6827d051636c46f280a50fc940b635c85ca9bbb149c2958ddd088b108c25c8444886b1074324852b086940ae46c882a8fdf0c2c6e147c78f8e1fba465c717026e1f0446547958d4619943618619115e236444d478d8f1a16cc3ca50298f020ed2813c4230889409642988c9917a2322811c6c305be22c445cc8db10491f163e288b8a0432364404480d8f762032450c6190f8a228280fc6ad0d5e172a80ecdb11b7a3f74154833d1bad406e16f90199012236441150178c6e00ac112863700561d1480ac16d0691404e41182e0a023101416f500591b6205a134c22904d13f9e1c48dcc9b270e1c6e647e58d6209ca134c2691b99121e09282f284d309a46eb87e51bd2121c1c283111b85121e14e82691fce36c43f28de92022369c11e8dc704d2375c19687e51bd207cc8028d8901563614120831100aa378c6e18487024a364a808c1f904de3f54188819d07413fee13986b71bcd3f9e11e8dc704d2375c6d3832d0fca37a40f990051b120aec1c382410622378c6e1866b024a08646c9d00905e509a63f28de91b2637346f28fe71b620a143528da703e640146c4823d1b8e09041888de31b8619ac092832b07120bcc416882f0f721eec405881904323fec1344fe78fca37a46d39005053a08f46e381f9008a09041888de31b860cac0528d891b86049433581f31832306c139826f0c5e1aec35b8383072e379c179882d0f72202c10c84870596013c6c2802b025615ac0e484d501d5364e6e687e51bd2197c6d381f3200a362414e823d1b8e07e460c8c1b1fce36c412083111bc6370c335812506560e24179882d0f72202c7fa8d93047a371c1208de30ea61f946f48da703e640146c4823d1b8e0c446e1812506560e2417983571056236441a4fe78d621b5413882730f121e1c1cb8fe68fcb369c3f282411bc51f966e68781047a371c3a8863d0cd61f94343500f884601343308440a01b108c026866108851f9611e8dc70ea218f48028d89114a1ee445888c70e321c54293852b0c2e3774211804d0cc2111424d84b90d8237923e0c7c10fc9402e46c88149b27364c1fa8d85021a0bba802c241061e0c6c6f18dcd1b8637a431e878120094026405900791b620b2802c6fd03ee08f46e382290482369c6f1832b0ea21c5446287b7101220ac243900380120bda800c5891fff179429f4851919a21427fec3171bd13fee15d8dd7053a026c6c2810705de103c6c94ff99166200646688009fef1eec44e86188dbb1adc13946d98db2187436e4ff583ea015415e821a9fe71f547f8c8e10fe103a654889f1019e2c62073c0e7003603a27f6cff11fda279427089e69fe3278c5d584e5175d3fbe3cf87ad17453fb627784e9177d376e3a68dda9fd7014c335821a9bb71dfc5f74dc188ce2ed26dbcdb71bb636ec1618dc09bb70ab41548dda9b6f36a46db82b71b593fa62aa855303363f9e05885ca9fcb15542a980a9015a172a7f1c0ab0d6209da7f0c67d0d561be27efc27d07122a72430c8c110c13f766d38dbd054e36c27edc5f70b1e142c30240d981b23f5a7ecc5f709fa123c26b4fd7832e072a7ddc5f91f7534266848d070add3f5635c82729fa70fc464d4fd1874a3f3e3bc87770c6d121e335821c8903121c2ab84809f9b108c29c865d08893f2e21184b30cc205342224fc98d6a1acc2e54fc7892a172c35984dc9f8b165c0c64fc38332066c015468f91ba21e2346c68f0c1a1a327e0c48b0941125e24b84dc9f7f07e40fd82569f7b17e4226848f09f6135a7ddc44d09b53ee62fb85050bb6180a37bc6b704ed1bd637b86250de93ede3f888e10fcd3ed61b68599031d0e7e3fc889711d106461378273033a1ae435d85ca830f06442ad8186873b0e7c2e4839c9f671a943614fb18ca21a7a7d7c0bf017a1b5a7d6c6c90d9a18da7d5c6cb0d9e18da2cec1a30399150e28d85430b3a14c27d4c19703993e9e05180a70b953e960fa82c3070e09927d1c1f1040d) (ReplayFast.packedGroup 6 0x362628f8d888ff7212c3fd50718bb61424302483391a620ca837c8930fd7234c3f5506d8e7e1cf431b4141828200aa835c5eb209b1dd43c7504b8bde06542ff888f11c205441e9904a8fe341343f85069858a3d4a833c51f0bc214fa832c51f0a7d418e21b853a9d23193c36a4e839d22100474150618a3e14ea82fc1e90c0d40f60a8903ca0bb17743c7505b8d0a0d2c3b2505980de11a282bc71d0e5218da82ac2fb0739414e2f58790a0a30bec1d0504f8b32062a826c8e1111d412e3f881b8a09317ec1f2816b039903660b480d8a08f05740b0802a828717dc2c8814291bf238446f504585f60d12821c2fb06c60d12820c145036540ee1f3816b0b39050e0f5903a8277050c09d802aa06717dc819503f889a121281ec5f5077a06540dc503b8bbe181a81cc46d10f321e481bc8dd10b921ee469887aa06b21e446e87e8a0671644817503182c6062a44bc71b0e4618da3fcc8970ff140be2ee860690931fc44708848a05315fc2ff42078072081a811c5e1086e14f280ec3530b0a05fa36ec0a50db92026039880911b21f22804c6810cfe15ba801c6b70de53ff631e874d0d0d3fee32786d69fcf010c0154fdf8d62029414d8274924f19f449348b991721ffa60cc32d0cde30621d9c67707653f763a886869f9b1d4c3434fa5815e172a6f4c6570f1d379e35688409bc71ac41384ddd8d520b1404d82669baf19f4379481780aa0af40f88817043618343098205114e36f240bc1f11012202c46c88db0ffa205c102860f1b79371e070805f0add211645e88449b8707c43208753040a0d5c3ff88db106d36f604d82bd04cd369e3c183b09b271f8c45e88029b13176429f4d858b2a1a743b14c1983e20b2410c4aa5815609ca54fc5eb0f1d24a62f1878e914f402c3fe4855911a215244fd0210ff9210625784bb0b9520b62f581b28f7712b42e547b78cd61a2a3cac293014a09ba3b3c29304e91c4e20e852b0865098e155809b04c51c160ff86250c5a089c00e83088df71aa47d2461783fe006c01182270c4e0c22182c1f10c960812154c7851f6509a635186c284c707c413d8262840707c4101420b83e21904105426180963f32005c20d0e0a0c141158dc7001636c41348dbd0e26098415486171bae40746e684010df51c4e6e682691b7a0c141158dc708020c1438286130c1e08bc6f1822b1b8e40bc1348dbd05be209c3dd8753114e1a1a382c305045e378c41686651bce37343ca87b70622375c382833d0706185c389475f8ebe15643b3482d9b9a0c141178de30456371c81782691b7a10043ca83111bd218f43a887b71bae0cf430b882b85be1a1c40ac8270f7323344534705860a0cf430b822b1b8e08bc6f18de90ea240bc0fc867d154a089c00e83090e0a1d7a30bc305001636c41348dbd03f2185a3dbc00b1b6209a46de82a91b261c4a3cac2691b7a0c141158dc70802002c6d88dc307121c4c15486fb1bad1c4e1348dbd060a08ac6e38401001636c40fa902f04ca1c4c40a47178d561b5237dc211041e0c140058db1205e09a46de81f9055a0aac6f38d850cfa01841138ab107c224a47e881a5834e06940154617855a0aac6f38d850cfa0ece0308226860b0c141858dc3041a185c40c87bb105e0c1400582691fba0ecc41546179b4e0c141228de30cd6002c1348fdd1b6240bc7f381f504ca098c30b8007001a086c80482f8860b002c1348fdd1b4e36c40fa902f1b8e0c1437d8dc30656086440587b9102e20b46e683890f2a185c13246fb84d2371c6de889f060a002c1348fdd1b4e36c48178dcd062237a437d8de50d4a1e1438b87b710820ed237dc26904b21bec496c671124f1aac37946fb9bce09a46de800b1fba371c37d902f1b62369c18286a90e261c5e0fa8809102a086c00382668df709a42038dbc860b08341078dcd060a09a46d386131b8e002c7ee8db103ea40bc6de84010df6099c003901b042d1c4e3db882305bd1bee1348dbd1b8e10041828da700163f746d881f5102a205c3db87b9106a202c1ab8217000e24b46e183110e9e37a2182c1f904d2096432a8da70cde379c33186130c1a371c0058fdd205e36f41958dc3062237346f484010df600a418286370d5637943c290228df7002c1348fdd1b8e096432a860d0c2618546d381f90e2636241958dc31b9a0c446f48717070636f420083290df636c40fa902f06121c1c49387b7102a099c04d8d85153e106c3c08105154e031c550c5e70f1d249e6e38da70656370c6e683111bd22104550471784d236f4200800b1b6207d48178265102a1edc42088c50762249c6ee87810e2d2a861348dbd080240bc81443b387060eca496c00b04d23f746d38db103ea40bc30986150cd6099c6f18817103209143dc87bb1b8e202c417832b2006085a37dc20d0df5227631686f28df70264013800b04d23f746d38db103ea40bc6de81f904221bec1c18263102a20643db87bb108220bc44e86150cc619bc3358de71bc609146e387951b860c441818dcd1bd218dc20086ab0762249e3c28de4913b02640058db103ea40bc1348fdd0df60e0c13188170f72202c6d38ff501423612389c30f062a370c1958dc68df740bc00582691fba249c04c80231b4e36c40fa8dbd03f220ac6e3892d1bce1aa43378267102a205c40c87b70f721eec3ef88411016227410c821b0652)) (q (ReplayFast.packedGroup 6 0x94a89cc7750f2140e621585d3207214ba89bc3d7217944d63858530a267011c22051038fd6440a898c0df1fad44be05080c6a25b1124068912d220541be8378530a25b217c235507988da11ac2959078a257163c303512984421d1434151278082025a88bc19d0eea445a892c7270ebd448e02b8096a243054445fc0d1117d447e395911d86ee1d8288dc8710fed446685a85caa22f1e443c785cb0cae1abc36b51158e4e0ddc3af5113896e031a425c70b1095444635e84a6a21f2384241510d86ee1d92885c4bd008e110a884c65d0f1905de81a817685ff1d0c17f8708a20f3e9c06345518aa2218423550e390d6229243cc46d10f214b20b3c16721c544163e191038fea21bc45f51018bbe43c287fc03b018e006c04b50fd8b12427a87dc0d31c7143e685a878ea1ef112426250f58cae1b52879c4910b9523060b688c0a1e3164430144c3a112130a24fc42b0a5e127c877c86710f943b60a68732a1d71644446c5df111943a60b2802aa1cf3a742328ea09bc7165434e8de3090543962158eaea1c70bf409550e18cba110286fc48f09a943762ee8608a1b7177c30450d99f4622e417250d78b4e131286ac1650255434e2ee858f0c0541d63298440a0df40d40bc5015843e405282fc5d90b0e180a825c75308d93f4e3ba83a09f970c3c11783469f8f0bec1a04de38ad21d8a6dec69d0ebd23862b4876491bb123c26b48db8bb6180a46cc69d0901234e108820f204d23362ec8606918f00f4020853c918701742b748c182ce00aa45fc5f120dd10ee28f843a832307f40c848bd8afe412a45dc5f91f8d22c60228fca915b17ec7e9489b8bde41d2103c64d040d22362fb905e906307f441842698c7609a2445c1fd1bc51d9e0fe8766890f07cc6de41f783ee121a0ddc5f50375085e0f9821685ef07dc17b42f583ee0bd217cc1f705f10bce0fb82f2843707cc10d421983e60862133c1f504cd09960fa8264886310742184433883a10ca299c51b0a6508160f88204898b17c426245318a3614c2296c51b0a5906fe2fa81be836f17d40db41bd8bea06f23cec5f30f39132e2f884ca899317c426444c38be2130a263c5f1098d08260f882088f9b23343e64839919a20e2444c8db118d213e46d884e8fc3236c3f047ff91b61ffa435c8db1161219e460886a8fb723043ed47c391a61f0a431c8dd10c5211e46e88668b5723842d5481f91c2207a246c8470919221e42388be910b211c4564857908e215a225c88d089521d644688748f9f22343e7483b917a20ea3f1c8bd0fc5186646c86188f6b23643da488391b222ea3e9c8d90fa51bfe46186fe8c33226c30c45ab911216aa431c88b0b551546442855090b3221c2a847c391061542246c8630919112e42c844a801f1f0c00750d18cd608760f9821ca19f056c0dcc5f5037143362bf85ff8bde17fa831c5890bc2418a0e6c19703a2057c0e650718bee41c2857c599215d42760f2909c886b00dc21a43b383f60eca6eec1f51bb92a960fe8aa48dbb07f436e40d98bf603627ebc5fb1fad3f8e0fe8fe29fab07f47ea44978bf2125a37bc1fd0ded10f6211843c8887108c22147098a461c22095c5250255089e0fd822684df07f413746098bee1822303c5f70c0d18162fb86048c0717dc30145418a3e150229ec51f0a7912662138498887f108c21f44418846110226bc5f909ad182e2fb860a84ef07f413b427183fa09c213ac1fd04e909ce0fe827289b317e426c44d58bf2135226dc5f909b513762fc84dc9b3f002c6cf430983fe0c227dac1631f693ea62fd8fa8839717ec0e541cd8bf607320e7c5fb039d43062c790c0a09307548244fdf83fa3f7a7dcc58f1f71432e015813b02ba062229fc58b0a7d1a5e2f585950e4e1d843af878f0e7e1a5c85a453f8bca147c0a6853ea0df06dc2d384c48a7f1cac29f50298afe17bc0bf906f2051427e2f2851f029a427a864c82d027e052c863c0b30055431641f87f2a18714ac68d50c18bee176c2828604a06f11247e08469206e219a85fc5db09fa12f285ec5f502a206e285dc7270ec142e63f5817ea16f42c455550b58ee61dc431b50b38b921e4a42fc8d310bd40be2fb902e905f233441750b18e821c9c1b18760a15f1d041b687648a771c9c1bc875e8a5f146c297443b8a76418c21d86d69043162c41050ad83f20c7a3dfc00f111a1efa855c15102f5212e28d812d0a611f7642587dca15305dc3f587d890db238443650a78eea4296393878ea14719c437849c38eea41423f2c7a7138506060fe87e482ef06042a381769043147c41050638a3e418a811c51f204541ce2ad856d0ec120863929072829f230441041498a3e05220a0c14f02814286385878c8687123c2e54341868215b41a1509f8e6214fa81dc5fb207542762c9816306c205140c550958bee425284dc4d101cd021e043807b0055400628f9000907f237441f50998a3610ac29650978076031a84ac5930c0d424e2f5819d209a424618c81b2a11f0674416508d8892220647088810aa13ffe28f8ffea1170514416508991ce21c64608870a10f01bc0bf49298e6224a2842c371030d05260a4853ea1070f842095049832e4122840c5230b9541fe7d3802aa0fb1dc43c7507b8e821d8283cc54d02f141de03781788b3b17ec2ce50758af613cc2ff459d87c61672839c5e30a7d) (ReplayFast.packedGroup 6 0x32a435482ad016a039c616809b23fe03cc8f08c9e816b0ab435482790bf217ec07680b523fe0b74003809b104e30b440680eb00c2321c912c66f043548862fc86f4915b322c2fc85fb01ce30b480882c1193622b480cd21707dd40462fc85fb14ae2c2c06889ce994316f42dd85fb115a0fc41d18ae78bf6235a4e3c5f90bf6292c57380d1138d324e05080e297ff08345ff4c698f4a2f925ffc293191e325c05282790bf217ec63490a319522ffc64382b30cde324c61680e701d603b402790189927015410d9021104640425ffd0a319520a4c647920b185a0ae411d8bff01de27248518ca90526323c15c85f92442327c2608b0498d30a4c647829b194a325c13c8ca118d2482c616921519520ae464980ed05c2209443592238f0609a2649cca11952199464782b9194a1a8c4e4863b0bf217dc07780f317fe327c11b8c9308020b7c41388250f7221ac34486c508ae126c28752158bf24852634c29304f217e42fd9223185a039c0828c68a447321c6508c8f0bee17ec8fe80ed18d2094c1b7837503dd485635b9214a14717e435b90a2a443046c634521f86ba0d2290ec10501cd486e447917ca42f16f42dd9216a433039c623517d8ae645f290bc2fb0749485633e86f8a427086c908c689241f2214409520d80ae038a8ffd1ff05b9482e2fc85fb0156482603080eaa40f16643b24a3f87aa0f7c51f520580623e8a901c6b1052a2a92900cff90d8947fe8c78266a3fb015433591fb856240661709019043547e68fc8bab09ce2efa8fcc4e309da2eba8fbc58b0bc61c9483051198bce44628fac4770ca601042214b2b8aea2caa8f9c5450a9a17fc3f881b8a3e3029413b51ef8d321d8a8f6c0410ca611dc22051eb8d62196c14c86d6a3d3051c29e411f8ad2156408f51098cb2442208fc48308fa047c28951e7864e04a418451e5857609926e0c7531b81478e083811d09ad07060e080a901c1478625b85129d973c2476582811e91477e1b782e708291b0631d86c0a3bb1f7444c518d8ae646328edc4fd0c0547660f6902ea3af1adc13840898112020401551538cfa454a8eac9b309e2289a263c4c723a7167c2ff51d183aa1062225c0df01ba00aa20fc41f0cd2112c4558688a33b467444845a38fee21c43fa85f501a211243e185a30989408e2c49022a39f04ac01551cd87b6130e37284490916130c3ce51cb81420392299c4f30a65472634491c7910a201a8e2c1970bd206ca8e1c1db07c610628e0c1a3039d46d617691b4a37f1afc75150c78176431a8ddc1d5237546f68b48430a1ab067c86a51bb8bd646da8dcc1651f5146de0cb81b2a36b079c20c51b383ce2d3a8d8c5e70da21e428d7c68900e646b63e788aaa357134428951a98916131a8d3c7a51469298e0aa8a62a1d305a487445098bb614228d2c6e51bf5468e5dc879f176d43be4fa879f13e542362f8908c8aa317c422485508a13142430450298c5a1b5a5a7c19d03652cae2e9842b21dd2bb613d8289050e3ca256fc28105063d4246bc8d715be0f7c1ea8a5895bf29241eb8ad891af117c1e883dd149523464688b2b169e0f5456f48d188be2bb41e78a5288bf0f641e683db14d9116e28d845b10ee21fc34788810f8e23440be845f0ea9150e02590268a6701bc814445b8a36150c29991a302fa1f9c3e3888111ae116a8d1c45d08ca22044678754a34319d4339856ea33f1734298519d908e1292558c6511561466e2fd83f282f705540bd5199885614ba8cbc2e71fa946561d08fd50739464e3ba879123220e92531c15114c5458e2159162a3230a6c0c0518fa00a20928c3d18708f92a6e1ee83df153546363f8917ca0f7004c04b436786ce41ea24fc575093d462e055802a906302ac41850b787c21052558c64f0f1927f635b82728f7b1ac43de45ef956a07ac55a917f0bde1fe63fc8ac48bdf2b1450085ef1586079c0ea85cd065227045208ad123122ac45608ff1111e226c55b8595216d17be4fe8ac514022b0c2f787f891d3029413947f995a21e9456645ef83aa29040f3918902a2173428d85ef13822b445558ab10e761dbc1ee8ac1032a1fcc3fa8ff10ff2218c3e1888f11d21224223917d0f3a137c27586df09aa2aea8c4c5eb214d461e02090269597109c2e54ac795961e7c563518586de09628c1c7ab0f422b5222dc45b0ea946061ef9170a2ff2b1456887a1159d45f62e685fea2f7173444d51798d2642d28bbc6990ebd45d62158f7ea2e70f648b8c0cf037941162ad855907c241128b7c3d30375270e1f089c2811b023401549c3833a270a8b6c6950d3618da8b5c65722831aac31b513781a245042634de78d3a1d92560c195226d27fe24885e9097a06a46f349fd93fe27f42bf8ac093ff15e42b989fea2d3215c40351678cb211028b2c03b225d43de06890f6a1df14b487784a6a2c7174c7e090ef0a5923963e188e4a28b45140db51618cba10f28afc44d09a91e2e7d690b50f154576023843ea2b715b40c55159808e455e32e8442a2ab03440dd50b38bd642ca8a9c061044d45463a88e96a16742cc416514f8bd23f0c0d948bf889222fa8a6c7f10bfd023e0478186860f0c1c384514b8d3218da8a4c599070206328a3c661204d45162a684c4a2870f3c0ca90cea197058486551418b4e06da89fc44d0a2544f635586d6919b161c466513b80b6))) (q (q (ReplayFast.packedGroup 6 0xb7c65b83f507f2100465c809f1965183e2fd8c1505be0fd41fc8401182e304404fc35f07e1003613c80b503ee3144002829b01320c6416f82e1041a02d40fb80050bf60fd404f80f3047608dc252800d080234c463b83ef0bdb0e4c0d6831c801b09e46a68d4918c2115c00644a587f20fec696409f987e0fe404f431985660ae42528c49187e191c3518205100e1f1418c44a58bf217ec073920b0206300a04cc29b18a209e42fc85fb01320acc15c82b7013e129407380ed05c912960188203100e1f146248a5d187d027e2fd83f5013e30fc6178c4108020fc419b8c3a813f17e42fd80e7020a482c635409998a209e42fc85fb01320b8407680ef01ea486204cc27918a2031404c809d81da0b8204cc5f90bee144a006c0c50949001605a81f718a20b4c1068279054a317400287fd100a4084805888310aa1f3c006860f0c9a00e404e809f0bda118c04c84b7094902662fc85fb19c61aa46ee8267188e02640039225241232fa2f6cc5d0bf217ec218849b094a0b8407680ef01ea311c05080e3009e01849128cbe894b17e42fb850c813f01a42fc85630bee155422b847f096e144c076811b021201cc0288c2a813b09e430780390c9a1af4628809f08ae318404e409f84f2027c218827918ba17e42fb82e101da17b425284e909e62f322f6c5f90bee12dc28744a58bf217ec252409f98ba17e42fb85fb09360b84076850f013e12966718c1b0d5237741338c470132483204fc5f90bee13c427284ef175902763078457086610c428d85d318ba20bc3548ddd04ca099c04f809d0bda0b8445384a510ca21b42d5876f0dda1ba433684c4914f17e42fb84f109ca2f32417ccd7180e339c16f8401049e334a307cc210d52337a006c005008e12e432c84450882115c0068c610c1d001610180050409183e62e8659008e12e4220860f0d5211143fe880320161f8c1338003105e05345fc400d98ba115c630860f0d5200c400688a70405183e6738c270c1d3186320866523920812006c45718ba00c41018803100a201c3f187cf110a00343208c5f8cca1a2262ec5f90bf60ab415982b9195a30cc621c061014203aa006c00d19ce309e2388ce301ea0b82006c4570a4e099c006800700e603d40a68c6108e2317a610c5f90bf6337c1568ddd04ce310c04c8007244a482465e482f808e12e422284410a4e183c156800c8c1f301c23b8ce6801b099c0068136800b192c320864d0c22183c31c802d00060014018803518420ab41338819105e309c6a28c5d1ad60c4c691838905f1309e25c844117f209846bb91ed184d2fe65fc847718c131460f88279104e208c400900b040e080c1028003006200d431c860f0c82192c32382fd0536308415682669843337c6288cf3097214e42a142fd984235c20fbc1f705260bf262ac0550596489217ec0b503ee31943fe900b05fa09e42fc85fb18aa336c9108d631bba321e5ff8c4098ab02d463288070f8a1ff480585f90bf6296c175840f01ce315437a8c8498ab09e462a86a91bba30fc1508c490c8e0c6262ac27919ae0a846758a5d8c8e1a8c18c4a5b8bf640641f841f7816a083413c85f90bf607dc1528ccd190e1ff4810900b244234646ee8c37014203ac030804f19620afc91249c78206039a0fbc2fd016a09e414d8d150c8e08143fe902b1a0a340c2fd89c707ea0fc41f7832903ed271e68a8647040a200c4228d030df634543238205100e1f1468191f10d420c663c186c283ef0e0c1c98cf703ee0bd462a86fd1a3a0c642018cfa8df70e0c6d342fd816a083413c85bd0b7617ec1db82fd07060e8c1d082fb0526340c14d8d150c8e081440188450df6271c5718a4907960eba4e3c5f914b60f741e18b0b15fa0dbc6398cfb065a32c49059215186e346480884c1138d296e68185fb14ae0f146d346fb8bf61bec1ed83d9078229e41b78cfb065a32c49059215186e0b3468c46fb8bf217ec37d8a5d14ca1b941e48d1914b6428c90a836f04a51bee2fc85fb07be2cfc06a8c37243a31ca17ec6fb05260bf2605c3cf15e10bf637d80b504f2340c14d8d150c8e08143fe8803204220ec17e49c78236343217ec0a503fa09dc37b86250c5a18bc68c89c71962482c61b82cd05fa007410f830915ce33dc1c28af085fb0edc2b28567044e0ca41af834519f60bf41fb8355005600ec0218c0b02ea31524e3c5f90bf619bc164821b009e01540758c368df702d410682790bf2271c68182a5199a321c3fe900b0df61bd468c4c8783e2158c2b285670aaa081c10183051a1200d468e84b904c231524e3c0b504f217e42fd89c718ca1ff4403902120161f146438ca10df6377461f82e901cd328613c8cd71942488c6734ca1849608d46698c191959321e13c8ca10df60a846754c6583e209e41038203040a00c401a86410c96191c8f282a1184330846328d7d1ace14e48fa49c7816a17e44e386f5190d47961508d7099430a846a84c8784f217e42fd8cef1ae635541508641070e35e410286a50ffa402c13282c118962ffe08380e6938f02d413c922119de355415083871af21a9432382050ffa402c8f28235198d02d61068bff016922b63d08afa816b02d42fc80bd115a1bd465448ad992e322c2fc85fb01ce22b46168ca1058a485c1f789c7070e326a05ac3f505ce322c13c85f90bee17ec64782a52442) (ReplayFast.packedGroup 6 0xe8c417c0a5232107de1dc81f7105d359e2b185670bf6019c10f83f0894b07fc0fe83a483ef07dc1dc83f502322b942aa85670bee17ec0f7818d047e0c7417d81ff1a9a00142de85bb07e20e8c05282730c5e12926afc05523f535660f98fea9a9b16f42b3830102550ee60fb835f06ee0fd42de85bb0bf616b41f883a107460c3405291910f260ee26a2c2fb07e133ee2de85bb0bf633ec1d04d31a38e1a1a696c62f0055316e13d8c9683ef17ec1fa83ef03ed12961fa85f70ace17ec2aa8ae503de02240c643059aa2340c1448c9683ef0fd40fb809d1a8107de18284a503ee31f2252c30507ea316c63e430587ea17dc2fd84a518b60dd40f7811906093476145827d1a39316e1af800c894b0fd42b285f70ace17ec2aa84a5023207bc5728171031a316c00682330691316e25285650ace08cc12683491abe08fc62d8c9b064e0c7401a87030612190409182091b2604ca65fccbf041134a6052826e9a47019c0154d1d9ac23f7c66d4d198bf608a463b83f09a1304340734cfb866e0fc267bc5fb013d0be637e82f899e7065485e44a5894a34142038d3099d720143e7807099bf1f843e54cbf8f9e201265ec6250dad32ce5f987a917c932c626089e6995b26c43d2899a975b1e845cc460f8bee1554307482f975a20ba307c97112ce1e943d0896d216225ba1e8c5f712e225bc3d08966877317dc3078c650f5e1e8c5f5426381a230aa006c5fb077200341e8826314f12c961eb8b249943184417b4b358d4a099a006cae7001a2cd263bc5650ace0d241a38bf914b531ae1d0830d0f1d31962fb8c650c1e2fd43d48be898cb17dc5d48b9b0f4a2e9262ecc2b18d60b2c62846fb8dca2f4204ec5fb001a1bec04e83c498a317dc5918b1518871e9458f4ae18bf62c8c52a83dd15c1302e2078c6e95e32bc416582bf18652bc661782c51959299e2b28567243d1bee37d800d801a2bc237dc5fb078a299c1ef8b5a878b17ec57e86fb184e0f12526ca4d16392b6e2fc85fb139229440688b04949b1e845884a498d461b121e2cadb149a0f145244adb87960f7456d4af18bf6302c57883cb1495302e2fd83bd077e295a571c5fb15ce295c6058ae2986f17dc61b8b170f562c8261bc7a10f3e2c4a613c5bd0b764142611c783190530866108d590efe3542610c7830f0235f260dc05100e5305e60b8c33059a33ba60bc2c30582312a608c3732175301e2d68555061e0c448324c03913e3152252c4a51a060fdc67d4bf98bf60e4c1f741f787ee31da05acbf9016a0adc0fb40b5816a34125fccc4b1ac60ad468c4a6d8c96296637e8714877317ec1dc83cb078a0efc52c43b98bf60ee459683bd14c90ee62fd83b9078629b2182c3051a092eb6201840519f52b962fb85fb028a07ba52ecc7b080631da4e3c5bd0b7615942b385fb07420d1c1f848a7844a0d1a417cd2d080e340a40bc3ef06890f461ee83d114cd1bee2fd8ae5149a0f5c57e46f78bf60fba1ddc0532449098e1e78b5a83ef0b341648c37241632c205ac2b9056631049058cb8813b0f4c1ea8a7881330cb410c400d8bf60f241e383bb14d9001610680b503ee001400682790062080c3fe902120161ffc412809d100621142fc85fb05360294131809901da0b6407780e71892312c61f86fb0ded026613c81f7000a003405a803104061ff481087ff104a0834805809d00d20b4c04c921521460952336c0530439183e2fb87a706331ec43d68bec860b10146a0409984f207dc002800d016a00c410187ff104a355417285fb07ea0fe42008d6307e202f404c426385c217e42fd80ed01de039c9108c4a813b0b4c13c82a50632183c04e92210bf217dc2fd8d55198e014c10b821b0652184c1328383070e358c1f683f505ba03b407a8304813b17e42fd8c430bf602746aa8c4b01de098c16e838307120e1c1fa8d291ac60cf41f6460fa44233ba18cc5f90bf6183c05080eb01ce01840828c6b054e31ba006c00503ee0b4c05a820d0bf217ec00682a50632183c05082fd01d6301c03082a71805183e2fc860f1fc219b461982a7185d19b615582b11959183e67782ab18950c669108cef1aaa308c13c82fd1896205c66385fb047635cc32082050ffa1ffc805882504c60e0c1c483871a52358c19e83ed07ea0b7a182d1e11ad90bf62fc85fb138d02762fc8fe0801b0a6c00281f7016a09e405282fd0ffe209400683052442308c04e8c4b05620ad46638d63063217e42fd82e5019e034c54043198bf60fd420083f1066e34f204ec5f90bf60272182c5f90bf6355460a9215196e0ac461f809d80ae03aa006c00d2442308c0898c84801b09e416f82790bf217ec1fa800d013a35446aa8d410c8e1adc90a86f907e2081465b866306521ff48108218813b17ec1fa85650ace100418283ef07e20e4c04c921506be0d1a04cc5f70bf634f43078c84801b0fd42fb85fb07f212943368c14800b07dc05a82790bf217ec62880050536026418c809d01ce0032336c66d18f5183e1b081ee860b17dc2fd8c7d182e19b4698400d84f202d40fb8c51000a0a6c04c83190bee17ec307809d001a0b7c1fa88a708020bf43fe902118aa20ba17ec1f1040e080c1028305006a190432382fc914f354461f864718aa227c102482f985630ec336c18503dd003613c81f7016a3144002829b01320c6430785fb001a)) (q (ReplayFast.packedGroup 6 0x17e44e34af18de61352577c6f309b92b9e31786211f5d2b962e4879095c726b4570c6e512792b5e21184250b2e120a56ac5c90b66079c0d94ad38b922a7a564c5c910592b1e1cb85ca957f47c415249c78bd6109c29089c6957b1dd42e54ab387ae4552556c58d23d12aa62e784e3091646748be409188461094048859708fd2a9e2709174953b16648584a9b88362a16120831e94cf166429084250e82058c2b74a5ba31a06e2522c5eb138d28ee14a86d6938f1dd40ce85ca92c320bc1d2495f8e4e2a7a4a2c37308351d9e0528766927f0d0410f8221034a1bde7e783a08c1f083418f45ad8a0607a430445398bb214f2222c53908850f46349914a877319c4359863683ef177c84a4005888a003404e841b000a0274222800d03c6106a002c0050b5a07dc2dd85650aaa17bc88f892907a20ee22d6c09d025620bc2b1c5630b5a335c1438c8a8b5b09f462d45639a06323c1408ccc888b0dbc00643d18bee460c56343b98bee2b5c56987a515910c16008801b018d04ae182812b050e0a3468a412b991e0a2c65240b5808e1964222400d813a00140fb8ab5001a02d46818c8f05020a34666882f1a2902d600281f7156a003405a8c9704fa0a2c645882f194902d604e800503ee2ad4006828704f60c144178cd6801b07dc2de85630bee159c2fd81f9041e28ec006837506ee0c2c18a822b048607bc09581050166019c49f400d8b7a16ec2fd80b5001a485c1f883a2801b02d451d83b9000a07dc55a809d0dee0f440068d4119b609f468243d1841e07e40fb85bd0aca17dc2b385fb0aaa0d2480a81670c1e08b4015818d016607ba05ac0b5000a34a205aca3b07720294107821103f202740fb85bd0b76158c2fb85670bf616b42aa8d4d07a20e846138311180e271c0c681ef020a046c05f902708fe25140158067242a35ac05a879318422bea4a2c5fb12e224644a2896512c2257c1ee842b1ab5271e10781f903ee15942fb85fb0aaa091c089876303de020449fc02b12e2259c3d2896c87a328ec1dc820f03f20e4c1908d4d03ee17dc052893f005625c44b383d10f4a1c9c4b6493f8bee159c2fd8555127e07bc040818c927f044c0828d6687730c3c49f831b000a271c44583b8938f15942dd830f06361c2410881f90b7a17ec1d083b90d6229140138637138e08841f843b98b7616b43c985650aaa0ee2522c005030128ee00281f7156a02746398c7b04fa0a2c637882f190524fe00281f7156a02742de85bb074a296c2b28567068a00346828d1d1a810ee63b08c2118c90b362fc85f723c102762fc85bd0b760b341dc83b714760e8c04e893f14ce291417682290dea305c5428adb187e0a046164a858bf21bd460b8adb186529162fc85fb148924fe2fd8ae715c62a1422f83d316590ee61dc82cd127e296c20785f90bf630ac522c2ed01cd24fe2fc85fb190d0ee61dc82cd127e488452282c519b6302c52d4a4599de355415e8281148924fe2dd85f70b5a24fc3c7872714872c745888a3f8f4a2c6249fcb1b0bee29323cac93f128218da1e2c0d116050ee616681f7000a2ad41dc840b154603242fc85650aaa48841e282c515e2334c11a876519ce1d4c55e86e515a90f1667782bd198e08d469e85f90aca17ec2aa8d730eca1d4c55e80d514850ee61668cdb000a488455182c51ac50b3600282cd0d6223a2166c3c5077216ec2b285ad0aaa1e443ca8a9d153630fc1668a3f186e0dcc3b290a31aaa1e6c58e42cd859a0b1c6aa9215196d2a6e54e8795078a0ee454d8c49154e0b341638d79242a3312553c5ad0b761e442b28555147e30dc1b984170eca428c6bc879b03ce404254dca9d07721e5451d85ad0b761e44002828d15361e0c51f4a9d87720f142fc85fb236a039a54dca9b185a08a436e8c2f0592312a54dc2cd058e1b74522cca90452331a51fc5fb15c229545918c2707ae2bba3cac5ad0b761e441dc80050b7a15942aa8d411ac21e0c51f828d014a1b743ca8c9b04de358c6208229074232e4188830b05961d846284a3f8bf217ec5538ad7157e291437280d51ac6310451ec6b7154928ee00285fb147a28ec5548a9b07ae309c54e4a3d800a17ec5568a47147a309c51f4aad800a0f7c1e983d91566309c5564a858bf62b8c22f8ae714c928f62fd8a4714760f6c51e43c58772001454286dd0f2a07dc63e8c8518560b341e24a85823207f400285f70ace17ec2aa81ef15ca02941ba818d04de09cc01d80811a9a34b21dcc5fb0772103c1f78bf9150a33dc4e34a858772103c5fc85fb07de08a467d831d02322b9252ec0d315091e562fc85fb17fd0ee600285f90ac615942fd85ad0aaa0ee411e82110452090468c82ed0dea1d94073868314ba466c3ca81fd0d6247ac13986d5004e41343908fac8f2b17e437a85ad0b761e443ca8c2318f529762fd85f9077208f468c82ed01ce15542b282410eca1bd42b38229000a16ec2d683e1068e222c188879118421e5662e8c84877317ec6bb83b907e20d7c63b43b99aee07f400285f90ac615942b385fb0aaa102c17680e70f2a29741c98765063a093403383b89b272f8c6becbef0f422fc26bbc5650aaa08c411a876514bb07f400285bb0b5a02943ca919104e60e4c3c8861d0c5a0c74876831e877307f4052804304e618bc09f802a83ef0ee40fb8a5c9ad716f42dd85fb07e2) (ReplayFast.packedGroup 6 0x2b4406486df036e1fdc0a79145a47a2c72890c7a516ea078c51a91211792173c45e8b1ca2431e940f1923313ea22fc3d880c516ea065451a8151163a033c1e981b714b61fdc3ed814f163a28d4568912105ae2ee403780fea243123c27d902322be2d9458685ef0dbe48da45fd23b03c617ac91987a50afa26b44d58a3513ea2f4c0a884eb01a245140c985a1032a17fc5ba888f0eea41ac7f8886d0f2206f489088bf226e195c1db844717721b7c1d083a30e061ac48b6863722522d2c1ec8b1ca28b034427581510afa45140db8bc91fe21314447844922fa2ee45ee873120c513163fb8ff110e2223c8e984c4a47b0f4c91b514589d6173c2ff888f1fe221b48a2523b8f4a1eac5f950818c6e3f3c84052398b4217fa8a2c48b01a24512811c1ad204548de16b825f05a148d63fb8ff110e2223c263516f819e45ba919c1e70f4a1ec45d14fb78e6205347db878ca0ff15840b0907ea46311442b7522f873e06fa252c19d094948b61418e6e888b012c222522b843e019a914ca0505aa2802913c8871025488e7d687928fe31fc4679408f828a023a8d2c0d52349487e0ad83c3037931863ff8208965b0f2c59643fb850e31821fbc3f707f63a022c4c0bb0b11329610f8ca4a43b0fe474d521983fe07f41ce48dda212409a27fc4ff11b9485e31286d4a42b18c436a4f1784be3c5a906c35d0835482602b802aa3ff00c4104503196360b644f94ff389664572584cff301fd273658480d11399322e2f48c8a86c30d8481851fb84d60e928f4c1951565479e17d831d23cb083417751e18bbe2d3a8edc06101c1476621b8aaca36b15742e54c7d8bb613f463e90dea33b288c51484e913652c961ee8b24a337065403c51998aee174c2964c399a6a33e40798c38a3230a5c786518d84f2441a8c3c72f0e4218da8a5c58f2295126635d8498a30703343da517585f6183a2a5c0d10916175c2fa8195077a1db40dd85490fe6152c43151739e860a4c78a4d898b0e36228b8cd571a360a2c6bd515b8b1e1134280847ea2ab13bc0804cef8a0211342c7918719ed15262fa848b01a2139467781b70a92218c3f9514b8a02180a89fc64f0d3d44ee2458078a237446c8d44d45874a35141d147bf8f7e204289ac19b0b95447e0498484a22319f412c4bf98c6618bc2138bf8a1e31884314869ea1db09441d9825a95df18a4212862f084e2bba865c371184543261f984168a87186c2a150bf8022031a85ec0a121652d165a283d9162d42ce02b80e0a147051c55681e306f6061c04a8041190d424e1b782ed20c942161b7908385ce106a83ad109087941960f5841a98d706742f587752126103463550618036066c8644c85825a1c2c6425051a3ce0c7a822c0a101c13ede2f2854120023edc89950398c4618c436b50299aee021412d501d8b0e362487085389f6302c413b4b6f8c3e40a2253c25b22da3ec2251c4a30b3e129a593cb2707ae0f3c5a24b2796de0f7459350198ab2156c1a34fb184b6094433b8fb0a02b11c483a4e978e021dea227c44f010a120a6cacd951d2d404615186d89c7f187431687329ac71ce46b14d959c7e05d46ca4feb85263c327f3c65d008e409a68cc5e5062e34627f0c2a10db13f6e2aa85ca9f6f195c32c85409f5f1b9406991a89ebb113c2424f0d814a031a741c68f226939fe73f83d707be2ba273fcb6f07a62c5a68cd0011a31384e152877323e1381635e8b2a9af31f6c07b4d779aee096a59cc3d319e5274e59c806f13a535de89d80969ae706640b34d6b819e0b5c07e4d6782a245c26b1c737169535860cb8fa9039e02840934d5b9292252c0154d4d890644fc2404d41a1fa02d42404d3d83c605148424d2d89b2137422685169a3b0d741f082fb082a0d04114831c9a33403c2a04d1583f20c72682c4ed13c516267e190c8871f097c1c7443b8b1210ea67dc36505da420a596c3c3077a2cb2009c0110026038267bc58f0a0240fa677c48b01a206dc88d84c499cf0ef40a88cf31f6e407266dc587213d335e76686ff1e19334e7178e050502384a666c4250a4215ba643caad0b1a43846434cc78ab6432a662c55922b532e60ff81fb068d32a67a58f550a563922652c44f00cd326e242847f0ca6409a647c19903fe0c243198fc2987730ec61c856e80f3146c2e9886280ef01dc0008078811f0dd40474921864e0c74381830883132484491802a810705840418188991706748204c87828e3ffa642d1112165320e416813f1fcd31f62ab860498ef140c30285570ab6135c2e381ca82d3174c8cc412782d2049c0154adf8aea40e251dc6b114751bfe13d8ade8a3b056c8b9448d8a3a1bfa210c421091916b62ef85ac888b19742224c658bb6476a62ec0ab04dd081e1ae904483e307c41034c4182be310261fc5df187d14e62c3853883ef07940fb4c5b8b264762628c5dd21e103660e980d898971dd44944c49832e07440d9493f85f60844107893e988307642ce4c3f83d23f6a61bc1a30bf61dd42f385ca8a7b108c2f2814d0a790fe674183f707f239fa619c7a5135930be393878c985b079c6104c279e723d7413e8f88930f15fc2bc89869847079c0a28187022a106a610c2ed0835305e4d48c0b92f61afc4974aad8bca2ab2603c423084e42fa5ffc5870bb24182578c4270c5e1094314850315e12fe63bd85ca9607)))) (q (q (q (ReplayFast.packedGroup 6 0x344585848f06e630bc39384150d921b343c7875f0ee210843a090b10ab610a611a8348884325444a786370772114426e40cb801e495c21b836508422f7c2e680ca884344840acc57f02a2003c21b8195036a17f407681ef06ca35f42108595085210b40db87f31fe21a3c447815909be13ac5ee9057089a0dcc34e847d23261d7a216c0c901a23ef482b442986ca14fc6be442186ca35f400784370a7e419c4478ff1117e2c720acd17d0bfe17445f040cb917a2c82007c437032a06d42fe80ed03de0fd41eb89570a7e003c0658a2b0ae617340ab8a291f7a15f406280c90dbe17bc0dd87f7029e48f4502415787ae065406884eb0989032e4ab800f0b2a06d42fe80ed03de10dc214853f07ae1dbc56087fb11d6032c2be86df0f3a1cd460840cb819613ac4c2898306e61a5a065c1510b2a0f5c0ca85e914b626244c587270f1a1e3c36690b50e7e01ae348875c801f06d42fe80ed03de10dc4ab84290a7e0f5c3b78195093617d42bd890b120e28ac511851b0ae617342798533113647cc52d888f1126153c0ac81571fe2237c2d5885f0f3a06ec35380cb0842003c216806b08d115ee1eb819502a215fc56087f50fd615ec279806f14b605fc0bc898913160d2c92e457b92e625d41b98c2f0e4e2a7c3af86c90ee20f42262cab323e61312214c429112114ce2bd81950a662aca214c9570f4210dc1eb876f032a06d42fe80ed03de17a42fa857f15821fcc7f887fb0d1e223c47589a7135214fc8338bdb0b2a146c2e6917d10c6137c275848920ae0dcc2be86df0f3a1cd43b087650e161c74394869123a618dc21486ab0979255e1b28957146128fe2bd853292af255c21b836515821fdc7f8814f111e2bac5ec85cd22fa226c2758bb5179e3ef42be80c501921b7c566923d147d2bae1b28aeb21fa2ed2575cac10fea1fac2bf81510bd201bc0bc812d0e6242da4abc3651af914ce27980d1249110de2638b75098e28443d084c70bd2054429992590b2a10dc5b98b6515d6223c8be92550afa1b7c4ab87fb11d642c459483dd0e761e743b490a495d73fc44abd18115d510de21b91f716e514ce2bf81510f42131c92c925b12b2255c5ae8b7324a62d9403785cd22fa14cc449834b0fd605e492ec12d185e1c9c3648321153e1d7c38383d0a4b714fc92cc4c706ca2dc2831c72520c5495e2798bb8a4ab13ac5b151838196460a929c4f316b923862ab88e0a4a31c1c190524593b61ea44fa4b0781a2033c58344c7a48a131c0f185e906ca49443d490a717e149462f490a7173d493e5c48b8f09d6486e923921a97772f7c8ec8bba828f051c410524d972247645bf524ba48e223a922c4c703c6491426381e30f5e35ca924c4490989491e27590d69473224451c52459ae61ea45f94bbd97021ea45de4bf5974a1ea45fa524389d62f4a91dc73f0ec9467e1e8825aa32b1a443b244c7898e17a41b287a90f5e2fc48538bf2927f0d8c49f51938e1648ea263c4c703ce0d946b9906b0e4e2e7a6b9cba30f422e8268ecba70f422e92263c5e906ca131c8ca48918f4228ca263c1b50bfa07bc0ce85e91ae60dcc29f90a71a3a131c8c982070e8222443b2869d20cd464e9218bdd1fe2223c833917d0d3a1654275876520ae157c2b2873f0afa3f2437944c78bd2429c68e853f0afe05440da87a117b62c6c06791810fee3fc4438888f20ce45f4263859509be415c7de844d017242cc34e84849ae706d42fe81ef0bd20d944f88d7d0eea35cc826879113861c2c36885ef17e215fc0a8819d0bd228fc5ec8b47019e0f7c8c082d70e761fcc3fa87f70d1e20cc3ed919f0172464c07b82f102ea0cc291dc42923a5131e37284eb098d465651890a722f728cc3d08a34a0cf419c5ed917b176d419e2e887a111362ee282bcbd30f422f4268ec9f30f4227d2587c58b20cd24fe3a0831f0ebe1d842ad8fca91232244347888f1fe206d42fe81ef06ca054458791811a3a06d42fe81ef07c20d7417d819d07421de44d6893e9a3b05448c08bf0961f15fc58783e1033a0bec1d0877906ba24fc01391df232924fe17d83410442486449f9057063d2c3e1f082fb06ba0d0468e8415025a05341148b0f24760c7a098c06d026205e2921cb1d0a3a2d2a86bc86d1fe203440de81bb0a9a435a920c151037945be32d820d0dad0dd61ba916ea47f01148c84acb8a422b2a91dc70b233d48de91b8b7c9e5b3e5c796827f1ea948de27989da9a2b07fc68a5233891e1362504c3531411474e2e6852ca36b123c8da84dca2df02547e243438bf20d0a84fc4eb01a203e24f5c0d513d535ce3ba8731213e15546b95137896e12bc26a51218e6217a40a690b78a82420625c878ca047213c4524a3b81a228ea6b9c5e9033a147c0a687bb0a8134d609f8d72947744dc2a684c8917f06548b7457d891e13ec8af43658f621e945d1923b0bd648cc3d281e3117e17e44d689ab13ea44843ba819d20d61e4432b836509be13c42798bc91772123c364844d2046457c2e590810ce2154c05a847c86cb17ac3ba879120d6195c0ce8a3502a215f469a8bc90b9e17fc4478ff1163a1dd4067851d037a2d2c1db8365216e28ec1d14d35833a1dd451a85f90bd6123c2e58c6b13862d2c1a884b71a6944863d281e3146a054491989f5117e2dd40ca912109be13c42798bc91772123c0628fbd22be) (ReplayFast.packedGroup 6 0x485e0e88fd6a3ff086c90786869b633cc42328db09dc3119477050579cd23a041408e5a998b0dcc662413d82ba04f482b4d1d9a3a1eac5d04fc785f60f847e3831f0452104a8f9c01f004a03928f4cb1905b227c28eec7ad1349476616d88fea3a702b407251cd8152065c07151938c36485a85bc64b23fd42963728aba82f7160c0bd4ce780de339a37fd0a515da1bfc78350a59d923b6413f8ebc8b17162c2f19036998b16640a290b7198a1d924c4d0a5211d159e09691ba8117165c0c3818b0366022c2b38988834306840e5514587c60f941844f938ea61d3c7c95143a4061e32210c4ef08561082684c1c51a114486017863d08ca14ac21990230d15216615986ea8aa311242c2855110b21d4c3e38cfaa12b074c06c85888def077c2ef909486cf09ac015420787c20dcc7e3874105f6081c1b387650e52067433b86f6a22f0f8c0ea8416a16f0dcc0f18d3d049a106a852c7750b5241ac84fc31312c142560d98b0b82962c2a1c7c76d07560e3a843c377041a0f44129507fa1e618da821c741208541be2ef906ea0f3177c2c8906f83ae181a823c1e320c6030405b9046a0cf057c831c14520af0de482750258eea067481250378f1e1d7c3b086732169409642085a895cb17ac5724fcb8696106a463c5d9118e40721fcc7290c9e1d7a1fbd21d07f20fdc7474fbd85be209c4068c5496f319245bc4d739ae62e5a7d8c653088539c624e84630861393e2c9860a9b2309e436b4b798a561c4c812871896cf187437944f5898213d2465c6fd024a232a1c6caf91d360e141c68e6e963f2d9c5bc4af9870a0e247384af5963e2be458987ad15e92be63d787ab15f12c7e58f8b150f622bea601cc0304112a2e5458a8d0f3e2a3a6becd7d006a00e47274d7d9c8200dc7694d61824a04d26a6c64b006a08225adc6410411206e1958b5a84cf204c40d80078436001c133417b869a05ea67dc583210d32e62e784f12199323e02b91ca967f211c59f419f833e072a63bc1d31fad140e24d8527085645746c841ed83da42520bbc17702d1036e28180da98c304940994bf597762f866a6851697bf009c00c80c697ab009400b80c6977b19748994bbb8b2a164428b4495892a13725cac01d004603925c5c46713c52de65cf8be30f522fc25b3cb6717461e945cb4b678f4e1ec45f34a998bfa2d9c5a34a9795321e8454b4b69815609da5b3c7ab16852d7e8ee80fc96b74084815866d0c2a0bda5abc7ab0f3e2f9a59fc42b09412cb60ca815b079e06fa592c1e911992c2e0d68d6095fb18ec33584670d112bae31f8d590862213c4054ab38c9a31822c6ce5d04f639ba2a3c5470a9a11aa0a4c58d029128fe0af8d3d028a3f5c081803b238a44ba13ac6b904e928ee0f185eb0e4e1e3c2e4908a819713ac0654961833a25824d3c5fb032e2b2a4c4c5c9033241fa4c1c197225e072a4abc6b10d5a0e8a4a7c4d509b2114c070490b8b321d82483c0550562086a45ec197039d22b635c82708b5317ac89c45a389e2453428e40db81b6168c0ee85b10b6a135c2b581ca8a9f06f40dd854d0a9e169c2d484cb21121e72449c5df03d6181a3aec1d71f511d0e23284308d7703b41b6d237172d051e35d8272801f0db43a180ed098e0d9400781e30eba2d540ca8893028e031455a8b8f22fa48dc5d18fbd0afa0f5c06486df03761fdc0a7923d15ed224e00781e31ae51d760f18b9e86db003c0f1875d111e3fc444991430b3222b48588b2e82c7058c3a0836c915b22fc4568afc9127131c00781e316a91d7600781e3111e3fc4263836516ae22fc57c4743801e1d0c275875d0f52490a3aec1e317110db61b68cb88e87003c0f1874317121ea45e94743801e078c3a184c71126051c3ae917d120e22f492787a917b9241e5b487a916a5224e068800f03c61d0c3ae917d112622f44488a3f120e476448587a90f5e2f82485cb930f422e52483cbbd0f421ebc5c148bd87ae0ef429f8b9491271d748be80d1001e078c3a184c7112614fc5b483cb16a5224e4488a3f112647645b48b530f462d9a449cb5f0f422ef2448c1bd0376151c91c475d801e078c4478ff121ae1d7445f91e9077a2bf23aec88f21ae0edc44c87dd0e86003c2cc81e3098e1d740b1874106da0d143b08313031a01a484f487990da3fc451d475d965a2c945ad45458fee48d4438854509911d0e00781e3098e0d9443c875d09d61d0a3aec365001e078c5c587a917a91d0e1b281e30eba1d0c447917d147e2eec3d4924c90f32de43d48b5690c734743d78bf48e8703440ca91e90e8606ea3aecff123d2435c3a1c3bd174d1c160b8800e8d4f007c01280e08d23033c91e461783ce33ea2f7c19d191d168e0ee8c76860f1d0c18341698aea05a2041c597010515ee35d8fb08ae70cf41c986170e0a09da22dc58308b514ce2c19078898b17ac88b44c389d2168a226c4e1098510de39d91cc885b09147e544218aea21e20dbc57920dd05662709036819713cc5d7400f801e28d40078437036a17f407681ef07ea0564065842120c606dc3fb814f085a3ef42be80c501921b7c8a285ee885b490c21641b78b2a05440ca9143036e03240688fbd21622cfa210c00f06ca2fc2065c1b50bfa03b40f78159001e10dc92b80cb0a7e1084216cff1111e45f45ee442182a206542f488bf228633cc0db83b70192)) (q (ReplayFast.packedGroup 6 0x17840a48e3b161e05d45128467096639d2643c04d0cc2110c2938445062238ec735802f02ea04946b0881b0fbd222663d8b471cb2090473b82291cc619ac6398d8b00a608f4736803308ca39bc4448e7d06360c4471d8e6b02ea049452cc07510361f22444c4650c761d443c291210d1638ec452830f111229647354c7398e631ee734828b1cdd31ce5a3823f1cb131c63358055242531be2398b4b91ce025a17cc12505f11c5672c8e61050a3972325c64b08ca42dc40188071192221438a86150d152d2602384412002409a5a0cb41168f0a349164b419cf20a047514b3d83ee145a59dcab311492cde33591fe965f190433284670d122ca645287ff16b52b7634591ad00e92aae907868a953308f43af4a619d6a45447584a3b94163a643a98eb294171d3c3a68e949313408c346458d9312282c82b827d0b19282e4c48e691cb20a1c7374989931209e44af80450cb6031c6378c6d13a31b6436b85eb0ee63e9a4c4c279008a031c4af89890362282c13e8c7318e22742505cc7918f627467d386ad22dd262613c8045018e066c4af882d0db1257e4af89891cf209f47514989851609fc737495f9cd23a1c1428e80919714ac01b88ca9293036486348e7990e10fa45fc1e51c9d22ee2ca910e909316543a0836b1bcd1e5e01d80968def43a42b744a38d7e128a305c44909d213222a0ccf919ea0cac65744c38ee20bfa03fc07f218d11a62f58731029a15048408fb6889b179c368913888131cac58742d18d3a490a0efc59103be182a0ddc5810e1e458a0c7c3df037505e645f84f1229903762048849207901ee5a5807b165e11a453087a900f62cbc0bc818f0b9203744af8b4882f32d0c16889d102f215a42af855901ba2d242f5807b165e25244a5844d0192034459e88bb0f4e07dc3018b471416140439f8151166e225c8358b29207a1fd43f58cfb069615b2168c0dd169201ec59781e905a111365a1844d03d207944e88a0b09862cec03d8b2f079605440de87f70fb621c43fa87eb0fe617cc0bc855901ba2d242f587a70c062d1c26f8697166e140459e848b23521e5c66d91891682466c594469780de33ec20380fe898701ec59783cb02a206f40bc87350ab23ee46328b37167a160c261444d889a2d0a234c4691686075c226459783a2419a2b6c7270f1a2a7c1fc91790ebd05e60bc8b4308d301ec59787a9169505e606e8b4902f21c9c5a3807b165e1e9c5a5444d889a2d2a0bccb4b00f62cbc0bc818e889b03745a4807b165e0b46819818f8f4e2d1a0bcc5912239049e21586bf1d5d037603d8b2f0f462d2a03dc07b01ba2d2203dc07b13a2079c0418127168e26241b990c8824f049c9278b42824f01ec84989d080f7020c530807b14162d2c0bc87f50fd6049a0bcc151031d049e03d8a0b05a22d0c2ef81eb22562cdc03786070ae2049c0418a6102a205e409691e107e50b46093808307e603745a485eb00f6282c5a5808314c205440ce87750b5241ac56e91811fe2223c65c8b3b0e0a427c0d941ed85a63f2a093c08314c201ec50583f5024e2d1c0a18b4303da1c14924841683db049c5a3814316862d2c0418a6100f6282c0a88b3b1972223c7f8818fa3022b72093cb4b0f4a037c5a140dd81ba2d2a06fc1eb011503763d0879f1686050c5a340db83d62332041c1d50106022e1b784168107020c5a1807b1416022c59d80db13a232e444c87dd09e22d2c0ea83f51292252c3d087a516922d1c8dd804301ba2aac05b90e91fae032407e82d32492106a06ec08316862d2c3d08b492376010c3d28b4701b6022c0ea82791306156c2b68c1081b72d2c0418b431292252c3d090951691022e04580bf13a1022e56e83e316520314555825f1696020c5a181d5032e01ec505894912960b5c06180b921d209bc7eb8e691cde102c1d58b490f4a320c5a380570d2e362c0378b36810707540cb807b141625244a58143168e2d2c6b1808b16521dbc0418b3b018a43045558b37238a02fc37b80c3017227441db812700de2b747eb82d704be032406e88e707aa036c3ce40dda1822cdc3ed814f01f60b4427480db8dbe31f459e408383aa020c0438fa88107177c0ea912b15ba0edc5a5894b1292022c594876f02862d1c6b18b37010611344e880db1679022e0cb83e30ded020e2ef81d5032e06cc59b8083010f156c8374083825a01ec505806f09de2d2c2f98143168e16146b181d51292252c2ce8fd71f522ca41db876f15ba113459e80dd01be05045a0842b02d22b7c43e886108d21d343a9854d08b501ee926818f1682021c59d8083166e10ac03d85fd0a2e274427881e322ba3aaa041c08314c22d2c0a291bb0f422d22041c145031e2d040438b3b00f62744278917d11321f742cb81e30106022c2f58b4903da02dc0608d5b02ba062c1bf8a9883db01ec4e88aab1ad62b72045c9491296078c1b8808a831f428c043c5e903da2d0c0438b490f422d2a043c5e903da2d0c51d925280f749540f1894912960dfc2cc80b30176063c03d808702760574827418f998e063a92ad24d24a72d1c927c7a5169549360fb8b4287ab0f54372876f0f3949261b5837d165d490e2ca8484a47b134437a523983fe07ec1a047438c7e1d0a91bc6150439001e33786a9057e001a243d02120163fd43098486a46b2bfc2708b04a43b3c9c77f82bd1c59) (ReplayFast.packedGroup 6 0x18bc0138629004201ec5338b0d01c609dc37c80950a2a2b6c4cb84e709d6278a04ac0950d3a2b5a56dcd6d188e338c1628ada931f01e44c7896a83130064014802700421e840c4498f86fe308a4c3c7a112e115260a88548812301e40a1896a80f301e404881f71219024604889968edb1e8c4cd40918eda02443d489248123261c3d783bd032a1ea4048898f14b6056c4a88a9d136102464c284df09ce13ac4ba809111fd261e03c87a912251db63d480790b2e244a03cc0790f5226b203cc07920f2265a34bc423131647dc4d44079930a2c8c49289870f5e26144cb903d0fee1f6c3fa87eb0fe606543b685f10b22440444684df0d2e122c03c8b408d2f23fc34b897b1f7225d25a0c54b0a7e27b24c3cb41207a3fc444789851646108c5af89a923ee261c4ce8ba912f6108c8fb8beb017e23fa5f5c98509d645f44c54ba989c6331a5afc985164626c45a08021004e164444680e3077a261459183f50706240c06890b107da25441bb834d1c452d064c2892516471ea43b7891f207a06543f987f50fee1fac3ed89970f4617c421185912202223426f89a911fe47dc34b898b12ea3ee489d897a8d2f05440688696931f108c4c791f713612c860378974959717ec0d18aca962f17dc4e34b1583d63f5c08491ca9627039490b471596821c524e0c1db13812c363a085fb02d63332568c5c10b7615ba431c6a30c8e1b0c7fc92048ddf27d4376ca9501a22f4a2ffcb5f0bfd184e37686130ddd0c6618c886317d52b3e1de8b7486330c645d487ab17392b360a88fca95731eac4ce4ab78bba180a551d01f1d212a6e31e84650e25159e20a841b021615460e290b282fb07540be8b11163a1e840be8b1116362a8c58c893d12760dcc2b6417d82fa163c8178b1b156e2ae20becaff163a2b3428d8a9b07ca17cc03d89c90e76050c58c879f1636316c2ee8a050c120554037835109be05f458084fd0aa22c120bec06f0ace05f2566c8cd161905f62ba817d02d12b0e05090bf2395291e5238b1716261e7c58a4abb86de106a55cc14316312ade3cf8b1c95471e9458e4a9b86de076c6104a47948e1e846214a4796421eac59148a183e619bc4504a418e4e2a6c3af4a018bce0d0a4e0c1a30eea0f8c0e7841707420e8c73e91c29257164485847f98b9612ac88344c38e42130a047c1e1011d1f961bb82588e9710ac82c44c986ba3f1a21ec7f9087a24ac56887a7156a3fd455b443d92561d246b087f91c7a2b4449587a7156a1e7c52084c90ff207dc2ef86091402233422b8d8913822b0c5678abb00de419427e9075157210ac281843d049a1d4c75644c98ff207dc3a584c914011d2e3fc85df09be13a43a58608899313243f28ab51382290684987f88fcb336c495474b92561fe40f581e90fca2ad2264c92b0ff2160426481d703d6291a2c0c06f0b0205448968753200113263fc88cd00de11242f8892b0b021d24264886f10be11ac3a58a411586358428d8ab50f8641240aa807a8993112452087f90bbe181c2ad8fd70192132455184bf214a2b42523cab50f4e291a495cacd15a21fe42c88893156a1e8c4958acea02b160c83b500181a213a42248151220633ea7fac58f112510f67499161087a194c51d4fcb8b0601bc8964fb7838a039a75ac7410add3ac62788a5a947f11ec28b41d983b228fa3fcc7f922fd3abe0f3841a95431dc45508b6e8ff31fe4495cd89125624bc2b64eab9ff207c22d1c5cf0b451d0e019874282df0084014816f19993a660a28d149d2b3bc470b82bd1e0d056621581589cfb0c348a14e73a11e46ec1f94983832e260c727c043036538f60f58ab48843174c210417da06a05f26c4c37706de2ad46b0cacd19b71e9c568417780de05da663c5cf0bfd321e028846500e646b434643239d2e1dec383832298f71aac87a40a9838e02a4639c94f01cd2d1e57b8b110f522c72587c4b32029028e5a380a30d7a1c52336c653226505263358055057a47fa051cb0f0cda052413f828504f23a747408e8f047e09041148d8f1d423994335805301463a7c2338afd114622ac81087cf043a0cac744830f1c7a22c60ba802f00e9028e022811d0966451c06388b10bca028c0d94b0f829209fc1428b470d7a1c5411e8e80887f10fc8708d890a2d2aae332868914b3228c81082bf1ab128963358689241e3fd23ddc0470f76441a462c1f5013601443da488987060c221acc83b06b119b6322814904fe0a145a386bd04f21c547408045047a08fc12082291d1e363c7508e6500661194029866b0f6e0af46fa80a1020e031c24d8743109a215442b902111561f44336868b06a201d23dbc66b08ca19149088d588e2700dc3894149968e39640a48d8b047e31ea0a4c8891cda2d1c72c814908ae1edc73e831b062238ec7378e6b005e05d414581251cd208a4731805314b122265a38e59047a31ea3dbcb471cb21edc731822918f51ede3218b471cb2052422b8053111238ec017817500ea1f444428e6f051639a41208e770ea21eda40dc125103522263218b471cb2052422b830f1cde39ac145832b1cd2090473b87510cd62aac8684149968e39646398d8b18f60904114823d1cee398c736863b0cd622247398661009a110c2938c871cfa1d440a4830f1cde39ac3c2832b0e3219b42f0d021118905260268661190e39f43a88443201e))) (q (q (ReplayFast.packedGroup 6 0x3fc444a8890860f1ddc18344c987fe1fba21bc641006a4724101441382ea01d2131c5e90bca409a0efc64d237a07c20eec4ef0d89076e1f5817d07e506263238fa282df0aac04d8b3482b7138c4f34157a3aa28ba043c647240901e603c8e67055a398a03cc2b3054e39ea014c157005201e404384e680f301e40438189005101e60fb80870c6600a43a48621012a1ccc4a881eb0bee01e40da862909921d1c0b7858f02b602f405f8ae721e2305c1b78a6082b7008403c81b5004e038c014874912a218cc31480870c42025439981eb09921d1c2fb816f0b1e261487890ef141629020abc0870052076c04381570051021e04382770051021e58b895080f300a403c808702b6254c3d3895c82b7247c03c815b010e25540eb85df032e17ec29080211201021e0ad891f0bf600a404389c70313251c4cd415f83ae40ea043c91f010e247c0d1815f005206240eb859d03b725bc0e7c79f12e10626014891f0346057c0ab415b923e00a43d2807912ba00a43d287ab0bf62412014c9a502b6050c0c480790052245c0ad8925123217dc4e387a3124500a60e7802912d5073e4d2814302b500a64d689a502b617dc01480790f46073c4e389a8839f1644858895a82bf17dc21385210bba2af2014c0190052009c0108d5b02b617dc03c815f1262250c4e387a31281057e4c280d507ea00843148027031203ac4c2862f0df20fc40af89ac82b7056c4cb41898312269483c815b12ce07540ad807912aa0f8c0d181db004e008407281ce83b7056c4d28079031207744aa896707c6076c176837d082507764d6859103ba41c403c89850c5e18a4378897b03be2b8449e826312b1077e26f81de84c707748198591161a098c28581df83be25aa131c94b08460f6c4ba84370ed21dac565896f0bb20f8c4c6842b1f3506264d2907900f2056c4d685fb12aa271c3b6415b935a01e44ac815b03121e843d4896b138226a20c4c18912f6261448f89ad09c6098c49e415b831226942a285fd0a26008401380e3130a056c31786290de217342758e39123e1a5c4d645458a9e15144a8454f92a217ec4e389808a8b009c01083e303aa03948e0415b80f223cc48185450bf6271c0ad454591f22614271890311de23c4131c0d50dca0f7c2a2854e83131e5447f89510312244c26382628d2f13ac3d0879b24361a5a131c263123d244e4c282630b9a00843ca802701c618a44a8862f0df237ec489891b0f42250a48dc6e51359244e2e68c2b15c224164e389b08b9b03442e6426392a2109c2908c37188226020c4c18912a21e544c284270a42009c0108913186e271c0718905098e098a489c98f122506264d28951084e14840c48c3713020dcc88b418980421e5401380e3130a254400c892f012e261c0c480d104c636044e3806f12ee1e844bc4189924a246c0378bfb138e06224c3c98712a124be4a8892f130f131c48f492f8c5e25442f4819d00421e5401380e3130a108c31080c5123e0344131892f138e1b546fc81b31bea0a2c1468df11bde0c6c18a823f1bc51e563ca895180f225620c7c0d5031d1e563ca81e7129b26b43d4896a8f2b1e5431786290df226b4013802101d6261449e91a5123d1e564c284270c5e14843148c37130e40ec37c898107c6253431986210c5e18a44d687a1133a1e524a6c94d0f4225424cec3db0dca3aa24c3c1db084e148461b898193021ea43d789b09303261c4b7415f8dca0f6c71a407980f2057c4d249478f3e267247bc79f1301139e3d5894682bf057c13bcc33132d057e27380790c6618842ef81eb012a44ac878815f0e660dbc51d415f89ce07ac2ef912b04ee057c533875306de06d44c284230032009c0108c2d1d26038c04b8df31b1a034423288f694cf139c03c827703d6177c89590f1141606d44c2802700423acc5338c2d01c637dc06880d511e1299e7508383061a42447468ae507123f7c73b4a0b83d60dbc50548fb93161c3c4d4415f89ce432c13b81b509ce261431780270c52008407186f102be427447d80d103c62b8c6fd48fb91f6240a0afc383005218cc18481e306e205140af4a4181a237f247dc7a511f5269e1b7906492ff32b43cf8ab8928f1e944d849158e2a10f2488c36f185909de27383830a42008413b85f70bbe07ac48f819712032fe481786090ab62c522e6c0d3122909de48f84e706de41241c180290c660c240138021185a039461681d5209222f46198947133a09dc47d453d869a33ea273c96b00f226943d389ac82af1e9c3d689b0812b161c29e40918b2a0df46f34079920202544c289ad0122269c03c8a67070625fc488857f09ce14fc491898d0b9a055a4bfc383084647dc486898b0afe17340ab891f06e618cc014904903aa0c2452044e78c5e18cc3bd84e712fd299e0488a5b8f4226b203cc07912d5269e0488985135a1e844d48697185e1af45544083a092020a4c7c7a11221259674d8af91d1509de07689850c5e009c314802102fa034c37286f901ca089c13b40918122265a480c07912d623fc47ac3731859139e2f489a684ef387c712832b1c11056e3d08900812b056c04a814503c60dfc1c180290c660ca4184815f830e0c7411f841a82b702544c7809100f22614013802111ea056c48c815f1625056e4b384eb084606540ad83cf14b62ab44b24095931e16640488383130a) (ReplayFast.packedGroup 6 0x2b21fdc465118d0bce17982dd19a2192c17983fb05de0bca325c41118d90fee08c8c6c85e7332c66a828708790b7610082f3195607ec66a864b1996100414383fb0cee222440187ff107620944a882dd130230c415c8ced12ba261629185210c9e45024c0ccd5199610041d9832904760d546028175070925466368ccb130230c40308cd5080225424c0c0ef047630124a8c677044e08ec1948c0506aa05d44a848898c96332c66a828704060814444864719d10fee3258ccb19aa0a1c10083fb12bb0a9421e43fb87f631b2444c51f007202d466e43fb8a3e02d44448c0519ca33741798cab00b6192c6658cd5050e19041028803107600ec08981ad189e0fec22b8097119305c430643fb8c96332c66a82870c820814402885505e632ac0fd85230a420fec3898ced19e219f48b548898c960d2c100806904b5192e66a82f3195607ec2918521130233b433e8233180a222435586370c9e195c32c8ce519e233743a887810c9522261798cab046a0bcc6558233180a00c44c68cd512ba080c40188c9108a20ec67483f5130e148c2928ce5130a33744c78cf10ea21e145368889199d263e28f85531fce011c259903f22ad26161798cab130233b41198c05006233544ae8203100a1f3c42a8ce908ca1db467088f3186201444c2498d99aa100c1798cab130233b41198c050cfa07ec1a585230a4215742af8553131a1aac31b864f0cae19646728cf10ec63374241875108ca2dfa4c6cce919aa17042d787910f062e824c3c9810dea33b24c0c2f3195608cc11a8c0519ca00c4320866516b6201c4428fcc92ef115c232846719ba3fcc670496f80a203bc0394951835a313a306c753080e0d6a179c51f13020bcc4a8860d013e31b2306c60d12de0cac6678523065214941848cd50706200c422898692a325444bb811318d925de636860d12de0cac6678523065214941848cd50706200c4228977130f332c2008287075d25de30682f312de0cac6678523065214941848cd50706200c422897692a31834618805505e625bc1958ccf0a460ca4292830919aa0e0c0ff8803108a084c2ae8561180a019c4c3895101de31b46658977881e0bbc13c82a112ee33a24a8c9510709261e2908525218d25be66a8c6d0c1a200c41d87fd2042100c1aa81ad189e25bc0ba8c0512f230c402a90d1042e3394158824d1995261620983848c1b183428f898085e7147c17989818c9a191c66e80b519d10bce179880b0ffe18361048035070b313c1a4c1ad18d90bce66c832d0a3e0bcc81587fd0692434410e8ce50c1a082401c803119ba47d460243498a3e0004029820916b630143268ce523ea337217ac055058e085a179ccd519b20cb42af834b0ac2084c1a485c30b82148c29283a30612333c1c282f305ea002491b49798076148429280a1241125de2018da692e314447f68ce092df0d2c68a496792ba328c1428c8892bb0a341408ce892b731640ba8c1292ab314c0ba8c0892a7154c7ed4951806205d4675820889eb03c424e84f4929719bc62a8947a44e1baa4a0c81b0f9124c630d8b66924713cc5d5491b8042009c07043198e920c6449887a512351a5e2ba909886672fc4086c7a317dd02b649880ac813f071420783f107de027c34b810d05de25040f7860101421d1c14e91db01c2095c02f83330672248a4a0c1c5081e0fc434b81e5215e2c7a271c0ab23b502b65d38bad1749027e207810d05a607141db80c9013e02b40f785df2202180c2c784e314ea277450e894716fd138e0e2840f013e0fbc1f884e312820714207810d015a07bc2ef86030b1e027c16983b70192252c3cf89df15f6287c5c0815100de250c8c0494b944227845c1894782a201bc0de89439af21fda4a0ca790f3e29da056c1c5081e027c1f783f103ca02b453c8a710f42138c53b491b8f3e2e6a056c1e5013e103c06483b7038a0b4c086869707de0fc485780ad06ca2e743cf8b9b09c70bec48d40ad94ea27740f28b99098e138c5c3409f821a07142078d0907de0fc404f894103de177c30185570ab2156c17d834723b602b47f284d50ef2375a4a0c1c5081e0fc41f782fb1281134e2fc855d09a6172a4a0c1c5081e0fbc1f8891b03ca1a5c857893186321ea43d387a317d124be05091da924b02ac0704923818a067400980a11fd603841d2806315a1246e0ce87750b52480c1d2409f881e071404f491993ee1e8c4fc44e389e2138c07e491796fa13bc4ed4697835a0714086840f04960fbc34b83f084cb1aa413249138ffe00c41014265857e0992439c1f103123e0a428c399158d13d63b6846310a221cc27a4905939a033c4f5490388ca3792480c96b127a0b6447f48f988ca10ca444c35707620ca444448f381420424268806101c923c631d866504d2438c34448ef806e2de2465c0f51715231e0198aea912b00d455941df8072077a448c0ab0aa11fbe32488ca8f7b0f8c8e847958b0e231a3b6c6451ce10096013802482df09fc0b7429985321ef21b8c3711d311d1e08190bc8e271924389454f82da153a37ccaef005112665788028816302c424c41478162051a378cc070051129e8cf84a68d2f0f848f3460ba472405a2f2c011205104c62bc81308b9b17e48da4025804a418224fc5d3093d153e0428ca4829b053468c4545a112182a273c73f0cee481a271c7d50fb6)) (q (ReplayFast.packedGroup 6 0x338408b84b7119243fa1c2c51f021e332c66a821d002e32241068ab5051633a405a8cdd02660eac62785c30b822d443898355874a0c4467843198d0a33446278017191215842a98c05031a0b740ba8319142d04ce10e8cd5021e332c00b8c89026633a41458385189e04cc674810f19963354145801719120c2c667831719e210f400b8471191104ce62780171912147c05a8cdd02660c2c18b8ccf0fde33c2099c0171912087466a810f1996157c2b08cd108020d541888ccf0266091c1168ce519560d1c1958b330e4e1d4c5984133989e005c64483550622333c092821d19aa043c6658cd10802147c05a8cdd006e15842a98c05031a05d450f8727026628743ef8753103633941178caa86ab33540878ccb19a2100428f80b519ba087462785610aa633c428c852b0c9228641d8818c843b313c00b8c890b82147c2b085af0aa60fd41b78cd1043a0c4467884f90a320d5466e852b0c920ec40c6878f14590ec60878ccb002e32240fc8979048e08b46188ce519561d4427b85e10e310d5600b8c89062233c466a810f1996148c28f852511a602d424d8ce90516190c36388b3116a20e442283b107060c2419483548a3333c4668810f1996005c64481f90b82147c2af85af0aa605d46028c6d12f2044c618851919ba403405a91f508e61e4c672876319c21d4407989f68a3333c400b8c8919aa043c665851919d20a2c2094519821e332c00b8c8903f205d46028979186231b4089851f0a5627b40798ce102e20a8c25b824721fe339422b875111dd13e667884d18f02335210ecc4f199e08741b78cd107ea043c6658017191207e40ba8c0512f208b41238c311956339419584f7101e20ec3a98356843b313c667812506de33441fa84d119560cac1aa8835106e408481587e105ee318430a8001043913466678c4f06de33440878ccb002e3224116822f180a33940178c610f8220f430644718a3e1fbc66e80c511a5104e106843c870b3344200820d15690b7628f855d0aa6120c24284b311a5043e0878c05002e322416e831b189e00bc114823d048232ac6688ce500a619ac1c28cdd08ca104c3e49021043a0cac1888cce870b014c00b8c890636313c017851f201a115c18884131282333a16ec10f002e322428f855d0aa633c416e8229047a09046558cd119ca18f43a8838511a640342598484870b33943358c0500a6005c6448cdd08ca1a2c4519021043a0cac1878cce85bb005c64482dd047a334216ec10f180a313c01780171912147c0ba8229048232ac67280530cd618f43a8912119ba403422b8adc821f005c11f8c88802f0e1400b82dd19a2092416e8cd1002e13446188035021e339466588890ffa408423884f78cd6241a268c035021e339400b82dd19a2040c63681851112201c442803b12f2448c0fd845705e632aa238c23719550bce32083b482a710d42778712821f005c16e824f19a1005e087801719960b741258cd0821f005c6658c0500620b746688ce50c822224403888502a6119c67088c70cd6043a0a9cce5180a00c44448807110a19041798ce102a613da179cc05006222244038885002e332c17982dd19a20a846748afd021d054e67284d101da005c665815305e60b7466885210a3e14942ae85610aa613e42388517018202dc24190270462188c69144f999ca1344076815308e246aa268cc050062222440287cf002e332c16e8cd109a20c6460244d180e6014c087c2311955005e602803105ba334444487fd100e4084442810f19c2005c67684cb195608e4672864100ef119c62f4017980a043c67080f5006222243ff8825100e221440288750f9e0bcc13c8bf70a32005c672846700ee1a343d882e4802f30140878ce101ea00c444488050f9e147c33884d1130a07ec00b8cab00a601cc22b84631f623372268cc05021e33840188889100a2154179851f0aba154c674876d19ba194c0238443018a326a087cc05006222243ff88250cd20c64672810f186203bc268866719551346179827905620b82087c66909f2115c0a984d1021e145227ccc050cd20c6427c8ce48cd330140188889100a1f3c4b78c3102a6042433484712356339460284f989f233b2238c2f304f211c2334c031111220143e7896f1862201c442864118be33b44798cab076b19ac3444153980a00c410089511996222440288070f9e22140a983b519ca190418c896f1862095447984f798be33b2087c10f18d90ed6665803111121ff481082dd19a219a427b8031111220143e7896f1862054c42a8803108a0bcc13c82dd19a2134411c8cab00a601cc0768c6d035a313c1da897108e3126c25981df19b90ed617982790a46147c34d869d08e233743898cf10e661df466a8405076919a622b866889ef13dc676466999960b7466884f919da19c43348377227d19a617982010549199e16e823919a113e601888890ffa408416e8cd109ef132c11c8caa89970acc1dd41538b5e154c301407781ea00c4320846712de1a2434684f700e601dc27c86650cd2199c2c2848b02a61f0c43784ca92a3301416e8cd1049608c46728cab0cd600c44448807110a19042d785530c06231e2e085230a3e16bc34486871ffa115c232874919e2337432e91610e6612c43c8488985e609e4101464b8ce22612302c5af0aa6047408c86048633147c4bb40ad8632) (q (ReplayFast.packedGroup 6 0x2e660778b82971738c44318e2e96ff00c47c18f691e9638a4323840716fd2e1e7a181751d0206b47244b8383e21ffc412864d0062134486c8b81880e3dc25bfc0ef21b12de61f2841496d31adc5af4307912e0c1a5b3c46715552d7e14988e88863228c4529021109e086c000843096a7408c62f4b51838a1d1a494c92911a52d06320866b05e6228c45290210ffe086c0008fa2967f35348b48a9a967700cc31f896f235a317a59ac807110a317a0efc49d03bd2c5e58b892389e2248a599c5eb0b5222220adc15b13c92cc6153866b0d12221413348598996489c42c44d181de1342593c29101560642591c4870ffa07c258bcd0513c92c1e0ba8138959f40848094abf84f2031a2bdc6b916d10efe1df857b159e2e8a1dfca73077e2a522bdc3cb07ae2d52152c2a5157e15ec8164ac597ca2c1c5624b158d7e2f2230fc61f0c5a1b52589c6b90ef52c3e0518ea2961b00ec6bb4b078d7e2f0a57dc27915fa2bea581c4b715c92bf65d086bf17092bee36c8e5495f32df42158b8495e30aec78343c18e7205541e04aef9d4a0afc73743c187820cc2576c31112b92bae17d860e949736e47a684631e95282636f849687931aa4029866f057e086c91386e8877f0f241df8a4a869f0d3c5044ae78e163812450c8a110252ace2478ab3223105e62e7817895c747a45cf48598cde216228cc7290a3113d601984f491f318fc47c4111822246aa448ca171ae5082e018820a8e131cf4384410b821622423b6c0330ed92b860238b0e95bb174c59f4a1f83c63312253ca1f094d274605b89d0930707544c1458b8e4a162a56dd2191615140e22b85028acf02ac2b34ad7806a2cea2b6c3770ad92b361588fbc959719046384aa195421e32054c5c7015106ee27081ba958f13a45664abd9dea38741658f64868308841a04a8389820b2c4a54a53960e294c0698a8295730c0486a4ab580de3732559c5f90e8a48c24d8c425084e26c2557cf711e2a0b14710421f82da087c1a34aad8f462a4a37dc6fb16351ebe3d789f295533f3c83f4a798e7e41b47e790f294ef0d0c3bc8fcf20da48c253ac7a317b529c65e187af178d29b626b802894cf407c36a48a786be45d2136c26d04d618dc0158745114d29862038f668f17179c3c54a5f892a1442520c6f501ce212e3728e348a43176c290460f841a183c425831c947713f486f4a2189e62eda50fc1fb03f2094250ec16d118206948fd4a19869a28d250bccb30f5e1e8c5f34a0b9c2e41a478349f9823611fa4fbc9f71d1d1bfe15286fe93ef101c74049eba3e21832197cf611dee0cbc7b349e1869a01ea07fc06f09d203fa4efd0a901f1277669685128b6316c42e2878e939b113421e454587aa1b940698544938f222473749c18caa197c3b1499d933a2f724d8c4dd005126763d48b8e88530d74393907306ba1d04393875f085210524cdc5df03ae18222c0c4e90b01263e3728dd289a7018c2ae85cb09a6474a29cc5390966417a4c6c8970f1916d62da83a4930f041455d4985823639724c0c03112ef014c33591ae92e318f43a6864292cb3cac15c8e0c92bb1dd41d249518066321a4a0c24508352486464892105020a1c73449219cb609f472c48c99cba39bc13d8e80918f109421384d500511bfe21e86ff118e232413e828b1d8d232676682851d71231e37f8aed051a335a45acfdf04ea1e421e6cb2714be0f34534489d86e6449234bc5d30d2d222644588ad0f2121d601c871f8c9a300a2f1c5e30ee21c7c3c7486f8be244ea422c2b11dd920f60518e788ccf17744a9902e893f09bc62e80af03950d162b0855f0689122e245849e8bdf062c0ae8920803b0c7449081b3003a17ba313c62711390e36241851086f725941c68667070e39aa0c3c4d509ae1b7c064922f0f3902261bd8089030d20e62c88c64834f09cc0a38271034e172a41bcf1f0e9a3c6a41ac19721d244c4641481ba30e1fbe85a8a9e8f83157c7e4906c8f7f0df41e8875e8f6316641bc90ba8e3302ac0724485847e12c480682410909186e30d8cbc8e131c6c38441c78c621d1c4bc81c71f911b1e08391ca8d37011c13141c980be07220b7c27f01de0aac0b7918f05c10f361e68a4e8cd33a8c3bf8ea68ccf0e34744415782ea055a321c0550cd60ac48ff4615857a0b14781460d854a1bfc21e45e1960600a2290c4fd091e442a28cc37723dd13e65d18ba10f3e2e7a099c2b30265134615c82e0821b1e9c086447180aa1efa1d8cd6f1af61d4469c4219856608621c2c32b00f50d563bf86c286931e146ba431983fa148c29086b10cb618da04cc2af01310876332863d1fb9086619581338cde0862087c7851825005e1a48cd5021e332c00b8c890b86170428f8c4f0266087420083ad075233441858317074a33c43c28ce9054602d4557852b19b90876099821d189e33540878ccb002e32242e185c10a3e083455a828b075633a405a8cdd06320c2c18b83a519e214ac5a9431999aa04cc10e80171912083455a83ab189e170c2e085610aa6334418c8ce5048e30140c6817509a20d54507431999a2147c0878ccb19aa087400b8c89041a2ad41458ce9016a04cc3be855d0aa61a1418c838508fa12dc8084385821e332c00b8c8903f225e4618822d195613dc407883b1016213c28f8cd5043a083455a828b19d202d466e838508c2) (ReplayFast.packedGroup 6 0x2ef4714425d8c1a0294084825d1aaa3c0c6a980610e3203842668ea5067721640d781d703aa15ec89c889084bb09e4075833b04ba3e3c32086650416201c4428c5f1ffa115c2328f97177a3e0a19dc1090c1a029475b806101c2397464a8c970c1a2e740eb81d51da20adc5a3425d84f2183404387ff104a132412e8cb5196e2e9212ec0c104f2021c3ff88250992201c44287fd1106218c323810900d2183405281fd2416018438c80e1099e096c171825d084600ac874852508f211bc804856f0676089a23ccbbd0a2e075c33442e38efa0b943d787ad13de41e44f8425d821218340308719097e0294070806905c6097416c87a30c250b8e08480610e32133c90584570906317c2a98ea1173a3de212ec517134e075c8738b7c81d71834052847901d6097421e812b05c633fc60342e388f203ac12e843d00a6140426588110f9e13d414486a3175a3b5454184bf05c6380227acf891db203d4018807308ae118c3368f8285c7132c8108823056610f4095860d0512325476a80f51a522c0491a8ac305c6131461f8a1684bb014c306825d04f213d47a68ec91ea23d4c01880870d46191c431866f0ffa2014403877f110621543e787c51eaa1db452486511e96011c336902704c2115c82f8e4900e622c427884e522e61b9c3ac879f17c513d602983b31f2a3e2c76d80f50062021c40288550f9e1db40398f8508ae19b21d9c4cb0566202c81087ff10460b8407a8ed5010e3e22075c47900d218343e68f4d1d92340c7a88f531de219dc1d9827901d6385c30b84f51e950ece0188f531e9a021c4318803100a1dfc41d88550f9e3d543b686511e96011c336902708ae417c1d98e1700a203c403943b38efa0ecc11c83291e86285c5ab83568f9b11e43068947087a2e0c0758677087a04ac034860d0c2e08e43e64617918e029432980470cda409c13a8f0d1f76147c09080b110b103ae4188c5d00c202945998b07020a185c81d88910b5a03aa4a3c47904f2251c5f58b7f1f2a3b6c11c896e96ff09e405e823916fd2e0607a80ef1c552dfe23c860d17022dfc4b7866d1f1238bc7dd80f519612e067008ed501e20ae44e4496f8c1a00c45bf8647010e19b440284570f9e25bc7108e2b080e03d486c494784f211e44a38f951f163b6c781864701ea00c486c82391701251e23c860d04f202f444a8eb71e023bf4018864710c603d486c89198f4627d244ac8c7014a07f433b806107660384824899b186e2242280cf9505123b6a23cc50115c218345cc84791d923d2c7a989191c2e31544058c211e1a010c44a8e48923311e467f843d0256183405281091e1a2ccc694819100261ef42ef8890910f19bc4a383ba90b306bc0d485ca84eb07f47e7827488f310f4570847910b21a744438289175a12fc4c2851090b3183442c88879c5e3e5476c8f8300621c7a42cc43d05123b6c70086a30cde132c15980ef1026408444388230dd20b8c3d38e5d02362ccc48c44798c1a02940848f0d0022010c42c84bf01c62eac23c906f0a25216621e860d175a3e5442c86a104e52eb61448edb0d4621625d5c50f01c647342ef81d703652e660298ae10c1a09e45cc8ec91a0633fc7a9803110e61ff48108c55244a385c1648f49173a3a025ccc27917562e645fb8e311db60ac45d68031117221ca5fbc4cb101640843ff8823010e13447004bab9f2a3b642658031113e21ca5ccc27917323b4c76d86450d4619bc26582b31016204c810886b110e208c5d4c6c317371ba43d182de973309e4306803110e61ff43ff9021104a132c6aa8d5317323df45ce8ea497330ffc15782de8a03140421e8b8302562b8430682391732305c3e6cb9b1da63b6c7008ecf00661f325cdc43d180a2fe25ccc0a50212317403085a9160d2e0e5fb8eb6960f08e462e883101c22de481d81d71121140613c850117d62b843068239173619dc570803110e6200c40387e30f8a2dfc7a58e171ea23d4c32686a317060d54362865100a23d0c5708f4b00622ea422b842b0d3e145c5dd85df0c0e06b45838e4896ff00c443988030fc62dfc5cc8e21175615cc70e8df5174e30b60d68dec974f05d463045018c1a02940848501192e32547648edb1d6e08e403083b31d9e03842038b7915ee0adc7688b9d1cb9140613c8ae10c1a00c443987ff104a14047788cb5196e2e9c781450195c209e40188873100e1f14084860d014a19dc905823900c20ecc38c80e1099e2de40b58c2d1e963d4467f8f530c9a218c1aa877d0ca22244280869f17763ad2616c90104f218340fe8c2b185a3dbc2038ba1186f2ac4618d0b520a530b630686470d86218c3508f7123e2101c2d48ba098571df47f7889120f22b8a3e6c05101de0ae420387cd05c5308e08d8ea29843046c7404c1799fe0294603ce81035e0642602c031087a03bc1448f6f1f2a3e0c20382b90c9a0b8c413880104112fee72a81ad1d452fe670b82891c5d2fde77882891e012fae7788eb71e023c0c7038087117213425d6c0ef05c12eae7148e171c62389c0f888b909910d567a88f531eaa1a8c1aa4b8b9c5e2e2c3bf8e32975307c440287cf006225bc5c38074974f13245d2cef91cca2e760848fb7099a06bc0d4885105492e6e7648ed31db63b3c70080ef0066134402887cd904e1f3403881751c8206b472e4b8381da046c6fa8b831d01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c35181f10ffa201c44187c5110a013c361849d1f0e1994343879f0dcd000e043802d1b9a37446e981411b060ae407984c105c2209c41188010fa60624000800301ad05060168141020a363a0a0c02d010e37346e88dd30c2e369421e88c70c1a22546e786631b9602948ed806103fa0304015825b028237248dc83ff056e075457b414180c207f42b9833721aa089c0a085428dd327242788b108cc711840ef46178c8e19bc1598433040914063a98f70810f021c30680a50a0209e40958617192a069230bc12b04f2183405282891a9e0692280c3b3010d0bce02788af1166408440081f103123bec00082b585664892043c02d010e3e5476d85011ba6191c01d811705e638c430b8f91056a3c0c27b880b0ffe1ba215ac05b18de3e140f888070ffe2214412876d056a3df432884570d121a343318753044e0cdc7b8476d85be101c11b8f708c2f2b8411d8f851e0607c415887ff104a0b7c203824f1ee10bce01680871ba6045c306803b0a0210f46a98edb0c2e3c0c334845708f611cc7c88f850f5e0bca043c02d010e046c08b8d8e810f00b43068087067710f4786803b0473366c1448dd0810f00b413c80871db2366c11c8e0105720cec76b863b10523b3c11b8eb718aa2b34321880b0f5a21ac134433b84763adc5668407049e3b3a11cc087005a366c64a8c970c1a185c19d8eb6810f09e4016808704721db43ca87cd1c5e3c047c78c5512e22b2c4058ea31f2e115c3ff81ad177a35f443947cd8f2a20ac32384330dd11e5615982b91c0d1ba60f88189006a1f34374847322ba145c3ca81ad119920ae332866f1dfd1db613c82390eda37447178f8f0572190441482371edd06160c28ea2905319943a9840710551db632380c104f21db40f88189006a1ba43e6823708e6239c6bb47cd9b0e06b46c7476d8d461ff440388830f8a221436184d1057238b43328c5f0d0e115c3cf8511097e1b9a268c7ff104a10cc16f8665080e373c11b8f6c84732b8411c84d10eda38bc7c187bd98aa227c0f8476d856619bc5708647086607c40c486e99afa06b474e44d19b4a3bec70381f105721ffc41282df080e093c77b423995c208ec6e58d8303e20ae43ff882505be101c11c8dc4810f00b430681fd099e021c6a88dd10dd23c0419dc2b300ae030405281fd2166039449e84cd00560cec8dc84d102fa177c5a346e980ae354413c860d014a476c11d80e51f1e1334320833b09a2177c0d885171caa115c239803518be471c4394087805a18340fe84cf0c2e191c0608279010e06bc2ef81b10a2e115c3b686e9056642145a346e99dfe1ba43dccc5f0f5f471c0f8476d8c8e2b8423d8d7d1b4a21cc3acc66f056610ca043c60d03fa133c30b80a5010e095485982fd00ae0394266833b09a11ba677d8da508e60cd64739122810f191c35180c104f22b8419a81f10ffa201c3ff88830f8a209436180871b4a11ec334c0570ca32cf404b4617814a482c8ed806101ca133419d84d10bd6177c84288908c2719fc11344d1832e07f415281b30f7a21444808b0a899f25e460944798f7a30aa219c6a30ffa201c3ff88830f8a20945d443359b963bec859847b00ae0acc891893d02763122043c66f05662e6a016c02d066a126c7648f511ea61a8c043827919fe340c171860c8767031421e433587663254306802d018a0cd421e43b3805a031421e82891a9e183419ac12b05c702940d2c5e90321021e3239201010d03ae6018f00809f191c524402d80d21834075804f087a00b446382e31e9a3b247a88f531e9e119c018864718be2294455884f0f9e1db47a580471e1a03b44bb8073170601440d28e1685c7231c034850105c63b6476b8ed50d4618ec332846718be228c45290211106213c265876d17063b4c02381a51c020ae426086ea834b07f462e8aa51062018412d81a50d720cd419b83a085c700c414480779f122cbc7c7402d8c1a00b47648f53184201da12ec66518be3ff422b8465099e3d5203bcf510c8e00c47a78f0d008e3d2c2328b2918bd00b621e860d0a0201dc76b802d1c0209747698047130a3c32016ced91dae18ec03481091e1a2ccc0168043008e3904769846518be228c4529021109e132c54d843317063b742938aa51062096c1b58e3e80ef10f430682891f1e01dc717825d1f06011c6118f0c84bb119459d40778c820a240848f0d0086011c72a8f8308ca2b5c62f404f81d6183413c84d104ba01dc7ca8f8b1f223b6c323808701ea119c0188805100e43644bb87cf110a0ffc2038f0300e61a247be8f71009e198c19b822680ef09e41d9847900ee3b6476b8eb71daa18ec2338c5f11e2221441484c905c501de13c807709eb3e247c784670c822cd4105407784f2191c4318087100e1ffc4428825099201dc171c279014a02f417191da80ef3bfc03b8efc85c70b8c07a8f77038a3a7a12ec0eb04f21344034825d04260952268cec91ea23d4c7a7864710c6021c3bf88071eaa221462f845708ca133e5de8f4a84bb09e4075825d08f23e447188edb041601440778031100a3a943e7811b00e6115c23280c1035a145c7c2901d22b911e623c8ed91c5e3e3c26888b9041511e635184791dae380431d8665057213444138823104a1ee4441886b0d0e1ba43cf826888f3191c04388070ffe221441284d11c5a2e2c62f845708ca) (ReplayFast.packedGroup 6 0x2e000800b00b6023c12c81df011e09641b7808f04b202f421e812104220c5c1bb8315169206ec57e8b9f1f1e1d347cb41bb85aa3a846c78ea31d3a1edc7324121811e096405e843d03d20ddc133408f84563abc0478ae50f1a17ac393831b024206ca047c22b011e02f421e82af13ee06ec57e8a1b0ebe0c6c6ca42af83d22242133c2af05aa2bd20ddc41b13ee2bf45cf8f8f0ea63dba02dc00b00020914117808f00b62b943c685eb0f221c9c18d882d15aa04860f48b1e80b7016c44685ad187e2c940f489a70b2227dc5cf8b8517422e245be81bb171d016e05e843d00b6099c09081e7035a0e342038a1b15fa2bec0ba8dd0871b3dc47b78ef71c423dac3518a82855f34745cb4267817a10f408d841b13ee2bf4751405b820a106c448400b8016016c000408780be038a02dc04523220abc027805b04b227240438b1b03bf0c5c3c6408784b2013c04389a715ee0b6c3d1826701de383471883c91c0d021e5a38b1106fa1eac58c405b808a4644157804f048a016c20389c915ee106c0f181ad140a021c6d58dd104fe077a133cdab1ba2374c6e78da503be0afc31d86a50cca099c3e2888504d21eb4343435586ca1e9454a433b93de27c43d289f4866b364c179cb5718d22fca172c9f313de1eac4f842e381ea3a7a170c46511e107be0e281ee85bf355c6a1852b18b10abe02281dd81420772152c6930d3a263428b88c6847307e4211916d201d077e6d58dd31b4a0a9c16f882710462034003d00b000d077610680c68313132c159901a82df24644f9410b81de363a005c00b0001035e03081410835021e077802d82ea37b2005c045232208bc115802d010e013c106843d066a309c0058e2b02de3c92043c0a1018e09e40438dc51eda3dc47b58f6f1e2a119c07a863b055a317c40a82e0810f101c04390db08362e5c4ed8b8509e2035c7c34087880e018405081ad010e1d4c06b810b02830754070410b93b62e145cf84f122022e5a06bcf891f163c9431d82ad1051021e6e78f871ca605d407a89db03c626ca016c22f045601148c8820d018e0284053802d00b6101c3a989dd010e177c30389a717762e7a043c0a1014e27740f58b9f17761d9429f856911a6125c1c6405b9b8a38847b7816f1e29013e4b282ad055638c2016cf271b9e3e3c0b78e2c8007101c3a98af71e4e0ab47c840018c1a029401680011a0633fc6dc800304f2069401d860d1e1a044c7404003800200b46dc843d00063d340628f511ea61a8c764804f1c2e2a0c778805b04763d3a02dcf511ea6191c33286631e96016c4528ffd18be3d5422b8bbc80b73d4432387ff10d606241aa803504c23922027c03b0c8e040c0ef8f4b23da0a947a7845711e2317c3bf88a51eaa1ffc1308189006a3922001c02d000236e401d8f511ea61a8c7648117009e000c70b80871e9e035c02d8ef10596252c5a084bf01cb115c28840d78c8e31bc3288f4b08ae1ee2043cae104763d2c3de8ef0809f191c24d84b30d8a3aac7a54003805a00046dc8057022e00ec7a88f531d92191c6378f4b03e2201c442866908ae11ec62f8f4e800318340008003010e325402740878006183400082891a9e013e095827905c5000e1d98001805a18340008279067608e40898e5d05123a8a000c087005a183421e80011db2366c05e803b1db61a8c76a80a50006380407984c1150627944f38eb7093a3eec02d8b4b1da5000e76a8141056e3b440858e5c8003021c0168003009e00047ca8f8b1c62035c0898ea481af03cc32389e5093a3e148f68f9123fa3c0c11b8f710ea6101c4f890d90ebe00d41308e56800300b40438003087a02f402780d700023e247808e2f0cde03cc6af40018f2a1a8c32381dd01ca47b441584330312000401a847905c2209c411880d1106489437584c11c0d039635182f301ca3bec5418e2883bb191c3ca8efd1c5619bc02a843303e206247bf803523da10da06bc04f01ae3e2471782b90669035e32380d723da0abc26782b91c5a081433286a3100e1ffc3e28885104a09a462f86870f5a077417244cf866a0aba23cc0f3185a37d219acb01139213942778b051f762bfa157c6471f0e38ac15c8829046e3daa06bc23b01ae0abc15c8e2d0cc638a2157c64709a227240f880f31c51035e3238f871efe38ac33281f1057210ca027c03b0c1a02940fe8103099e013c7ca8f8b01ae3c0c0ef8f8523da3e44152845716820abc7be810b1d490a96081803b0669077e24e81df13ca115c279912303ee2f0a06bcf8b23b6266c11b8f710ace035a027c03b0c1a040c052804f054a47b42a184791f1e3c045a084570669150e15982b71df2042c73244798c8e47b44158103014a10cc0c48001006a10dc0a0d0b302822c0221bcf871dfa394459b82610e9a3e32152c2a51f0607c43ff882509920cde7bd810b1d450a9617980e51df63dfc15990b30283266c37440e58c8e07c424e87591df9013e02b8103118e1834052823b23b603944cd84bf066e0adc15281410c9a07c402788071f123e3c442846118bd0a9611b860d014a040c8ed899b03fa00ec11d805700563f0c17e843d0ace150c33284370ae643540d88261054a1e3423c8a17174110de01d81cd1616025c7268457086d150e7bc810b1d410cde5a382370acd05067bf82370ace3da406bc40713b62e142788b96809f)) (q (ReplayFast.packedGroup 6 0x1e342f585670a721bd48a585ad0a85159e2f587910d6616a44f54543862e1e3432f81f90bd61e443b8820d17be43fc61883b9222114e67dc86f5126213f482f852087ff02f421e411f80020ffc08f447983f21d7c23c876487ff189c498922109f207e429c85df03ee16440a190eb0c0e24040d481ad0f8244340fc8245048e0f441ff8fc88a7313e444883c904ce0d5c15744f98c4e18340fe86b70dba400c314867d210d047e08f833489db13b47bf44798cbe1f021e4c3731d5d0dae2fd86f686b743a47eb42a7852e1b7211cc2391c1a0a9c703435785ae104a11cc2ab108907760ea908482172e046e680f31b0503360858df480072c3412d4001819a08e4001800103ba30bc11c8001000603340ee81430e9207dc24d8f511ea61a8c1ad8f4f0c76199434388a510d61b043bf8f55063639241bb877f1eaa3d3c332863b0e921a1c454883b0b223d0c3b2874100f613e43d1835686b7033411c85db0002000c0ee85910c0e41bc88090eb028607dc3788f5119fe340c32a82450d260dac3ab835b008a03140d487f886b707e47e783bf1e92011405c83ed0622230440b41dd8de23ee42ed81f9023e2b943c685a90f22197c2e290b5008a02e418d89a7105a14e418b81d7201a07741df84bd0cea19cc7a4860115a223041f64239819a000c0008239185e0d541fa837d1e863abc20d841503c607543a48f511ea60abc2a1877f1eaa0f247a7863b0cca1a1c454883b063639241abc31106b60d5c7a08175065636e41168ef087933d443bf8f551ea6091c1178db91de20f242b385730e3a11e22b9ccff1a06124442c45678e020e6458943c99e0e0f240d687a11c9205d4517454397ca003c5494355985e224211cc0cd000600042f48b1f066a02fc3c887710ee60dbc19d83f503f23d0c20d81e303aa05343a983551e9e265c517824722da36e40378bb0819b000400180cd047114ae50d87a314650dae7a18f550ec21dfc3a08a3313c22e82066c0cd06d63d4a23cc1f90d3a091c1e88db911fe2c84486436b8b2241bc88090eb0286177c3a48f510d4611e47a7863b0cca1a1c45190210a86090c115836b1b723bc46ac82c90a55150e7a886a30bbe050c87591010b2241bc23c81f71e861d943a0807b09f21e6c295c3f11e9113e650c8ba288f333fc681869d048e08bc2888db91de212fc44382c9057e0b2c7a48f071c2e0fbc2668850819b3d4461780cc883f25ac12ec9ad0f52265a066cf5304ba3d3c332863b11221d241be86871d5e106c20a88a303c607541db8883019a083456240cd855e199431d86a319fa340423c87990f422f1c5198a9309e232e42e7857f02a23d3444785ff0a2e491c44080cd08ae107a23ccbc9146a2a54373924b19710976448837d0d3a3abc80785171e963d3424e8b17178508e600180010472097221bc317086d09767a78f5104ba11e43c6831703bb1e3432f85a9134e07dc7a781f91e861d4c4d28b9f146230c41a68e8100f6075c18881dc88f3376c7aa84790ea6134618b8f4288f32f145f786bf082509767a88f53163e18ec19a85a90bd613447838437048608ac6dc8ef114b2097221bcf431d5e106c20a875313e2078c0ea83b7178a2f8c5b884f114622a442e787f1219908e60018001045e3bc41238db9048a3d0c23c89a70bbe3d4c086878d0b521e443b8877304723d2c01984d11e0e0afc1dd880b0fc20c4418d843689a30a5c44444798006000423c8f52899f23041a34479848a091c1178db908f23bc223dcbc517861e945e444799e8611e47a68b1f1d5e106c0d681e302ae392223cc0451ea21a8c58f8eaf0a26464425f8f07057e221a21bce49174e3d02219c3111e810cce51d855718c9002e0be81c5009d000e000800306de0ddc00541df83d21422005c1df0219000e00580031d5e106c21980c5185e0ccc21e4433818a10f420d81eb03aa3abc1fa833b05ae05341aa8b10866707ac15782d704cd0abe4fa89f30f4227ba0a6cbe3001e2a4202dc35506a228ba001c00b000217a40fc80c5017e10f4157814d066617dc001859122021d7c83787650c0e12ac32f855f0e8241b442c86b90ef20efc1f68f2104fe3dea001c14d066607dc7dc80bf018a10f415780450bd207e40868ae50f1a2ccc2d487910cbe0c6c85a882d03ae000c12c80972246017402d912907e1000e1df822107da2b8c0018f66866702fc062843d055e07e458f856d1121053605f80c5087a1a1432a83331f7207dc21b8ae50f1a1c9c398831b0a4220b40eb8433029910de05f80c5087a0ccc0fb8fb90d0a04342c8906f18ca10cc0b7c16f13b510ce16d8a1b17122df45638a7287ff34ac203895b14350cce448878d05631c9c58f42afa3b225aa133ca4d163507763a291290ad6205a08fc9a70219016e08f805b15ed06ee1b78eae821b13e408683330f5a2fca0a6c9f513b61e9c4f8411f8f2a3c0c1588e30811f0534469407d8aae137202dc3ff14c1002e005805b022e231c089800103f2090c03e8eaf13ee02f42c48b85174246fc21e405b80b6002c000811f011e269c6178045232207740278a428243225c83687650aae1a0a08fc243008a464404789a7083607540f18121041a14fc06390ff11a6028405380911a5a047a090c747009e291a047c0452322083421e80c70142013c57b82db1391016e00582470001) (ReplayFast.packedGroup 6 0x8fc14e843d008a09040fc82ef247e2f7c18280c71f8602840538111058e144c4ee85f903622eec5fa84790cc2098a163c00105de10f40d8877f11c2403c26b86451fda3bf47c48f7f1f0e3c94715863b0c1906c600085ff148d044600082ef0bd61e3418d87270366103c1608a4281d3000433f811d0a2e0b1c0d8861302222da433e82e7046a08c421e83050cea114433182270ea6212482480e88c27000433f811d0a2e0b1c0d882e7060a1adc19a88490c26024235bc5eb0f221b142e289dc8cff0b1c00082ed000206c416386b716d208cc33f82e7046a08c4168843d060a1d6a35bc00103620b1c0fd88c70cfe0b9c11a823104660b4421e83050eb62d7c6948625040e089a33fc00103620b1c1738233060a0cd427cc43d1666050419d42c7836207ec0008b1f058e04745dd8235046208cc3af876517ea19fc211865d18622242163cb1f0e9206c40008235046208cc168875f177a0b1c0768107017a10f435b866309f219d44a886f6858f0b1c33e826911210b1e00082ef052608d45a38231163e238411982d1058e0b8426a85c520a62242163c4db1fda3c947c582c51c5509a62f582c68363000413482e703611ace3748b00858f1e4435986f283630b1c3a48269000210f43b3811500762f545ef83051fd6031c7e1837d049a0a9c05080a70cea1f043ab866b0fa62eec28b851308e627743b284570bf2157c39f868b0de6228c4528fc920421ffc0d8821b1afa082436e47d38cea1d5c1be88e1054e1d2426b8b370dea15423e6cb690e291d9e000826905da2f7c5ea8001058e09a41be82570d2630dc34e8517060a10f43ad8b69028e038426c82671fda0d523adc51706ae0504375cb1713dd1b0e7228e4105063952228cf151ede0a0c767437f83c60dfc20b42c7858e0cd20a0c3570dee03c4331871501420502163c0010b5217ac3c887730ece09a4163811d14860b9c21e86c5054e198c16082bd081e271a163c0010b5217ac3c887730ece0b1c08c80bd12290b1e00085a90bd61e443b987670b8a2b941348a4305ce1b1436186f50de60a9633d84d684d30004152811d05de02dc06082931122145c58f8bbb0d3a144c2fc80010efa16a42f5878d0f222b943b987250e4617048138bf504921d9439f86f304d10a9600082a5163e1d242288107022a02f421e82c70d6f2ccc44842c7858e0d5a228c89100020bbc14980c1016e0a9458f877d0b5217ac3c6879115ca1dcc392841f0b8216ec2e28fe704d21bd437984510c5619e426b836b0eb6165435b436b86d6371a35bd2072246095a134c00105de09e458f8b4704d21544161824911c21baa152c001163e1a4c34e866d054a041c05e88910bd62ccc3c687910ee61c9437c85c50de61adc4c642a5963e224434985eb0f221dcc37982a50f8b264c4b487a913551f0602980550dee4594331471980c21c623dec79905811ee60f190408bff17fc16047af85861e6620787148f2b103c161477f847a08fc168c8e105a11a360d687148a0319d427c875708ca1d0c42a88ab0d121a3433285008edb06744a987598eca1b9c2b28a788dcf157c88646c7982a304c0d286f686ab0d5477e46459b4a37446e78dcb1b0637146d586450ce71d4c0a4460d88ca2892170c0610d8d09a617082691f063e144318dca84d307c432688070f8a09a43068f8f08ca19ca306c60d1f663caa27cc4f91f0510de21b8f8108ce372a160c2c10dcd10de23084631b9d0b1e15386750eae198c16384368eaf18ec3208ed88ceb19d47c742c7854e198c90e86dd057a19046d580f108ce2602160c2c11c0e0aec70642c1858e0b0477646f79b3637441418daa8dd7027c1f581c903661d04189856f0eb60d1a373ce271df20af479046dd9d7a3adc15e8e008d8b0c140509045018e010c8dd435786ae3e22361c5510586028404f8e4f018d09a66e88dd304d2373a170ced91db63b5c6cd82e11da51b067c88f27058a38b235bc4d90aa224cc49b8939154e24d235acf211da20a0c7bd46a58bfe0b0a351c5510c2b0b0c04f8614854f0a9c78046759dae0a0c79346739f2a3e3c76c8f291ba23c043208aaa8cd3241452a46639c5e194670082831c19191e3208d310415185e6d58dd3058a360a30acaef1cc90b0e30a82c31e060aec79546159e423df415f8ef885870b241618eec8c1b1a8c36182690c8e3b5a070c14718ba02ac070805f00c6135407381d50b3917fe2078b0e8bf73bf46d280f11c0d038638c80e109aa07542b5859c8aa315447818eed058a381a2a8c5510c2a0afc71845519e560b2c70644f99da60a0c79143579e4a0a0c76a43559f160b2c71542a79d6e0a0c776411f8ee22ac41dc4001823e3d441ab800109f20d542fd8f4f0c761d241be841b03aa3d3c67f8d03054e06a40d78fc90de619f42a8874704b117ee08f8cff1a06000433886f30d6a1acc42c894486ab0d541ab45cf94e22e122a8ce171de23a5421bc055166d0d5e08f800106ae2c7c67f8d03066a2b943c685a90bd61e447e485510de619c433e8f4f148610dc74a857381420dbc2a14437a3ae031421b435786ae159e2d483348a7303c470b449d9d463a7424e8e9e86af183435b89ea823f000408f878d0e4e159c2f587910f1a14e41ab855186362b521abc5670a72269c52183570675150e12c84150aa2106a29ccb1f03ee))) (q (q (ReplayFast.packedGroup 6 0x114090c1f90546028406384b7118e3eb2089c1130016098c1ac8b1f0242040c05082430a85098e0898359230a2c7a089c00b06b22c7c13181130241098e1ac800b0242091458f84150836071400080450546028406384af096e31ca0e3cd0319fe2102089c105128101e60e38db88017098c00582c3022601e4197411386fa044c12842c7817a1b62161c00b163e079c1318abb163d04860888a4280f3041405e88c90879002e131800100f20b0c1be825104a61054005817d04ce1d1c16386d102410b1e8f68a3f0d66173a161c07904c60b1c521400b85920b0c08882510836002c3a3407984c60cbc58f8b4705860b2417a838103de01e217ac26305920b0c12882f50e8d0b1e08882c3059201e4206800b0e8e0942131c26305da14e2090c37d07f224f413384e70d9224ec1be87bf07a20482131c53905ce000413182c706fa0dfc22884b7000214e4163869305ce0dfc24e861504cd127646384e71f5a47cc86f85570ad230421bfc6c51fc10b1e30a8a4284c714e417380010aa2290c1be83f904c612dc24e42638a721544521837d05ce0dfc13385511486000427386c904c60b1c3af42638aa2098c52145cf9dfa3b547c58e2b10ea3dfa1bfc00106fa0fe42a882e71fc20dfc359838d9a92351c1c645398d462d1a0c6c5610319140625b84f993ba12742f585c51bd10dfe7528e651cde0dfc74f44e78e362a8224ec6d70d5e2772228c25711c244dc647438d8dae17ac0d4901e81c715f4071437f8d522a0c6fa43598d46290a1aad1a7146104ee05c813b229d0cbe0888b4685eb071403c42c99de23c1c15f8f528583225c87c42a7a48a27ba134c10504d10a9614b8d28809f013c505426980c2071482241c79e9611947a7410b8216071c6dc423992a238aa111d0af09ce089a0e4ce2f04fe3832089c1130835071e29c8f4c819b033474041b188ca26243a1414d8576027c7bd41419ef6027c751405980b2230a088c2391d2903a63a9864680b7051c37a9003147a0a92016cbc9170a1ea45e14001800200b41148001005a09040fc80e9017203142f4805b1666044419a823d232e1d7c5af81471a52197c317876c80b70004016824101d2031405f814105de08f402d875f11c21c9c39580c5047e090421e85e90dea099c2478b0f081e0b0491e9243201a12f202dc335000200b407480bf018a08f411f814105de0fd40fc80b9018617a43c68ae504d20c4419d831b036634f431486792376103c267814d00f6016c1974141800200b412080e9018a10f4088823d02821d7c39386a504cd0506000802d01d20314088843d02821a945234141800203a401681110bd21e345728a4306361e540d9411184822c7c11e875f00bf1c9c448402d805a07ec07480b9018a17a4000805f16be2ccc0a38d291faa1874317819d12a608d411887590669017e01680e9018a10f405c80bf0002017c11986f705de08c422881110cc61f340f181ad03aa1b0c0ba8a051366033c4fd4111a3b641248a9405f805a0004119802d01d2031421e80bf0936000437b805f046a08c4280867511c212cc86f835724860b842338baf0cc62bfc06989e280bf03a4062843d0dee044401680bf0936000402f82e5046a08c428084b306ae050407880610cc5017e07480c5087a1bdc088802d03f602fc2f4849b00021e343c882350462140421184b30cba13e411190b4805b000407480bf018a06c4088843d017200b45b482a700be19d43ab866b03921d241be868708a2095c4519021038e1ad420b832d03aa0bd48598662838f02fc062837d0ebe10f45b484510e9219d43ab92210172030c2f4840f0592198c64790b3038e123c0cb91171d2e254c3738342859319ac34388a3204201540a490d106520cac7898313003b2d3c00e41c983620cd202fc0e9018a10f4000802d16d20a9c05f81b10222093412586f708a2014c19a87490d3a1f340f181ad081e1b0c1ac82c102ea48f451189b3145e13cc1ab402d800203a405f80c50362044421e80b90bd212740fe8b5f028e34a47ea861d0c5e06744a98267066a0abc1be8759222e093434e86c703920dfc20b81ad005a4114073805f0bf229dc65a8d53059234fa016c5cd0a2a0d541c680f1005a46720e4c1fd07c20e4c03d85cf0392039c2fc8a77196a34ac2fdc32b1a3d173e55e85cd0a2a17ec195838c893b000407481b10222127419a837d04ae173c16182668b9f103c05c80bf0186099c2a881c9191e15f48319122893b03a4062843d054e0004088824d04961bdc029849d0e92173c16183588b9f03a4062843d00021e64088449d81d2031421e8001036204443d78a4688f3256c6954475982a304c42c43598d6a0fd42288417065a06b410b86c3101e05d41ac41b18f1a1c9c0d842c78e461be42a8893b0241098e37c855112760f420d8c0e9018a2ccc21e81b1000202fc2f487910b8a16ec2e08ae50f1a044405c80c31486098c13486290c5619e433d87bd247a0dac25e853506de456423a825684c7031421e8675017e02e406185e90aa20b0c205840f04ae11440d98c8f00ae1d4c2be89a5134204ec89141b1836219c413441b18002044452180e9018a10f459987ae822303a406280bf05de0002074c00101d208a40748001048208f4088811d02320bb458f877f0ebe403c393849d0b9d044600080e9047a) (ReplayFast.packedGroup 6 0x3f5a008c01100421e5a008c797038e004400f805706b501b60ca854880bf05ac1f5400b8ba60562001c5d71781000600180011121000e0008b1f0016000c118823522490006036800b015e000c000823105ce0cd436c82350ebe238463d805e80db02bc0008003001601840fd823105da0b9c036892705c2411436284b70bf244dc0b583e50d9a231c2ab855d082e0704559406d80060b9c00580af000201848a982270d02186c02fd13705c1000e00580af000601b411b805f163d01b60018b1f001602bc030806d01ae41141b78b7921d9035e0018b1f130e02ba036c0af0142002c115800300da035c58f406d801602bc03081fb020a106c4fb80ad12d61622016c43706b1000e00580af005a08b411b805f00da018411d82230ebe07ec000841f05fa00ec050874712f2000c87482390b2a4022036c02d020602ba016c377001602bc02f8891015e01b487688490016088412d8001005a017c1fc806103f60ba44968b47054e0b146db91cb06fe231c2c590b5016a0b044fb82e314962df2160c3f9038217ac2fc84d305821abc26a42e9815e01b4876884900160004016805f054e09a41bf8fb513ee1aec5be8ab5143501b600580af00be224429c800a80bf1054134841a805b02bc02f90ed1092002c110825b1d5e03b400083f903f624b44488b47005a0cf41628db7021204144638fb507ee286c5be858b00da02d45258e5d119215cc74e42c591221ac47f18451083e0c1a016c89100020fe4057800b03f6042408288c713ee2e5c5be858b216a267405a87091f5a00b457c84ec80bf002c117875f1d5e017a11cc891083e1c6c3c387891f563eb488340af801602bc119823884c702dc7e181ad239d08e600580010472249c13182668473002c05782330bfe08e40008a4304c720bc0274239801602bc11d8237224902be0578239066902be3a485ff1362002c1318231046a08e4000826711220b9c36c80af0c2e0b1436042c9833a0e8a131c001105e17fc02782670473098c11c800b00020b2411a823105420bbc4938501105e290c30b86c1155e1d4c162861b17c60cec521830508f6089c82484f11522033c71542c98002002c4938001105e098c0278a4284c7098c11c800109ce0b24131823902160a9a164c26309fe08e400581fb000212dc5fa84230cb202d42c58231065d098e3a48239001600041be853907f2098c3af88e104b61c9417380b50952236449384db0592126c1c6843705d2032c5d8438d9efe37340d88f8685d310dc4f142c99fda0e3474f426380020df41fc8239001607ec33b82350d3a106c1bf826305d21aac16444a9895222ec37c84b10a8613e2254c8e10a2e145436484a91bae1372197c32f054d183620d81ad064d15460ad89ee89ff002c11d8235000208e434e82a702160dfe25b851685d31a744d8800b0002193c33b823903f60b2436486af0d96145c696836b071902be0fd86b1046a06040a380af06fd08e600580010aa208d4118823305da20bc2ff8b470c2e1b04557875304720b1624d84b903620b1211cc00b0aa208d408e85ff000220bc1768b470d8208c4557875305d208cc07681fb1fc2186c58f86c10c2e098c00083f911c20b4427f9133092a0b141b58238858b0b147c2437f87f21d7c83686d50f120dfc3b242c59c520b1479145ff8016249c00045cf806623e22b9c64d21b11546000800b0df2150c417804f168e0f24521454383f61aac33e89310c4e18da29cc22f222913fe44b875e858f02fc163449d823a0bba23ac103191d0dae8fc8bb1178613845e642f58bd606642e5400b8016000449682f506d620bc24e811108ea4454448449da22a099a160c8910f8a107c16042f585ea041c00580010d561bcc31586290c4e24c41b5849d0002139e15082ee85eb0dac000800b0d561bcc49886270df218ac17a849d85ce1efc39386d485eb002c00086ab0de619ec37a82a105ea0bba228c41f07a10dae0008b1f06d61144005892d08eb15cc081918488a30dac0008a43105e04421bfc78712a50dae19a8b1f0002002c35582e705da488449686f50de618a4315867b0cf2186c1bf923d08a208fc11e8001014201142348d3d1a82166c1b58c131a8e34ac6e08d4a88a3002c58f800105ce1bd435586f30cf6186c1bf862b0c52114402b8335163e02843a3819703aa320a228c00b163e0004496836f04ad0dfe24784b709ad0d667c38dcd08ca3dfa197c001019a042c25b8bf5016a06b441042f589fe186a0cfcac9153d05960b2819e84c710942138a6c82271ac4089888a838f006c83d40b1899a02c20d3c0a5212d044e3ba81a680170004417800b041a044a090c9a914b6265a089c00b0002044c11f824304c6106c090832f0cb607e436c86d5096e12e44bc82fd13fd044e17a826302260df475781c6865f044413341c7838e0004151800a838f098c17a811306fa106c09080010016196c36a86ad0d5e1b6415784b7035211d40e380f51a8e352442042f582421a8c133412184c6044c44e811304c60df400582411d5e002c00082a302261a4c005800109ce07e40228121136215b2131c26311210b0e15180a12225098e089800b04c60b0c12191248587044c13185390fc9098e00582c304c50b2644b87ee85870a8c00042638a720cbc08980010016139c349826303f20424463856c84c7)) (q (ReplayFast.packedGroup 6 0x97c521415b82b6154427284eb1785056e5e6815b09e22efa03ec89303d601f414a40b7816e10f20cdc151248205843fa8407217104862ef81d7236d025600c81fd231500a63ba88ac804f00643c683f90bba164481b40218032422c0a28371033606640444019824200840138019135d009e0138276803311a400c40218efa00844bf8027812a0062010c12113490066090801923ba008200cc019004300844d44019867a006412e80210c5e1884013802900061b543784029824223dc4be40278242009a00cc1210032009e0e7896c80331884010849b0c5e1b4c31981210e6600a400c8427084a009c001843d18163e5c1398f3f04fa3d7c8f180c6867b008409088fb13490976090802104ba296c4bf89ae84bb0084090897f1331071e2ee914a8043048401089a512f609dc2f08959005202fc47f8121134a13f47dc81f7038e266c4ba890d12d6339c48f41c7805216b400c8027000607ac86d84fd018d008612e8029132e262c2ee914b12ea10ac310862902421a7c4d285770052108c00c80210b5a07dc47f8097121a13bc0378ddf0e9a1d4c8cc887d10fe21843e381c70e9509760908c331349048619e825d12d604841e482ed02410cf624c81208603033c0b041218242164483784d285ff11846ec4121932e253417f814302410bfe0018bdf185e12dc1f242f3880a0002175c379028a1c9c19042e7896e236a129c5e104a50a8634e8cee84a70f8c56d91ba83bb13a45be41b5844240620b1c2851bfd04f609e8287051a3a1a09ece5b05163982046c0ab028e3f542e5400380060bac0dd400383ba0dbc001808d0e4e0e3c269856c818b058c375408d827a07740468a43210a078c27384ff067606d406282f317c5094606783c4831f0f541cf818e836b04f40da81dd09fd06d609e808d210a0d945b581e309ce000c2f5833b036a0dbc2698a43019e2ce43fb87db05ce477c10680c505420fcc26182ff0d963eac110825304a245b4034816301f10bfe04680031c261e42150c1ad1a290a562ee90dd22561442046c2ff0006270c226877506de41ac2d49117033a178425282a10e421b2c14a81e303d61054273833b148613fc1db8a63019e06f43fb87db041a129c0348961016e0c0407c808d02c50bfe00189c30eea0dbc17f858520d616a488b819d0bc20a8439086cb052a07ac20a833b148613fc1db80cf02a20d940de8b43041a129c3fa835100d242e217fc2a103c607ac27342f385fe15fc0bc847a852b0a5420783a28543000c2f5913906de0a8420d425b87b6162a046d16d04b61794046416da0fa41420b1c92302d9000e09e800282c32c249204003800605840b19049086e2a320b1c16100064124544800302c2412420f416182c62f941798163067a15fc0b082af04ce0ebc5e3817916e50cf6179816302c20cf451c42f382c60bcc5f7416382c605441b3833500021e0400190490a7e058473f85390fe61a3c062884917862f5c34b8bb082c70d9c19a80032092134c5178163208d0d9e1b381510f420cd4157853f02c210bc58e84ed07a6168a217c367055e0ebe1b7870521050d9e3d0833502c20cf451a416d976213bc5e1406d96d62f340368bc282c3000c1b783e12472000c69a904907c2410c82a84d302da03041b34003800604f60f59084800701ec0b08be503ba0584544833502c204f45f385430a7e0dbc1fa80c5055e1654001876b0e7609e41c180010f02099c1d7851d132226545eb8bc310861fcc3fd85790d1e23ac307852d0f3a0bc421786e30dc212347fb413d82c20cd409e8597145d04f60b08335027a28ba0b0c1dd02c210da2d1c7a105d22f745e481951d6105860b085d70afe0abc06285a28b2b0fcc8ef4161818a175c2bf8595055d04f60f180c120c60dc409e80b702c2134c01545d7866a287c8bd45a384ce168c5e345958f42099c2d18bc8867b0dbc0f18599028a106c14e833c8a7333cc29c81bc8a031a4c91d44d5810a3d721edc501136a0f6c26a458b93aa26fc1ec89ce8aeb0c9c094831e8ae740d480a454d8e7e16548ca4545a1de27c22a1c54307b60f745274543968a2a3a29ccae913ae033c534450187ba1352035c6cb1f5641b403544ff88a22a2227cc2ff16d513b61748b6a89cf0d5451744d5938a0f7c4db44d392361be225ec82f0979117e52b845f14c911462288a9489532a7439387b10e7a41448398247229112162f3922288a31e9454844379526107e3d08a9487ef2a5c3d58a9287cb18a431786f3118d0ef62758b88871f07fc856438d83fe188c0fc86350e660c7a162c55505890dfe0208c6e8587042416142f58a4a0bd21bec63b18bd0d860b6922a84db07f413643598abe29e219ec3610bdd0cbe05c89d0860f121446942ff96ea1e945b842d18d3a0b4217ec6fb17e5017e0e98c7700be22f2174c7a116e90b8e1bb872922ed0b8638e82fe84730f3c0ca80cf04720e3a162c553032222b47f442c184921d9211cd0c5165903761de80dc82b303440ac84490e6a4412113c8e507a9088e0178ba6801715d400541c78a9a33ea0e0c06f22a904160828a3081af035c5484159a002416c56340ff81a205643ea80fe82d71e9c5da415990f21e6c86b410594661e7c51a410397a21e7c5e940d7952a1e7c54940af8e6e151202ec05d1fb1000e2ea8002803f031c88380a10ac2) (q (ReplayFast.packedGroup 6 0x437427e8ff5152a29ec5408a6b015e29420d3c0af02f9040e08185812345053e519806f176d03de009833501ee01ec0098be50c5e000c21e899300020eac1038b6a81ef053c0098be50c5e000c21e8993034e28bc07b8a89037a109c5b541bd83aa000c1f191c10b160f1489786d9158a00ec1b78d9481ef2c441ec814f13de033c0d38a2f02aa06f43fb87db002618bc001843d05ae35ac07b84df00d201bc5d8836f05a20cd20d3c62f000610f40a789ef16220b5c0098be503c634f40ec8747151208e40678b6b19161b6456281a719a608fc70d414f80260cd447a862e802718bc009814f0115061e2a191ba829f18bc0a78003087a0bc45b580131326094c5f381d503ce2a244f783d716221b1412f806d819e383a009c63517c618bc0a7800305e22dac2348bd70aee2f0c2e9851b17ce1dbc39b85f313260edc00985c50ee61dc419081e303aa079c207840d145e2a244f78ac1032a054403687f50ff61f0c47584470f3a061c36f85171a5a13bc897826900760962190c0130ee617242e283b70c6a2f8c317814f00060bc45b5846917ae15dc5e185d317ce1dbc39b882d025a010c190912f0a2634b436f89310f3a1b5c4718e830f190c8631782f11326165419082ed0c5d004e317801305da264c31782f10026079c2ca8321a41a0fca009c5eb0c5e053c3c8800305e22dac3c789930c36168c3578657227a2f0c2348bd70ba62f9c3b789ef060a0ca48dd83211512126401d8d3d145e01b40098d2c865327bc3178003035a010c0a2831b225e28bc0028d2d003e01b454443218c5e053c4c9800304a60bc45b585eb0f1e1e4430d85a30d5e0c844f78657227a2f0c2348bd70ba62f9c3b791bb105a2a240f1840d145e0c740368045225e34b2190c5eb000610f41888313000a20b42e5840f04f50bc64c9862f0006053c12985eb17ce06742d4906b12ba195c36b913d06261abc8d986c51a5a144a129c5eb111216a4835861b16de1ac432b842e831f0fe4393816189d62a7a0a7c62f029e264c0c7414f82c218bc001843d1326094c5b5814f03aa16540618be701720f144f785970bca05f424f86f5179a097c16b86e51e1d053e317836f145e2a240a8825316d606540b085e70c5e000c21e84151d5e0edc4f781b90fee053c588888904be0b5c06786911c161b7c00980e70afa2ec4891806f1b51094e51781610bce18bc001843d0eea429c129819d138602fc5f18a8900f627bc635835116220b5c0678cf91c2a280407341618c5e264c0b0818f83c634f4040813a82c30f745b585e70c5e000c5178161031e0ca40aa82f108d246ec05c882d17ae2a2445a819303322b4c2bc83cf219e1c9c39087f517c60c243f588330e720d441bd817f0662000420583890c410bc6317836f0c5e000c21e83dd16d62c4412f85e71112063c517809d06420bc40004321865218bc001899315424144120856d17c60d4441b42f1802e179c3178003087a1c9c18d8be306a23aec1468f1d0f0e02fc314418f945e18bc03d8be707ba2dac0418a8915821fcc41f83d70ede06541ae81610bce000c21e846917ae146c2bc8b111112097c1c882f1031e2f8c393893f0641063e3178003087a097c41e8ac10ff623ac3fa83d70ede05440ca85f50e6e1f0c3ce818f088e1b7c89b8bcc82c30f745b582d30c5e07540f3840f08d22a244f78bd70bea06540a88be70a3615e43b783d715821fd43fd88eb08ba01ec2148be30e6e1f0c3ce84470dbe2c441ef80cf091e15f40c38bb109be01bc0b0445d87ba2dac31781d51512103c5f383d70822179c001843d132615b45f18b1111120d4478b43dd813a179c3178775214e2f8c5f38253033a270c544807b07ba00845178c6b06a2117420785a91a5e210222ecc75204900860f1802088b3117422c810087bf27bc5448b11019e2f9c1ef8a41179918be3178be68c6b264c2b646338d9e01aa317cb970c5e1e8c5f2462f932618ae2b68b1e8a272c445e686f50dca27bc5e6851302b643ea09dc0c3027506860d0802a84f7005c315827d04f63252315ccff05023232314c0430356210488346219c7605d473646179ede1d447c74615850a3c2227ccfb90dad073e0e784f8800f40840034613814a0694182420d841a0d7c18e460f82ea182e65f8074827b04f47518e5d05123a0200cc019129101ae00c806a890b0064242444b8032112a131c01904c5047e00c811e8277006409d4275803209d2267c019099d0d6e00c835a8bff0064554426d803209b22f7c01914390d6600c83588bcb006441a45e18032206a044c0190111175e00c878a8adb00642b645a38032461a03fc01900fd165e00c90e88b2b006484a458b80322b6a103c019040d162600c90c68aa300642c4454380322c2a29cc0191905148600c88c0877300641dc43d180320f4228ec019223113be00c916c89db00648a744eb803242d2269c019112d129e00c860a893300647e1448d80323f3a23dc0191fa1113600c8fac885f006431b402b803200aa213c3ab0001109663e89310e2e1482211c6232429107e2d484f887cb0f9477582811e790f9614682851d890f6e00188e88793157c2b28840878b02e40618366875f341c8618c5286cf00648748fa885d30d9c1748b72873f254c3b0436789da2db219ec035027109de8bd8a2e84bb327464f85ca839f) (ReplayFast.packedGroup 6 0x3c8413f8f4887a30ddc1e8875e82cf2ae40b383ea884f1894248851c884b196c0fc81a9035e407c8b782ef09d62102211c63f08ca25da205c4b7133509e651a840b04f2286c48487a70ada28c2205c2790a550f164e08729063d022e82a808b0a4109e61e28a33121215b413c43c58f42020a1aac1d507c60f1213cc355010500860fb8021163e46240a2853b06f212a2035c06b0879031e13c80c684a709e412943df84f213e21eec279116909c613c827087b309e4309420d841a10f2014c27900510f5e13c849c803f09e400f43d584f21c5a1e7c2790845023613c808c8007000c21e439184f244ba162c27905890dee13c919284c7098c21e405b84f2016a182c2790609044e13c811286bb09e436240e184f20382198c2790c3d069613c81a484eb09e413a432995d610f2136c26d08790c86453843c85e317bc21e42ef84f2299a0c0c27903010b468d8843c854709e4444429f84f2186a14ec2791a510a6e13c8aa2852f09e43fc429584f23fea149c27922790a4613c87ba84e709e4456426f84f231720a3c279028d09ae13c8bd4847309e4914422784f2222a103c279207107b613c8f0c83b309e44fe41bf84f220c20dec2791549069e13c8fd483271b2c21e4191854610f20bec29f087905ce14b843c82df0a7421e4131853610f2060c0c1087904be148843c824f0a4c21e410584f209ba081c27905dd03fe13c86d881f709e436d40db84f209ca06bc6cf087902f613c86d4815f09e40c8408b84d610f2035c7710f0e18ca025d05f0bb2161c410872523ee178c045905d0f1a012c3b984b122ce01ac21d408ba2121cb45ff400b810603dc00589f50bbe43ac0f48509187e2c942d6810d179218248ae8bb917ba2f4c26f808a8017002c4ed816f0f4e27c447e856c801707dc2ef90eb111a07a42848c3f164a16b42b88609015e2e7c50d8b8516fa2e245c78737001502be26f915d021a1e9c5e28bb517b22f3c045c1a708563a7426f81b3025a02f408e848b087a0a2c742400b89c210ac2e9851b00163f044328869211a21ec0b98168810703dc84981430116151404580f703d6050c8498003087a07dc7fa90db119a041426f808301ae02bc27e86d922ba036c5db814f17b62f1c87f850281b7036c3cf8bc9162a2ee48728bdc81b72f145da812717b102be0818bf1176a2f3c80081ed01fd020e449855b028607dc08281eb119a436c7fa85df2126000c21e9049010604840088fa91fae16744c1812d02fa48f421280db17e62fbc5db8bd1015e2dca06dc15501b62fc45dc8bd317ba0d446b185f10e1e116a06dc79f16e22ed45e783ab00de263a045c0f70bee000c0f5902f0aa6031c86e84df1fea316c21e80fb037a022c5118bb916ba2b043fb87db1ad62bfa045c0f7037a03ec2fb800303d640bc2a980c721ba036c62d814301162f745158bd916ca16045608bcb0fee13f41b787db1782419416981c0811703dc0de80fb0bee000c0f5902f0aa6031c86e84df18b61df40a183f5011628c43d9899f13462fc40a8806f11da2dc456087f50fee1fac3ed9015026204bc8c180f8818f4094262408b837a03ec0f590dd09be40bc2a985df2126000c2fb81bf1fe2031c0a885810116064c2d381950366052c09687f9202a1dd43f48b6315ba13f45b040c7a12603ec0de81bf044e237c0f5902f0ae2437462d85df146a076439b887d10ce081c0f590dd09be40bc2ab855318b6177c00185f7093610ac14a84c5034e128450881b30b4a0f5c021879d018e44bc504422790da3fc40f590dd09be316c2d0859f0ba6022c51384fd21ee28a2045c1eb02a206e41db808a837f06f407d81eb21ba137c817857110b61f9c0df85d3040e0544037901519f614a48254207837a07ac817855321ba316c2fb8a35144e13f48128a29142202bc50241bf90ee07ac817857121ba316c2ef81bf03b30764385878d15a606cc25b812d02d2289a0ecc6970a62289c0968b03036506fe43b87e70faa216c0f590dd09be40bc2b8815100de33ec1a5874f0ea64194296846b05a611620dec0fb03d6437426f902f0ae2154c7fa80db18b6050c84980030bee27d44d989f113da278c39b81510a3606f426289e513b2174c215876f032a0f5c0df886510ee05a46428696837f17d47f888df0b5606fc3ce848901921b7c03e41bd8a36054439b85f50bee13f481289e713b211243e187f5158103ee0f5902f0ab63fd486e80db18b6177c0a19093000603ec4fa89b313e227b44f189b90be61cdc8dd8083130604b40aa8351096e428422d40fb83d6437426f902f0ab63fd406d8c5b0bbe050c8498003087a03ec4c1915d14fa27ec48e8a91150e29ec215806f034e20b412990ff025a36bc6e58adf050a1d3459541a795ca2b9c56940fb83d640bc2ad85531fea437462d81430bee13f481280fb146a28c45088a2313f628a40d38fa881f717dc0f5902f0aa6409486e84fd0ae2156c7fa80db028603ec5488bf117b22ed45e78b7101063ea42f9851b0892055439d822702f903ee2fb81eb205e154c81290dd09fa137c2b8855b0ab2155c7fa85df2126000c21e81bd2092020c7d481971fae358c1a884b7095605f44a980c9247a1e348e591f305ae1dcc385872f00c2178434186850eaa233c46a88df0fb603ec0378baf17720f545ae41bd8bee07ac8178553204a))))) (q (q (q (ReplayFast.packedGroup 6 0x15742a9804f090611f40d68117247e1632027c009061e0c541a281f90b8617042ae855f0ac2154c123842d0c9608bc23f91eb0586005c1d2827d19ea345c6578541186a0e241658ad880130d142e185c10aba157c2b0855300120c4418b804f0322120c7e28413047201fc1208017074a127c67c8cf5045e1a7403e895507120d1c509834f141d08e60c885530aba120c027824119fd064611c819100120c440278239047e33d467f83170cbe0d140fc85c30aba157c2b08247045a32bc1a385410526345c341831908f6005c1c482bf15b108e6209823f00fe127a027c00906220b4c027807f002e08e424e8412857b34dc1958cc0855302dc015423983f225e40fa819104fa091c1168c591a86352c68f8c3d196a00dc20e8125013611c427b404f80fe002418b85611f8a154c2ae847f09060b4c1a281f9070e11e4209849f00fa192c161804f0472280a10dc5c30b5e06ca004c137001201fc00b8d1b06e2355a09bc55d0aa6024e120823f0905002603f8017068a115c21283af18a6341c3898037109a214c42b90210fc61f44154800901da0a7c04981091812306c61a400998a6005c0228391186a04e409b8009024a33d41858cf912aa091c1168d0f195e19ac15e821a8553314c3898855116e192467f81910552344a212c42505be113c14f811b18f1113e28f89ed00fe0d14209849f05b60b5c03e8af2884b01fc1c3c01706e309f4209407f868a07e42e185250aba16bc2a9923f036601fc4fc4345868a0ecc14f850509f6141c0fc85c30b8216bc02284b706e2091c122822f04821a7424f80a50366122c7db9053070d0f960c6847904f10e1e20a80ac86e30a7c25b8045076607e4292855d0aa6120c11f849f014a113c0154345862a0c6c14f850503f217042d78553068a1e4c0d680b902960dc41c3869d083602b21c3c55303f202e4227814a86e309042274345896e0a7e2ae855308fe091c23e425d84821d9212dc51318f105860f5800081f718c407d415b9b420a046d9407d86de000c0ad838f01fe0a7c03e865b02c101f603e815b0c1901f612d882f02b6000c07f85eb053e0e3c20785090f1e13ac32d864f0cb201f408a811d020e424c1f2848109b2097203ec00304b6103c07f85eb02b62b4c0d9804307220e3c14f878f09d6196c284882f07ca01f212dc15b000603fc2f5829f0f1e105c2e085bb035a1094193415b8006195c2ab85eb0f0e056c20d8eaf20ca07540d4882f060a0a4c6c8850904b6324c1c885f9008a09ec2e5425b8a122774298800104a7094c80f8d0d04fa338a129c01704fa342a0adc5570f0e17ac32b8003052612c40f5840f0232078c0ea81a9035a09ac6c8850904a6255c4a9815b008a0c444948241047e02742a18abf072246341a28be104b6235c1b885310dda31120adc50902b6172c0008017050231346538c910ab232643cd803b070e28540ba8bfc8963155c2f584b10366171c2e191bb013a20bc32b800305261e1c1768305231a4114022807d80fa2774298852a896302742ab882f0cae000c14987870bd6010c0d5831b04c212c4357901f0cce254c2ae8001002e0a042ac8115023a478c23f836b193915661c8853113ba3272258c4b1000509761b5852a82b717e42de85b90bee056c1668d4904ba0a04671455781fe000a16ac2d513b50dc605080b91a5909466408c67051a31e2069c251149e034c53f413b86e204ea253c4c3094d126624c8905137915166f58dcf050a36ca2a1c391231a14c44ee8d5c8a77028c6ca43038bce07e47e985cb06220c0c2af855d0d061212298c4df02b63eec062452b9cea3a7c1408e5e891715842ae8525091514a62ab855b00cd13e627c86b482c7334c328828d02c50d5e1ab8529050a0a3476145299e720a04774451d9b2e0a146d1416382c6334a28bc7150005144e1408c668a1303fc35785b10963195c6c843e592620a4a011c14710a2008a162c00303d6177c44982c5082d0e5e1f28674858b12c41cb82c48a0717744a98ab684e7255467c41059f263db43a68f728047051c1398fa5020900560118015157d13f65788f48850f0a1c75f44f989f20a141408ede89f33afc1468f2e89e317ac270c0290f2106de38581b6898b015c3cb44b18366010c0f6445b880600020fdc1fb08b5109e30e842686bb0d7400144238066108a161c0450585063e1c7818e81c30384001432986be0ca2131c0c104c50d662b2835881ab294c4f489bb01aa272a255c5b30b6912a6037835313bd127e00b849d893a09f41428d12893b33fc13f8d4e893303b4334890514b9122e033802a88b72e5422d448988c2119c6d782811b390a261448c8d19460a2c64a428985120a1c1468d128513353c1448cfe8507259c00b8d4f0506325213ac275052111266618cc90f0a32d21a4c5c10b7e11241a48d4a83b3051c0ec894e8297052c09f802a88d71224245846b1b31122e144828b1b3512266df8da3050e3742235c28d1b711176184832488b70284030802a88b3014c40484ca889335c46b785ca888f343c68885ca831b154c0c6420d85f6083202ec79700ae017221ece6b065639b21dec7070ef50db621e83bd06d910f607b84f113b50ef607b83bd0afa2e121dec3bd13b510ee3ba82c8876b18ec1da44298cb602f21f5c3eb08523d5c13e8f2e88530a2c30a43eb9ef6) (ReplayFast.packedGroup 6 0xd9422f41e5a06206c417941e1834e051c42c41d18b320742035c78d00d61e3a0eec3792292091c19341d187021402063c6ad0ef500460ef8fb90bbe17dc09081d7133641bc00883b3017212dc2a980c707ba1e3418d8182836317f4076800a832307e40fe86fe831f07745c4418d808a0e420c1c6f70a3a0a341408db482fb3c047948e2f02923e3a0a1c5eb0b520f7209bcf8f07f63e0a087c1eb082d037612682c081ab0ea406e40b586b20242051c057005501fe03f8067054d009e3938377004d01fe03f8373014502b6393838f0ad9028e051807f015a1a4c6178727031d02b603f889d014701fc0a182ae80ff0cec033c5fd001500de0e881e103c6007c0fc851f13da06340c1897900ce00dc62b8c53185210040568a6e80cf0794000403780fe078428f89ed031a07e44bc81d103ca078c0b8801f001240340338d0719f2346c61a803702721f7c22d851f0012403400f8d07006e10744b18a6f23060c440928cf480cf07e40f0851f13da06344bc806903a207940f180090146019c2008b7b14de2e34279836506222e441758b930ba2226c44c87dd01f202b60678af28147147c4f6801f1872028c1d984b7051634e2051c55f0aa615742b08c3b0a3e48fc00b82ab080a2bca03fc51f03c6007c2e085af0e1601fc67c8d2b0f1e10143c08b9280ff147c38581e503c6157c000890b08061d3c5c840678a3e07440f281e30abe10045378b8d06ca242c5c8401f80ce157c2e0801f081e079c2a98893047a170c2df85b704821d9403f83a304522da491f8303066901fe11e80670aa6224c2af82410eca01fc00b8049839e000a00fc5c30b5e01140d9831b061e012403380030636154c4498001003e02b403f8285002d024e2e185af0f71019e033811923c9019e0b7806704360c6c187801f015a01fc051406780ce05f4302810280cf2c7c11e855f0aa60972024c23f045205f432d800903f215742b0804901260a4c07f80b50aa2041c03340b58aba2afc1c884970a223fb463f409382fa02fc08140498abe154c11e82410ec617042d7807d05ce1e3c19a401f82de0904022823d001207e42e185c10a4a15742b085af06361e4c1d283a1045202945b4802b047e019c0838391013e051424d80931902157c2a987630a3e002480680b50092007a049c55f0ac20d1c2e085af0f26170c1a48c1d1a4a0af44e98a0c8093012404984650e862154455837d1afe1d4469d4093981e1d4461240498abe15841a381b1181e30346008049012502d66958d431a96355c6098751036102b62af8553047a09043b185c10b5e1e4c03f80171a4e0ec46a78d7b07121e045bb407f82de01140fc8229014a09bc11f848a809f107401b85cf118a2132004c0b50012147c469807f009e090411c91e4809f0a94004804d03f2149409b821503e6002403f804f0efa147c469869d015901fe027877d0012000c08782150532002400180d5021e085414f856106ea013c026851f11a607e429285530966029401584d5010a01fc8b883e50f0a318c60f817504f1043e004804d0a3e234c0fc82410321035618d830f01aa000c00482a5009a07e42928215021e07ce12c8085014a00aa087c009053e157c2b082a5061e0d1c18d804f03e645c4224810f0f0a17ec03d410f821e344a152c22f045a0b720c6c1450319013e28f800911a6013c16583b300ff002428f91f5062e0c6c0f9831104820f94152807f1a250a96145810e809f013c05ac2450595013e02782ca815b3ee4056404f8a3e002405a804e83e7157428f855300120c1c10a86950631013e02781f305f60a9400482410a3e234c24f83b283e704dc027830f0ac2002428f82cb23ea3f1429285230612234c22b81f90b82157c6c2822f09de1a5412086a1090a0a7c0f9821507260f9420a84011741085628f80b5093d07ce28f8c531a3632bc604895503e6014c0178075146e28344878a2d0f921c443868619042a281a14fc29f19f10b2e004804d0a3e234c0fc8190853f34ac28f828b016a34e211cc55d0aa6141c88f41918a4a154c05c84b309aa00aa09bc51f00120ecc469404f8826013c1698009009a147c46981f90a4a157c2a98137093e043c1458d2b1a3e12cc052802b043e1354117807b065632d209bc0090a3e02d2087c00905a6013428f88d303f214942af85531a72349c24f84b3014a00ac10f84d5045e0e14661404f8012170428f855d0abe15842d78553009e36140878307150a08a43c98d391a4e0ec41a380931985043e004804f0a3e02d4689404f809e035467c404f809e01fc06aca85047e0b72049c32b169901fe00486bd009a147c46981f90a4a157c2a9849f09660294015821f09aa08bc2a0807a809f1af402780030b8216bc3c985c302de33fc67a8173002e0e941c48b58809f05bc2018cfe801300242094049821e309200fc55f0ac20d1c2a987631ad234cc6908cbb1aca1e141958751169900260048049068a07e42ae8553003e04dc24f923f014a0a7c0848117091608bc241401f8aba154c0498009061e0c6c0fc8523009e350c6ab8cff1a3e107432486fd003e091c32584ef045e304c6a986a1196a2284265401f80120c540278d2b0636355c2af8d850cb601241a281f90b8216fc2db855d0b5e154c241847d1a9606b44bc811705261d4400f8c3d09ba0352027c009068a)) (q (ReplayFast.packedGroup 6 0x395418d8f96808f001c0268661032622c472a831b050d01060038f29047e37441148f01057e090424d84b3026d00c60fb8000800f018478080070dfe01541b88d4f1aa200c43a390451ba20f64020403180c23c047518055000e028437f81910062353c6a881c3035e02bc1d980410162374402b804680c33a8c02a800701421bfc0c8803106e2353c6a88061125e1c640e184cd008f21640d3857b0736098a020c0071ea200c476c84cb113e0cf201ac37102c2040a003c0351ba200c476c803d067a049c3fe8f29000e3c0411a8f8f0cca08c40748f6e807b0dd41b88102807312cc0238390806b0dfc1268f8f06e2040c76c864100aa09247b782050ffa40841198f01000e306419b8f28806300c46e88035049200c46e88035069e01540188dd1006a3d4437f824f1db23e3c01d80a106e2353c6a882b3030a448c22b8319168100d602a80311ba23dbc02b8ed906e2353c6a880391caa00d401e80ab011a04746a6807704123e5c31c864d1f0611dc8fa8041224e14dc29a809502ba46840c581a904e904760188dd100aa08ec7808ed90ffa408460c8336811b00f476c80391caa00d402a80311ba2015c7c483711f1e19043328b5b1006201c19387e3110a1a2422b84611f06010432e8443224e02542938171024604d201eced90072395401a8d1500aa00c46e88f8906e200ec051812302763e3c320866516b6200c40383270fc62214344845708c2448c7c181710cba110c293813480733dbc0188dd1011a3e3c08e87fd027600c46e8803d00aa015c36f823b012a3c0409181291ec60cac1268f510266202c01c9007194104760468f8f00623744810823b1e023dbc02a811d06263d8c10c824d1ea104ee12686fe823b0e3c2ba80a2811b01540188dd11f123b6436f86850c82199401c8807110a1a1c3448617011a3e5a01cc03d1db20dc4102820900723e0c0508abf028a12b4262915f08e9023622b8461088a3e0a03bc2031db100c676c8031023a3d4403b84f5046a02347808f6f04063b6402a87fd204230640a0408d823a092c7a840779f1204747a88077037e354402a8d4f04de1b7c1b880ab028e31cc0d1808d037a187411a8f0100a63b64018869b1f061934231824b1ede04ec30541bf9db208d478080311e5201c409d824b1edd01c615f83bb10221f3c354805300ea01c4274888680ef3b640188076823b01a47c480550dbe0dc416986ff023a06fc7c788cb04aa1c640a3915e837f047402a82d301421bfc1b88d4f1aa207c478084e304de06fc0a381a710b240ea0f8ced91f1203d4018845908ae118c7c18653008e0d94221411d9f1203d402a811d1f1203d407582b71ef609a475140eb86e2272202ace2f01d63d4402a8dd101de01fa09dc17517f5015601d80eb1ea238bc36f837100aa3e2407984c113ce3eec26d9233018a114c45f809680ab00ec0758e2f1ea20ae476c8055047608dc7c78f6f0c8220a437f80a506e204ec55f405581d61bfc7a88e2f1db20dc47808055056a202c3ff83731ea207c47c18ae1096611cc5de8f8f12e23e5a1b9c30310ea3e0a075ce2f01d637441bc81271e52377440c880d04660dca1bcc0eb1ba238bc1bc82331f123c0454186a10d522d7c794437f80020df62fe808286f303ac6e88e2f1db20dc41268f8f04661904780837d060a0dfc1bc437d9c5e3c0476c84b306f33e0c01c8c0281d701a4075433d84163e3c57081f11f0503ae6e88e2f00fe03c47c48ed9006203ac11a8ae11e021c7c7c140eb9db238bc6e8807f01e23a8c0d68e551f1200c40288f8f0c8203ac1188f6f02ea0824307880308ae11943f18f83067a149c7f940eb9db23e3c3208dd1006203ac717407f86e201fa1bac00103d63a8a1b9cc551e010b367c784231f0612cc16643719d4607a40004365a0be00021a7c2371e010b360348f8f042619ac2118d5904b23e0c409900f110a115c18b82878d1218f47cb419388ae11942208f82823b3c041598acf0995046e765827d050d045e4d589a10f4e25a2084c1930d92019403e81030d62046c0c986c90b1a0196318811d033216241588109022e03b408d86c900fa1aac166836500ca12541a743658d9217ac294837108a60d921b8c6ab0d9217ac24a83658c0e1432166c50b0c550476364807d0bd60474006901e823b0ac41668109023a03b436481930d561ac42ae827b092a00241a7c0670a190b362f5811b0366010c35686af12a60ac436481930d560e4430389dc82370ac4364807d03261ac42f5811b03520b3480f834f07ae09ea1a7c55d0d560b0c0048a5e85631abc35682b1069317ac30481a90a050ac636486ad00fa17ac158878e8393072470b43458cd610c4344413d8dfe0294144812b02790c660d281ec862b31cc24780e6827b02bc0d7813c814700ec05080a2860f0fdc54543038966011c0f642ff80fa12dc2ed860885e7140426942eb8d6202f2173cf6b1e8a09f478c42df84822a6216ecee11b3d0b2e25b85fd21b607ac00582d705b62bda160c2c11baa119c7cc42c188c60bfa09dc12b05120692040c08102750af6001826f07c206fa152c28b050a390a14fc2a5053d0aae13e8db4854f391c13e8e4a853f3cb414f8f5e854b3cb4145827d1e7d0a7e1428f1085271d1410f425d8172052a11cc5e90979086e00b82df04fa0eba0f9c8d111ae) (ReplayFast.packedGroup 6 0x1f400e803f20d60674576405780061bfc617820f157610543c68311007e0d7455f81d500ae0fcc1108745068e15ac89484970d2a14541b5833b039e290c16b8f0a80af1bfc55d84150ce219f412c8069000619e433d8c2f0f1a1cc418883b7041e078c0ea83f3043e06d4030879711ba11f426f805680c7386c1428e0a80af0cec52184e709fe0b5c1804041876e061c020403f86de00d455d805707ea02b40ea803f0675018600e81f90f1a02e418884ce80af06ec01ac01d07ea07e41768241113a00d4207833b030e00fe27f800f01ed00d600e8241113a08a4176823f05a6083c1b7800303f2080420b83b7006a0fcc0ed8e7306360c3c05c878d06b61af406481cf051e207440f82cf087a01ea01ac20f03f2179c261803f0172067c0d980350a420c4457282c301520d1c33c844c807f130c10881f906360c3c12e82930bad00d60fc80b9033e13b418883610ad2133a00ec057000a0ecc2f380b90186021c046801d03aa06b40d483271a2a0c74393803f0dfe0a0c89c840f084e00d427c8d35008307cc1e6403f810e00740d6831d064e06a406180b900ae00141d986c9095e1e1c42082f504f600fc2078034803b023404380c30172015c00285e708d2010436486cd096e02b403085c315a606ac0cc87211a2a007427685e1011214843a284550ade166c27780851a81018604380570082106c05f83b3095e12dc36686c9007e023406180b9000a179c031882d027e02b420b87710f0e0e3c18f816d00c2178429c9145044a42cc639811f04ad018e0318840811b015c1d981eb05fe1c52043c36f00ad00fe8358775033a00fa040c4932269015e02b807f86ee02b203bcf871e6e0a04773405780ae077c58f406384b6005a02bc057163d01861af8d35094e11a454f838f064e0c7c2f0802b0a42051419f854f08aa166c568405780c2015c25b84af06921dd41d9810307de0b2c1df8eca80c3102c02b40598ee21e1c22e405787661bfc6178b1f03be040a008c2791f722e7c5c48b7d00de1604008405580aa3cd41408ee480ab0a341428ec0809b12dc2578348802300445394047896e1bfa020c715076500fe164895d07c2103c1898e72806b1c0c184872f061a129a018c4fd1de1001e03f8001000e3e546a78d510bbe00c47a8803f1c5e3a8c0d48fc9006a18040778dd1007607dc1b880412296025c02c86790de5010600386f51f2900fe01f81d71d4500fe01a80071f2a0dc484d403580623d447c480f301ea38bc6e88ea30002075c3a3403186ea0dc475180351ba2010408180311e023dbc02980071f2a2da4794816f1db200fc7c780471c5e027c7bd82bb065a085c489880a808f2c8c0788f8315c23e22020c24b006a37441b8823d1db23a8c0038f9516d23ca40188f011f1e040c01fc20b0ffa40842438d59029a38ba01ec1f704f100d675180311e020dc408180071f2a2da4794816f04923b647b780351ef60ff4196824d1b863e3a01ac09f1c5e09347c786410ce500c601e80311d46001c7ca82331ba20dc411488f31c5e014476c82351f1e082c40287cf04623dbc1d980c1035a3954458845708ca10fc7c14031807a08cc6e883711f1203c47178ea3125e09a41188f6f06e20ecc0d681cd03ae055c72a4007800e00fc01a8229006100d601f8007045200fc01a83711ea203ac15c82ad056e0b547178f29057a3dea01fcf0100823d4401882b301d500c67a8803500623e2400386df06e203cc07a82db008a38bc6e88ea30142063402b803f06da22fc0eb80e32245010603f80411ba200c47c480071a9e35440788e2f1d4606bc0d68b271caa08f4794802f1ede05d40384041847e001a01ac413000d00c60038413000e011c780822f1f1e00c46e880351ea201040778e2f06e2063401c849b1f061d0c31f846516a5011e0188dd1006a3d4402080ef1c5e001c75183710566132c40587e1109e011c0c68039035a126c7c18e55026e10d41228f971ede0c441118f62808f00d47a880311ba206240188dd1006a3d4402080ef1c5e3a8c02381c50996202c802800702e63ca413283830d520acc050837506e2353c6a88887097e0fb4649808700c60134300856f080e0ce47b7404d8142071404381ef06d206b41d98fc50a1d011e01a8f51006237442659021104613247bd404186ea01041b889da808301047b78035080e3d42020c0311ba200d47a88007048a08ac78082b3059900fe001803f03f2028c0c680410afa2e52020d12303c60202018c007009a0dc401f80410062448a020c035000e091c7c780471e0201347a880411e520ab4354837108ae11cc7c1863f068a2cc424d818c809b00d40208007009a08b4780404d9c5e3d4400382130cde241c4058813048e401c44282431f1e3dbc10e8f9706360c4472a8f630656049417b86110ea605f2023c22d000d01060038173000e00d47a882471f1e1994121822d1ede3c040208e2f008e3e5c10e88a32042026410c8f7b1ec60e4c1374047800e00fc1238f8f04863dbc1168f01008238bc02b809506e20c6c18890d51249010600384f71016204c8038885043a3e5c18d8e5506223d8c195812505ee18443a98642806b3a8c0038041006a04ba020c0071e5208f411f824104523dbc6e88f8f1e0220ac02982bf0776204440987cf110a01040238f830c7e119434588b10c2e))) (q (q (ReplayFast.packedGroup 6 0x29ca058c00307e102ae0018b9e8153000c5c740a380062e8a04fc00316a902760018d4481330d7c19340978e02494204ac3530781020607f83ad0101021e0438bb881270f1c6b3408b81160bec1b1839905c20246178826c8117022c82140878122021c3d1800f12e6009c5db409182d6021a046c0d123021b9488d408780062df2042c3ab000d020e06082a881031afc003406b8bba1644628872700d6144203ec1550a7901ce00180ed00ba063a031c2710dfd01860ce847a8083010438a405b9c9232a40928432808f1bfc6dc8051019201cc06681ad1c9232a445884d08083188c07d403582a233ea007c003163e01fc007402380060fa2007c89100072444001400580c205d4042400386de01040018005006a159a001c1eb0082003c28b82c50bee010400785db008e043c2fb8003081e008c02bc5530c0d011e00184150512008a020c04700fa003c417801d0081011e0f582fe80830cd401ac035008e01f40018063008212441bd8005079e0fe424682eb09760674164847b0792254c207876106262d3a023c00f008e1bfc052800302560a240f0841a808f021c2f48005033a445c001805b028e07f402b84df00020b4c031800f16be2da430e86b906b2254c04880dd0eca145434283430b9a024c064827704ce011c3c18c1f1a7205d464081ad18c5011e157827704a203f43ea87d91fe2217c0238bb317da2a3403785472301016e02b808700c600140078003050612d488b819d0172020c35391db0e8e039c12b83430d321a4c24640578006003c03180870102001402b8283222e06742f480b901061a9c8ed874701ce0c5412b83430c4e24c41dc4057800a0abc00181fd00b606742f480e116be48cc30e80b500ad0206000800f00060d5c5b480a500c6001488b80e103b20202043c00f0006021c31285010a9a2eec0628b5f06ad021e0318005001e000c1829117208a020c0a390030a6234b44ee80010103021c04082ae810f380c1468e368107003c0018163055e099c06784370105018e002800f0b52000c03e86c9003a179c0fe904d05e6154c2aa811280af032c041404187f202f201ac005082a106c007819d0bda105420d800f000609ec37f856300fa21040d683950639003e0078abb0352015c01a840d0006018c27881ad03c606bc001803507b6187402080050732051c4a9923f001e01140fc8335055e099c13b840906b20b5c04887650886091c11c851504e60d0a031c057006a1034020800507c6003c02280030002018404383a506221e3414f87810e9e0c3c03680630ebe41cc12381dd010a05d413b406380020b94523830717d20b5c0678063098e0e42043c035081a000c02b800f00820004030800507c607e43bc87770eea08442468335055e099c0e883d105ae09dc18d806d02ea02145a88063019e10dc5444057810e0104002882f00fa12ec0d480570669021e0d4807d097600d4257865b081a010400281f906b2021c1888395073d021e020800503f2196c03e84bb035220bc02b800306f611ea040c49901a61e84376405792ba0c448264041934e003e1be8005006a103c001804120d600d4001840f000a003c020c19d008a0c4418d81b30bd207b4255403f8b961e1c177403581be00d40fc8003007e015c052819d0bd20dbc06d80410829015e01a80f703f210ec1aa836f082e011e2638436807f000c01a8047008a037c0f685a9073a0dbc01f8414808f20bc164843b0ef210a2020c61d0c4a18b400f809d0bfd00fe19a831105bd00d606f8004801f0b7c19a40058006010403e85e9000a196c007809d003e00d41778197008e2a4c01a82e9006a0014020865b001e0bb411f8d3d0006007c04e807d0bd20bbc0cb836f007e0a6407b804714721c1420b83f317e62c6c3d2825f17de362c424814e808f000c000803507560ba201fc03513e6000c00083ab13b1003e0078035808200d401f400f8082001455d81a900fa12dc7ef81e7000217a4001833508520ba415786ad04a60eac1e48091144203da002c003001e00d402b8005081a2482002c041000a003c01a8081000601f425784b904f6011c00e8419035a27fc42c83bd06490206001807d04f600742f48657124206a41774057806a003c001804100fa12bc25c827b008e0074002841b035a27fc1918858806b000c1138040801f01040018227008201f401a82ed00ae078c00740578082000c1988001000a01f42f4833505c602f41ea82e904ce031c35783ab04be005c1778081032e39ec25b894f05f9010602b81e703c60104007c00f01ed015e1b78087011a090402b80410006025411f8d3c812b0cd413b823f0ebe0c6c29d408d80ae145a036c06d000e391413f8e4881133c5413f8f42810f0dbc02080f71d5e106c0f1800e810b02141558dbe810b0a141458da880db0a941534057853a000a007c1d50002000c1fa917b05d20abc13384370afe0eac0bc800f178d01261118cdf11610106020808506de015a020c5eb185e03dc001878d15ca1e443978087006a02248dd882d15aa103c208826b09d60234188818d068201040248a4308a201b419d408d881e021c00184f91486107c1e984508113000c3c6831b0d19021e2788002810b17ac151800280af106c0d78eaf0dfe06443c680570f22197c275406180c20a1413e8f4680c33c141458f1c807f) (ReplayFast.packedGroup 6 0x6e2e185c1003500960028247011600440278775033a010408b8c4b062200240898087023a006e6838d0b08c2111a00ac0050076007c0088305157e029c00d80150eea01040128243022e0c440048113006e1e5a012c0110ac609ec5224015803e006c0d6800500762afc00a8011009e00bc2b1827b1f4e1e1c04c80588037007c008858c800b0014008804f00361e4401486fe8037003c0028001003e00440278025054600741828015040e011c09081d720de010c2ad801b00550096007804f0eea1e3c32b8024805f196c0184005800a02940c08142800b003c108804f000a1e44012c04d00610016000808b00221dcc3ba800500620f7c25b88db010e164c13c899b00de03ac05e8dbb04fa36b2002c00100221e3418d831700da00840028278803f007c008802512be013c2708025804a06040178011124100be05f810922dd00b654887a70169007e0f4800e802300440528143105e004600880ef0196045405f801f02120a5403280bb0cb600ca00fc0cb017e0454077801106ae007c017802c8067000403b8481010e36c414082dc805f014c043900f00720002016cf371f420a147c3401f84820d5a00ccfb9001d0046065801100321ac408c802501b5006600c801100a2021c00f864f0cb20454000802d005e118c77182811e6500be0ad8000805b1224000401f805a004200cc01100b6196c6c886af00a2090411f801f201e021c00c811701d602f4160401180b6014404384f10022403c0174011810e0044000818308c6119c1cb866d00a900be120823f000200bc2a2803308c60a14799406783f207f400e405b83be003a029c241023e1202028c00f09be434a027c5dd001d01262c185730a5d011e07580bd023500660e98018808b029400681a4808306741d240399b620a144818f9c806737ac2318f9e805f119c2308de1050a36ba000c0010116001e07680ca800714fc0814001800e000432c84b90061000600081b1000500b605f8065058d000e017802d000e193c04580010bee07dc2ef910121b6180c0d485530b1e0a6c80f8087227e364407b867106660b6c001402f8116001c0178033020e01e47a5800700663d3c7648db9096e03fc0848d910cae3d5401c8abf00862cfc7244039800e12dc07f81091b22195c7aa877d00663d3c04580a1019a06b43a688ef1c9100ce25b864f0063364408480fe805f001c00684b7008a2afc32d808b020e33fc197400780ce01c409e800d005e001c11780f5006201e40438039006602bc91f403981ea04f4006802f000e08bc0188079010e01c403380af031900ce07a8f070392026c6dc8051011603340fa8031027a00340178007045e06b4036803901ea36e40288f0700623d2c019813d001a00bc003822f00f23d3c0238075009e2e1c092830b1e8100e66dc8f4b006610747a787c90f961ed4427805b0b9d00c607a8db9027a01c4033808b007212cc18180cd0392403c469808f035a014422b846f1ffe0c44024402f8116041c67f400781e2257c078813d008a01c403381ad035e06a414b80f5005e001c259808f04b1001e7a78ef1000e048c09e807100ce3d2c03c87b7010e0444018818d09f63eda017c007024603d477880531e0e01b4017813d00e2064457082450caa022404b83b91ea60afc02040f5820e022a078c13d00ce02940d2923e815f141400040718116042c0508127025e06bc0388289025602bc37f407180ce022c093812f035206bc0d680f108ae001c0c88009001a04a4091806d01ea00bc7838133048a08bc7a180891de2014c038804911623d4c18887cb1f923d5442784ef02a6025c1488f4a8267019c0458127025e06bc085818d001a04a4003812301ea3c1c0d6806d01e200240d48457032200b421c829102663f2409a822b0cfa025c21741359e9e3bc412c83b5062e0c2c4518f551e82408481582f904be3562099c00700ce022c0938045021606340068129024603d47a7863b1e0e03c42be8f5316ce07ec778412f9b1e03d4740412981e2019c045810b031a17a400480a1015d049e045810b0142001c6a48f4d1a8e3a7c13f812681e3022c08580a1000e021c07b827f01e235246a38e9f024f078479240f1800e019c07b827f0116042c05080f51826305407881a51b5503de0458f4d1b7213cc037827903ee03da044c007024601b40ba8088824736e413f8daa823f43f4469406781da019c000411d85b602a2024ce491e8201247a14117801a2912083c2d705b602e2078c00708d609fc91f8daa81b3452c043401b8036028408b406587fe01946c840bb8cb212e41ff82c705623642059ce9f1d3a1184750405f9e9a3d3c2308f4a80833bc47a9922510161f8463081391e820c44654402d890200b40434019816602ec06c804106ce03c400c4041817e0ffc0fc81fd0082065c0fe81f903fe0ffc4ae8921020e017a078c197029603c208bc1650341044e13d8215061e086a045c067001d018669a82fb01160182087c12d036d04362c780868023045437f400380060042081c003021903f6001811681f7000c0c740f18006059a077c00307ad017e001805e81d7000c1df40e980062be2071c00315f90386001891681bf000c35d400d80060032069c00312d1032e0018102818f000c5c240c580062e22061c003174102f600183ee8173000c57b40b58006)) (q (ReplayFast.packedGroup 6 0x1406183ab011602e400382d704be3c1a004c08b000200240af800e801701141d940098002002483c800e8013000400580c7001e075c0fb906f0242233413c8009021a04b40bb80a88017002c081401181da0392006c00501c5002e00289cc8007001407f40018022004c0068aad001a0004009800f03ee09e4001857900220f2c0fb82790bfa002c08187a310723ee48808bd1029e137c068819a801b0004009800f03ee09e400185790bfa002c0768011152a040c41c8fb922021bbc5e9808709be01bc80083fd03350006008810300260054034800d000201ec54a83c3001e07dc13c834d0bfa002c037808701da0ddc34e8cf70dde02c40738e22801b004c3d1800f03ee09e4000807b02aa17f4005801500de021c034801300222a4c5f98bc70f4e2fbc34e8cf717a213940468b1a800334d400785fd001607dc13c801500de021c2c780690026000c29380ed00220d7c00b800d00020834190826122b6039c2a78019071a020a00cc2fb06be1d0434e83c5003100061d6800080330d7c7df84130182095c1108060801b003c2fe800b03ee09e400a806f010e004c001852700222a4c5f98bc716361e9c0498bef0fee0064438800d17a1005e00785fd001607dc13c801500de021c00980030a4e004400b8a9317e62f1c5b985d30f4e06543b78bef0a9200645e8401780261e8c00785fd001607dc13c801500de021c00980030a4e2a545e48b750f5a152c5f8801917a500560098003001e07dc2fe800b04f2004400a8353069a01ec00d8bf3152a2f245f885d502a202042c88741002e03ac5ba8b1d017a0ea416c8f4901ba372200dc013001e07dc13c85fd0016004400d801d1636079404980cf128500763d18012803316443a085190541005e106810f06410056009800f03ee09e400185fd0016177c0088015002e006400dc01300222ab200cc57902a20f2c0bf87e70fd23fc442392410372034407985a10b4e1e8c5e38bd1094210ac06c40178026003c2fe800b002a0b6458e40158026003c0fb8279000615e42fe800b01da177c008801517e62a545e485d50102054406a817f16ea1f9c3f487ed1fe21a3c3ed8329038201ec043921f22961bba00ac013001e07dc13c80030af217f4005801102061e8c8808a9309be05440bf87ed0fb60402009c00f00263ee400980a3016a000c00785fd00160044081869d018e07dc13c81510a4e00543948cef018a139404680b8802b0ddc6de40138006004406185d5001e07dc13c80b502a2028c2bc85fd001603b4043806f0026031c07480e1009204b40818377002e1a143af870b0a5a005443b401788da108442e870b108e0c9c25184128027021c00880b5001e07dc13c80030af2146c0fb827902a217d42fe800b0206440441c859109be056406240038022004c00180a8802700440098a7517b9004e00180118116005c008827902a2006400980d30bd6003c00e87690eea027c075819519e61fcc00d804b0152007c063886f018a452c0438cfb069602b200fc0050765006e00283b3003a1dd407580ed002209e4009809f19e61da405587f3032a006c007887710b617ac0a88019018e11a4054886f018a452c04380e100de33ec34b87530a650076008801304f2006c00788770146054400e80b923021fdc4388021003e11a40544021800a0b4200fc013015617ac063800d018a1e3c8a5870b01d2466200ec72720b9006e051827902a200567f880148033004c00887e71fe2028c010827902a200568c080b88027003c009801500322dd43d3892b16e1006600a800f1256004400781f704f240f43fa87eb002a11a41af801b001e17f400580ed002603ac00881f704f2177400280bd003a2fc458c80cf003e0ecc8a58bc50032021c83a840308563dd200fc6f501ce212c5e7401d802602f400785fd001603b4075801103ee09e43d38353163a00d406780871c46071c07340158022004c00a800f0bfa002c07680eb03ee09e4002807b00460d3400e8195207a1fd423487eb106601f404381c71f72039c035801900362f2458e86ef17a62fc42e980951c4e0e2c2a4401d801e2dd43d3802716e1006e5ee87a717b1005603f80fc8027003c0fb82790eea12940ce80050bba44e406b801306960d3403d80c105f634d426180910139004e00781f7000a022c13c89cd0022004c00a918900331e9c0a8800f16322f148c087f50fee1fac4388035001a021c0e38bce802b001404581f704f22c748c4809317e21fd42c287eb215604b41064013801e177489c8005016204c421d4011923a2a542b6802c801b13947d74005802200140278ae50f221e343b9877500c60c6c151800f0366075c07580bd07d5002603d8279069a0d440554005905e005400c8005002a007425b84b9095e0094008822d0486091c043800900be00347ac82e71e163bcc7ad863f0ea6004a00bc1f7001d004e008801b02923862006c087000a007c04584e909e6004c0fb805d00e60e9c5b14009810e013c008808b000a0054033801d096e12e42578009045a003412182470d9a0b6c00d801701be07dc039401b800a00ec00f80212245005e173801704fa3cc47088eef1e6e18fc3218e750ea206a401f8f3a802f02cc7c38f7f1c563bf479281a90c7e052401f81048013091c2ae8009002e25e426b808700360b6c13e80fb1a8d) (q (ReplayFast.packedGroup 2 0x2334096855b021a137c3ae81cb00de032407c84a90fae1f645ec868f0fd605a40bd8bc500f60ecc25b83e704de001c4af40038002003c00181d70b5e015a001c00b00060004069808b001e075c09080c1016e0d6c09f844b20de266c008810c8007002404f80050006003404280c28017002c1d98009013e) (ReplayFast.packedGroup 0 0x7803d0006022c000819703ae0484837899b20f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32364 : (runProg 6 (evenMask 217) (s32364,get4 s32364 0) p32364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4962 u56 56) u120 120),Z883,Z883⟩,⟨Z1636,Z5974,Z1636,Z1636⟩,⟨Z2479,(R Z7073 u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u84 Z175 84),Z3716,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1100,(R (R Z5294 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1886,(R Z6278 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4044,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1286 90),(R (R (R Z5562 u56 56) u87 87) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,(R Z6459 u94 94),Z2080,Z2080⟩,⟨(R u113 Z2924 113),(R Z7535 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4648 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1459 84),Z5759,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2250 43),(R Z6732 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3171 64),(R Z7777 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z971 84),(R Z5020 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6016,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7128 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3774,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1137 70),(R Z5425 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),Z6332,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2681,(R (R Z7365 u16 16) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z404,Z4246,Z404,Z404⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5585 u87 87) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6506,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2979 90),(R Z7597 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4710 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1515 u94 94),(R (R Z5784 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3267 64),Z7833,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1780,Z6140,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z7193 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3830,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1162,Z5494,Z1162,Z1162⟩,⟨Z2006,Z6382,Z2006,Z2006⟩,⟨(R Z2755 u56 56),Z7416,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4416 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(R (R Z5694 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2206,(R Z6572 u94 94),Z2206,Z2206⟩,⟨(R u107 Z3035 107),(R Z7634 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z752,(R (R Z4809 u56 56) u120 120),Z752,Z752⟩,⟨Z1577,(R (R Z5824 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u109 Z2323 109),Z6826,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R (R Z5254 u56 56) u120 120),Z1057,Z1057⟩,⟨Z1849,Z6216,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z7303 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5530 u87 87),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2050,Z6426,Z2050,Z2050⟩,⟨Z2802,Z7468,Z2802,Z2802⟩⟩,⟨⟨(R u107 Z547 107),Z4560,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1442 90),(R (R Z5728 u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2234 107),Z6616,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3101 u128 128),(R Z7688 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4867 u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1599,(R Z5862 u127 127),Z1599,Z1599⟩,⟨(R u109 Z2360 109),Z6865,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4991,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1646 u16 16),Z5982,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2485 u128 128),Z7092,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R (R Z5303 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1890,Z6298,Z1890,Z1890⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7344 u16 16) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4106 u56 56) u120 120),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1306,(R Z5570 u87 87),Z1306,Z1306⟩,⟨Z2090,Z6468,Z2090,Z2090⟩,⟨Z2942,Z7570,Z2942,Z2942⟩⟩,⟨⟨Z613,(R (R Z4678 u56 56) u120 120),Z613,Z613⟩,⟨Z1471,(R (R Z5770 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z6758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3201,(R Z7783 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),(R (R Z5038 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1731,Z6102,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z7138 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3797,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1150,(R (R Z5430 u87 87) u127 127),Z1150,Z1150⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7374 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5659 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨(R u90 Z2987 90),(R Z7601 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4716 u56 56) u120 120),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1523,(R Z5788 u127 127),Z1523,Z1523⟩,⟨(R u45 Z2311 45),Z6806,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1032 84),(R Z5223 u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u43 Z1789 43),Z6156,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z7229 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1166,Z5501,Z1166,Z1166⟩,⟨Z2021,Z6394,Z2021,Z2021⟩,⟨Z2768,(R Z7425 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4498 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,(R (R Z5703 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z6580 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3052,(R Z7652 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z767,(R (R (R Z4822 u56 56) u87 87) u120 120),Z767,Z767⟩,⟨Z1581,(R (R (R Z5834 u56 56) u120 120) u127 127),Z1581,Z1581⟩,⟨(R u109 Z2327 109),(R Z6848 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨Z1067,Z5263,Z1067,Z1067⟩,⟨Z1859,(R Z6236 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z7320 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3885,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1239 84),(R Z5537 u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2056,Z6434,Z2056,Z2056⟩,⟨(R Z2809 u56 56),Z7475,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4574 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1447 84),(R Z5742 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2238 107),Z6646,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R Z7734 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z818 78),Z4886,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1619 u87 87),Z5866,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6872,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z5008 u56 56) u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1668,Z5992,Z1668,Z1668⟩,⟨(R u49 Z2492 49),Z7101,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1122,(R (R Z5307 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u109 Z1924 109),Z6310,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R Z7354 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z389,Z4116,Z389,Z389⟩,⟨(R u90 Z1342 90),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u120 120),Z6476,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2960,Z7576,Z2960,Z2960⟩⟩,⟨⟨Z617,(R (R Z4693 u56 56) u120 120),Z617,Z617⟩,⟨Z1492,Z5776,Z1492,Z1492⟩,⟨(R u107 Z2274 107),(R Z6772 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7788 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),(R (R Z5051 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7142 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,(R (R Z5460 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1981,Z6356,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7388 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z474,(R Z4380 u87 87),Z474,Z474⟩,⟨Z1383,Z5669,Z1383,Z1383⟩,⟨Z2178,Z6540,Z2178,Z2178⟩,⟨(R u90 Z2991 90),Z7612,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4732 u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1541 u26 26),(R (R Z5807 u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2315 109),Z6812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1036 84),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u107 Z1827 107),Z6184,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7259 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1172,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1172,Z1172⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨Z2780,(R Z7453 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z519 43),(R Z4512 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,Z5708,Z1423,Z1423⟩,⟨(R u43 Z2225 43),(R Z6588 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(R Z7656 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4845 u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1585,(R (R Z5848 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 Z2332 45),(R Z6852 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3684,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1090 u87 87),Z5272,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1875,(R Z6246 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z7324 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,(R Z3996 u87 87),Z360,Z360⟩,⟨Z1254,(R (R Z5541 u87 87) u127 127),Z1254,Z1254⟩,⟨Z2064,Z6442,Z2064,Z2064⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7503 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z565,(R Z4588 u127 127),Z565,Z565⟩,⟨(R u90 Z1451 90),(R (R Z5747 u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,Z6676,Z2242,Z2242⟩,⟨(R u109 Z3137 109),(R Z7738 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4898 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z5015,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6006,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2505 49),Z7112,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨Z1128,(R Z5311 u127 127),Z1128,Z1128⟩,⟨Z1939,Z6318,Z1939,Z1939⟩,⟨(R u84 Z2669 84),(R Z7360 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u70 Z393 70),Z4216,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u90 Z1349 90),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2102,Z6484,Z2102,Z2102⟩,⟨(R Z2972 u26 26),Z7591,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4700,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,Z5780,Z1507,Z1507⟩,⟨(R u107 Z2278 107),Z6781,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3216 64),Z7798,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),(R Z5056 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1769,Z6130,Z1769,Z1769⟩,⟨Z2522,Z7160,Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3817,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1158,(R (R Z5484 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u70 Z1988 70),Z6372,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2725 113),Z7411,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4398 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1393,Z5678,Z1393,Z1393⟩,⟨Z2201,Z6554,Z2201,Z2201⟩,⟨(R u43 Z3009 43),Z7619,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4780 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,(R (R (R Z5813 u56 56) u120 120) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2319 109),(R Z6820 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1040 84),Z5247,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,(R Z6198 u94 94),Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R Z7294 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨Z1209,(R Z5521 u87 87),Z1209,Z1209⟩,⟨Z2046,Z6418,Z2046,Z2046⟩,⟨(R Z2784 u120 120),(R Z7457 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4540 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1438 u20 20),Z5715,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u107 Z2229 107),(R Z6596 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3093,Z7667,Z3093,Z3093⟩⟩,⟨⟨Z809,(R (R Z4855 u56 56) u120 120),Z809,Z809⟩,⟨Z1589,(R (R Z5857 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u109 Z2356 109),Z6858,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3394⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3708,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,(R Z5276 u127 127),Z1095,Z1095⟩,⟨Z1880,(R (R Z6258 u16 16) u94 94),Z1880,Z1880⟩,⟨(R u113 Z2612 113),(R Z7328 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4020,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1279 u26 26),(R Z5548 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2075 u56 56),Z6454,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7531 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4620 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1455 90),(R Z5751 u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2246 43),Z6692,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),(R Z7771 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4902 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,Z5964,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z4969 u87 87),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u64 Z1638 64),Z5976,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2482 u128 128),Z7076,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,⟨Z1102,Z5295,Z1102,Z1102⟩,⟨Z1887,(R Z6280 u16 16),Z1887,Z1887⟩,⟨Z2626,(R Z7335 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u70 Z380 70),(R Z4048 u127 127),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1287 90),(R Z5567 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2084,(R Z6460 u94 94),Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R Z7536 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z602,(R (R Z4658 u56 56) u120 120),Z602,Z602⟩,⟨Z1466,(R Z5760 u127 127),Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z6739 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3173 64),(R Z7778 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R (R Z5025 u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6020,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z7129,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3793,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1140 70),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),Z6334,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2682 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4248,Z406,Z406⟩,⟨(R u90 Z1357 90),(R (R Z5586 u87 87) u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6508,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2983,(R Z7598 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4711 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1516 u94 94),(R (R (R Z5785 u56 56) u120 120) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2306 45),Z6789,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3601,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1029 84),Z5219,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1781,Z6144,Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z7215,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3841,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1163,(R (R Z5495 u56 56) u120 120),Z1163,Z1163⟩,⟨Z2017,Z6386,Z2017,Z2017⟩,⟨(R Z2756 u56 56),Z7417,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4420 u87 87) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1408,(R (R Z5698 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u43 Z2211 43),(R Z6574 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3041 107),(R Z7643 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z755,(R Z4812 u127 127),Z755,Z755⟩,⟨Z1578,(R (R Z5828 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6833,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5255,Z1063,Z1063⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨Z2575,(R Z7307 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5531 u87 87) u127 127),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2051,Z6428,Z2051,Z2051⟩,⟨Z2805,Z7469,Z2805,Z2805⟩⟩,⟨⟨(R u107 Z548 107),Z4565,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1443 90),(R (R Z5734 u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2235 107),Z6620,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3102,(R Z7701 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4872 u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1601,(R (R Z5863 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2361 109),Z6869,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z908 u26 26),(R (R Z4998 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1656,Z5984,Z1656,Z1656⟩,⟨(R Z2486 u128 128),Z7095,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z1110,Z5304,Z1110,Z1110⟩,⟨(R u45 Z1892 45),Z6300,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2652 u20 20),(R Z7345 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z384,(R (R Z4107 u56 56) u120 120),Z384,Z384⟩,⟨(R u90 Z1335 90),(R (R Z5571 u87 87) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2093,Z6470,Z2093,Z2093⟩,⟨Z2946,Z7572,Z2946,Z2946⟩⟩,⟨⟨Z614,(R (R Z4680 u56 56) u120 120),Z614,Z614⟩,⟨Z1473,Z5771,Z1473,Z1473⟩,⟨(R u107 Z2271 107),(R Z6766 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3205 u128 128),(R Z7784 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R Z5043 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1742,(R Z6108 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z7139 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,(R (R Z5450 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u70 Z1973 70),Z6350,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2708 113),(R Z7377 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R (R Z4354 u56 56) u120 120),Z455,Z455⟩,⟨Z1362,Z5660,Z1362,Z1362⟩,⟨Z2175,(R Z6534 u94 94),Z2175,Z2175⟩,⟨(R u90 Z2988 90),(R Z7602 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4718 u56 56) u120 120) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1528,(R (R Z5792 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R Z6809 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1033 84),(R Z5224 u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1807,Z6160,Z1807,Z1807⟩,⟨(R u49 Z2531 49),Z7234,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3848,Z302,Z302⟩,⟨Z1167,(R Z5502 u127 127),Z1167,Z1167⟩,⟨Z2022,Z6402,Z2022,Z2022⟩,⟨Z2769,Z7426,Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4500 u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1413,(R (R (R Z5704 u56 56) u120 120) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2218 43),(R Z6582 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3057 64),(R Z7653 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z772,(R Z4823 u87 87),Z772,Z772⟩,⟨Z1582,(R (R Z5839 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6849 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩⟩,⟨⟨⟨Z154,Z3675,Z154,Z154⟩,⟨Z1076,(R (R Z5264 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1862,(R Z6240 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z7321 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3886,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1241,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1241,Z1241⟩,⟨Z2058,Z6436,Z2058,Z2058⟩,⟨(R Z2810 u56 56),Z7479,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4576 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u84 Z1448 84),(R (R Z5743 u56 56) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2239 107),Z6648,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),(R Z7735 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 Z819 78),Z4887,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5867 u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6874,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5009,Z936,Z936⟩,⟨(R Z1672 u94 94),(R Z5994 u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2495 49),Z7103,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3760,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1124 70),(R (R Z5308 u56 56) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1925 109),Z6312,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2663 84),(R Z7355 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4120 u127 127),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1343 90),(R Z5578 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u120 120),Z6478,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2963,(R Z7579 u94 94),Z2963,Z2963⟩⟩,⟨⟨Z618,(R (R Z4694 u56 56) u120 120),Z618,Z618⟩,⟨Z1503,Z5777,Z1503,Z1503⟩,⟨(R u107 Z2275 107),(R Z6773 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3209 u94 94),(R Z7789 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1021 84),(R (R Z5052 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1755,Z6120,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7143 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3813,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1155,(R Z5463 u127 127),Z1155,Z1155⟩,⟨(R u70 Z1982 70),Z6364,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2718 113),(R Z7390 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4386 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,Z5670,Z1387,Z1387⟩,⟨Z2179,Z6542,Z2179,Z2179⟩,⟨Z2993,Z7613,Z2993,Z2993⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4747 u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5809,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2316 109),Z6813,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1037 84),(R Z5232 u87 87),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1828 107),Z6186,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7260 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨Z1201,Z5506,Z1201,Z1201⟩,⟨Z2035,Z6412,Z2035,Z2035⟩,⟨(R Z2781 u120 120),(R Z7454 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4516,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1432,Z5711,Z1432,Z1432⟩,⟨(R u107 Z2226 107),(R Z6590 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3070 64),(R Z7657 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z805 78),Z4847,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1586,(R (R (R Z5849 u56 56) u120 120) u127 127),Z1586,Z1586⟩,⟨(R u45 Z2334 45),(R Z6853 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3691,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1091 u87 87),(R (R Z5273 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,(R Z6248 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z7325 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z363,Z4008,Z363,Z363⟩,⟨(R Z1275 u26 26),(R Z5545 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2067,Z6444,Z2067,Z2067⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7506,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z567,(R (R Z4606 u56 56) u120 120),Z567,Z567⟩,⟨(R u90 Z1452 90),(R (R Z5748 u56 56) u120 120),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2243 43),Z6680,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),(R Z7739 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4899 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R Z5871 u56 56) u120 120) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7058 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),(R (R Z5017 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6008,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2506 113),Z7114,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1131 70),(R Z5419 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,Z6320,Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R (R Z7362 u16 16) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u70 Z394 70),Z4220,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1353 90),(R (R (R Z5582 u56 56) u87 87) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6486,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2973,Z7592,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4704,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1510,Z5781,Z1510,Z1510⟩,⟨Z2294,(R Z6784 u94 94),Z2294,Z2294⟩,⟨(R u64 Z3220 64),Z7800,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3585,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1025 84),(R Z5208 u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1771,Z6132,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z7175 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3818,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1159,(R (R Z5490 u56 56) u120 120),Z1159,Z1159⟩,⟨(R u70 Z1989 70),Z6374,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2726 113),Z7413,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,(R (R Z5683 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2202,Z6558,Z2202,Z2202⟩,⟨(R u43 Z3018 43),Z7621,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4781,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1574,(R Z5815 u127 127),Z1574,Z1574⟩,⟨(R u109 Z2320 109),Z6821,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1041 84),Z5248,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1840,Z6204,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z7295 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨Z1215,(R Z5522 u87 87),Z1215,Z1215⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨Z2785,(R Z7458 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z531 43),Z4548,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5716 u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2230 107),Z6604,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3094,Z7673,Z3094,Z3094⟩⟩,⟨⟨Z811,(R (R Z4864 u56 56) u120 120),Z811,Z811⟩,⟨Z1590,(R (R Z5858 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u109 Z2357 109),Z6860,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1096,(R (R Z5281 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1882,(R (R Z6260 u16 16) u94 94),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z7329 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z376 u6 6),Z4032,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u90 Z1281 90),(R Z5549 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2076,Z6456,Z2076,Z2076⟩,⟨Z2893,(R Z7532 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4636 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1456 84),Z5755,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2247 43),Z6694,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u127 127),(R Z7772 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4933 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,(R Z5968 u16 16),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7065 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z905 u20 20) u26 26),(R (R (R Z4975 u56 56) u87 87) u120 120),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u64 Z1640 64),Z5978,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2483,Z7078,Z2483,Z2483⟩⟩,⟨⟨(R u84 Z177 84),Z3721,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1104,Z5296,Z1104,Z1104⟩,⟨Z1888,(R Z6284 u16 16),Z1888,Z1888⟩,⟨Z2628,(R Z7336 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z381 70),Z4056,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u90 Z1290 90),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2086,Z6464,Z2086,Z2086⟩,⟨(R u113 Z2934 113),Z7568,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z608,(R (R Z4660 u56 56) u120 120),Z608,Z608⟩,⟨Z1467,(R (R Z5764 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2252 43),Z6742,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3176,(R Z7779 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,Z5026,Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6022,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7134,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3794,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1143 u94 94),(R Z5428 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1967 u6 6),Z6336,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2688 49),(R (R Z7367 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4252 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5653,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6514,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2984,(R Z7599 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4712 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1517 u94 94),Z5786,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6797 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1030 84),Z5220,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R Z7218 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3842,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1164,(R (R Z5499 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2018,Z6388,Z2018,Z2018⟩,⟨(R Z2757 u56 56),Z7418,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4476,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1409,(R Z5701 u127 127),Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R Z6576 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3045 107),Z7646,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z758,(R Z4814 u87 87),Z758,Z758⟩,⟨Z1579,(R (R Z5832 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R Z6839 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R Z5257 u127 127),Z1064,Z1064⟩,⟨Z1853,Z6220,Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3883,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5532 u87 87),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2053,Z6430,Z2053,Z2053⟩,⟨Z2807,Z7470,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u84 Z1444 84),(R (R Z5739 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2236 107),Z6634,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3103 u128 128),(R Z7702 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4879 u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1604,(R (R Z5864 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6870,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u84 Z920 84) 90),Z5000,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1657,Z5986,Z1657,Z1657⟩,⟨(R u49 Z2490 49),(R Z7098 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3756,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1113,Z5305,Z1113,Z1113⟩,⟨Z1913,Z6302,Z1913,Z1913⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7348 u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z387,(R (R Z4108 u56 56) u120 120),Z387,Z387⟩,⟨(R u90 Z1337 90),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2096 u120 120),Z6472,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,Z7574,Z2949,Z2949⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1477,Z5774,Z1477,Z1477⟩,⟨(R u107 Z2272 107),(R Z6769 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7785 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R u84 Z1018 84),Z5045,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1746,Z6112,Z1746,Z1746⟩,⟨(R u113 Z2515 113),(R Z7140 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1152,(R Z5453 u127 127),Z1152,Z1152⟩,⟨(R u70 Z1976 70),Z6352,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2712 113),(R Z7378 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,(R (R Z4355 u56 56) u120 120),Z459,Z459⟩,⟨Z1365,(R Z5662 u127 127),Z1365,Z1365⟩,⟨Z2176,(R Z6536 u94 94),Z2176,Z2176⟩,⟨Z2989,(R Z7603 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R (R Z4720 u56 56) u120 120) u127 127),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1534,Z5797,Z1534,Z1534⟩,⟨(R u109 Z2313 109),Z6810,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1034 84),(R Z5225 u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1815 107),Z6174,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z7257 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,⟨Z1168,(R (R Z5503 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2026,Z6404,Z2026,Z2026⟩,⟨Z2777,Z7430,Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4508,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1419,Z5705,Z1419,Z1419⟩,⟨(R u43 Z2223 43),(R Z6584 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3063 64),(R Z7654 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z773,(R Z4824 u87 87),Z773,Z773⟩,⟨Z1583,(R (R Z5843 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u45 Z2330 45),(R Z6850 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩⟩,⟨⟨⟨Z156,Z3680,Z156,Z156⟩,⟨Z1077,(R Z5267 u127 127),Z1077,Z1077⟩,⟨Z1863,(R Z6242 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R Z7322 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3887,Z353,Z353⟩,⟨(R u84 Z1244 84),(R Z5539 u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2060,Z6438,Z2060,Z2060⟩,⟨(R Z2811 u56 56),(R Z7492 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4580,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1449,Z5745,Z1449,Z1449⟩,⟨(R u107 Z2240 107),Z6664,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),(R Z7736 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z822,(R (R Z4890 u56 56) u120 120),Z822,Z822⟩,⟨(R Z1621 u127 127),(R Z5868 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2382,(R Z7044 u94 94),Z2382,Z2382⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5011 u127 127),Z954,Z954⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5996 u94 94),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2496 49),Z7108,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3761,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R (R (R Z5309 u56 56) u120 120) u127 127),Z1125,Z1125⟩,⟨(R u109 Z1930 109),(R Z6314 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),(R Z7357 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4200 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1347 90),(R Z5579 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u120 120),Z6480,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2968 u26 26),(R Z7588 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4695 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1505,(R Z5778 u127 127),Z1505,Z1505⟩,⟨(R u107 Z2276 107),(R Z6775 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7791 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),(R (R (R Z5053 u56 56) u120 120) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1756,Z6122,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z7149,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3814,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1156,(R (R Z5469 u56 56) u120 120),Z1156,Z1156⟩,⟨(R u70 Z1984 70),(R Z6366 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2719 113),(R Z7393 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4390 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1388,(R Z5671 u127 127),Z1388,Z1388⟩,⟨Z2195,Z6546,Z2195,Z2195⟩,⟨Z2999,Z7614,Z2999,Z2999⟩⟩,⟨⟨Z724,(R Z4770 u87 87),Z724,Z724⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5811 u56 56) u120 120),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),Z6814,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1038 84),(R Z5233 u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1830 107),Z6188,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z7261 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3862,Z320,Z320⟩,⟨Z1203,(R Z5507 u127 127),Z1203,Z1203⟩,⟨Z2043,(R Z6414 u94 94),Z2043,Z2043⟩,⟨(R Z2782 u120 120),(R Z7455 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4536,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5713 u56 56) u120 120),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2227 107),(R Z6592 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3076,(R Z7658 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z806 78),(R Z4848 u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1587,(R Z5851 u127 127),Z1587,Z1587⟩,⟨(R u45 Z2335 45),Z6856,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3694,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1093,Z5274,Z1093,Z1093⟩,⟨Z1878,(R Z6254 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R Z7326 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z4012,Z372,Z372⟩,⟨(R Z1276 u26 26),(R Z5546 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2072 u56 56),Z6450,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7513 u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z579,(R (R Z4608 u56 56) u120 120),Z579,Z579⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R (R Z5749 u56 56) u120 120) u127 127),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2244 43),Z6682,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3141 109),(R Z7769 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4900 u56 56) u120 120) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z5872 u127 127),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7059 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),Z5018,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6010,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7119 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u70 Z1133 70),(R Z5420 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,Z6326,Z1955,Z1955⟩,⟨(R u84 Z2674 84),(R (R Z7363 u16 16) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4238 u56 56) u120 120),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R (R Z5583 u56 56) u87 87) u120 120) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6488,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u90 Z2976 90),Z7593,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4708 u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1513 u94 94),(R Z5782 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2297 45),Z6786,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,Z7819,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z5210,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,(R Z6134 u94 94),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3823,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,Z5491,Z1160,Z1160⟩,⟨Z1990,Z6376,Z1990,Z1990⟩,⟨Z2734,(R Z7414 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,(R (R Z5689 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2203,Z6560,Z2203,Z2203⟩,⟨(R u107 Z3028 107),Z7623,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4782,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R Z5816 u127 127),Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z6823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5251,Z1042,Z1042⟩,⟨Z1841,Z6208,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R Z1222 u20 20),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2048,Z6422,Z2048,Z2048⟩,⟨(R Z2786 u120 120),(R Z7459 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4552 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1440 90),(R (R Z5721 u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2232 107),Z6606,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3099 u128 128),Z7674,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z812,Z4865,Z812,Z812⟩,⟨Z1591,(R (R (R Z5859 u56 56) u120 120) u127 127),Z1591,Z1591⟩,⟨(R u109 Z2358 109),Z6863,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3712,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1097,(R (R Z5288 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1884,(R Z6264 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z7330 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4034 u56 56) u120 120),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1283 90),(R (R Z5550 u87 87) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2077,(R Z6457 u94 94),Z2077,Z2077⟩,⟨(R u49 Z2902 49),(R Z7533 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z589,Z4640,Z589,Z589⟩,⟨(R u84 Z1457 84),(R (R Z5757 u56 56) u120 120),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2248 43),Z6696,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3158,(R Z7773 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1632 64),Z5970,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R Z7066 u16 16),Z2435,Z2435⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),(R Z4977 u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1643 64),Z5980,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2484 u128 128),(R Z7086 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z178,Z3724,Z178,Z178⟩,⟨Z1106,(R (R Z5299 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1889,Z6296,Z1889,Z1889⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7339 u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4105 u56 56) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1293,(R Z5569 u87 87),Z1293,Z1293⟩,⟨Z2088,Z6466,Z2088,Z2088⟩,⟨(R u113 Z2937 113),(R Z7569 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z612,Z4676,Z612,Z612⟩,⟨Z1468,Z5765,Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R Z6755 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3189,(R Z7782 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z988 u87 87),(R (R Z5032 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6024,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7137 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3795,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1149,(R Z5429 u87 87),Z1149,Z1149⟩,⟨(R Z1969 u6 6),Z6338,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2693 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4315 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5658,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,Z6518,Z2155,Z2155⟩,⟨(R u90 Z2985 90),(R Z7600 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4714 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,(R Z5787 u127 127),Z1521,Z1521⟩,⟨(R u45 Z2310 45),Z6800,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1031 84),(R Z5221 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1784,Z6148,Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z7223,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3843,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1165,Z5500,Z1165,Z1165⟩,⟨Z2020,Z6392,Z2020,Z2020⟩,⟨(R Z2760 u56 56),Z7419,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4496,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R Z5702 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R Z6578 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3047 u127 127),Z7648,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z764,(R Z4815 u87 87),Z764,Z764⟩,⟨Z1580,(R (R Z5833 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2326 109),Z6842,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z1065,Z5258,Z1065,Z1065⟩,⟨Z1856,(R Z6234 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R Z7317 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3884,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1238 84),(R Z5535 u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2054,Z6432,Z2054,Z2054⟩,⟨(R Z2808 u56 56),Z7474,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1446,Z5741,Z1446,Z1446⟩,⟨(R u107 Z2237 107),Z6640,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3104 u128 128),(R Z7733 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4885 u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1610,(R (R (R Z5865 u56 56) u120 120) u127 127),Z1610,Z1610⟩,⟨(R u109 Z2363 109),Z6871,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z5002,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z7099,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3758,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1118 u6 6),(R Z5306 u127 127),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R u109 Z1918 109),Z6304,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z7353 u16 16) u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z388,Z4115,Z388,Z388⟩,⟨(R u90 Z1341 90),(R Z5574 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2097,Z6474,Z2097,Z2097⟩,⟨Z2958,Z7575,Z2958,Z2958⟩⟩,⟨⟨Z616,(R Z4692 u127 127),Z616,Z616⟩,⟨Z1490,(R (R Z5775 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7787 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R (R Z5047 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1748,Z6116,Z1748,Z1748⟩,⟨(R u113 Z2516 113),(R Z7141 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,Z5458,Z1153,Z1153⟩,⟨(R u70 Z1979 70),Z6354,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2713 113),(R Z7379 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z463,(R (R Z4356 u56 56) u120 120),Z463,Z463⟩,⟨Z1371,(R (R Z5668 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2177,Z6538,Z2177,Z2177⟩,⟨(R u90 Z2990 90),Z7608,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4724,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5798 u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),Z6811,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u84 Z1035 84),(R Z5230 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u107 Z1819 107),Z6182,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7258 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,⟨Z1169,(R (R Z5504 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2029,Z6406,Z2029,Z2029⟩,⟨Z2778,(R Z7444 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u90 Z505 90),(R Z4510 u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1420,(R Z5706 u127 127),Z1420,Z1420⟩,⟨(R u43 Z2224 43),(R Z6586 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3065 64),(R Z7655 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z774,(R (R Z4825 u87 87) u127 127),Z774,Z774⟩,⟨Z1584,(R (R Z5847 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2331 45),(R Z6851 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨(R Z1089 u87 87),Z5271,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1874,(R Z6244 u16 16),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,Z3984,Z359,Z359⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5540 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2062,Z6440,Z2062,Z2062⟩,⟨(R Z2812 u56 56),Z7495,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z559,Z4584,Z559,Z559⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5746 u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2241 107),Z6674,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R Z7737 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z828,(R (R Z4894 u56 56) u120 120),Z828,Z828⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5869 u56 56) u120 120),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z5012,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6000,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2499 49),(R Z7109 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R u70 Z1127 70),Z5310,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1931 109),(R Z6316 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,(R Z7358 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u70 Z392 70),Z4212,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1348 90),(R (R Z5580 u87 87) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u120 120),Z6482,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2971 u26 26),Z7589,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1506,(R (R Z5779 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z6780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3213 64),(R Z7792 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),Z5054,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1768,Z6124,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z7159,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3816,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1157,(R (R Z5477 u56 56) u120 120),Z1157,Z1157⟩,⟨(R u70 Z1985 70),(R Z6368 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2720 113),(R Z7402 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4394 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1391,(R (R Z5676 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2198,Z6550,Z2198,Z2198⟩,⟨(R u43 Z3005 43),Z7618,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R (R Z5812 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2318 109),Z6815,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),(R (R Z5234 u87 87) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z6194,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z7262 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,Z3864,Z323,Z323⟩,⟨Z1204,(R Z5508 u127 127),Z1204,Z1204⟩,⟨Z2044,(R Z6416 u94 94),Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R Z7456 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4538 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5714,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2228 107),(R Z6594 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3080,Z7663,Z3080,Z3080⟩⟩,⟨⟨(R u78 Z807 78),Z4854,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1588,(R (R Z5853 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6857,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3707,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1094 u87 87),Z5275,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R Z6256 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z7327 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4016,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1278 u26 26),(R (R (R Z5547 u56 56) u87 87) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2074 u56 56),Z6452,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7522 u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4616,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5750,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2245 43),Z6684,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3150 109),(R Z7770 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4901,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1626,Z5903,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7063 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),Z5019,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6014,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z7125,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1134,(R Z5421 u87 87),Z1134,Z1134⟩,⟨Z1964,Z6328,Z1964,Z1964⟩,⟨(R Z2675 u120 120),(R (R Z7364 u16 16) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z397,(R (R Z4240 u56 56) u120 120),Z397,Z397⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5584 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6498 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2978,Z7595,Z2978,Z2978⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4709 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1514 u94 94),(R (R Z5783 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),Z6787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3265 64),Z7823,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z5211,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,(R Z6136 u94 94),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z7184 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3825,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1161,Z5492,Z1161,Z1161⟩,⟨Z1996,Z6380,Z1996,Z1996⟩,⟨Z2754,Z7415,Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4414 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1399,(R Z5692 u127 127),Z1399,Z1399⟩,⟨Z2204,(R Z6570 u94 94),Z2204,Z2204⟩,⟨(R u107 Z3033 107),Z7628,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,(R Z4783 u127 127),Z750,Z750⟩,⟨Z1576,(R (R Z5819 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z6825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z7301 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5529 u87 87),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2049,Z6424,Z2049,Z2049⟩,⟨Z2787,Z7464,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z545 107),Z4556,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5724 u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2233 107),Z6612,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3100 u128 128),Z7683,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z813,Z4866,Z813,Z813⟩,⟨Z1592,(R Z5861 u127 127),Z1592,Z1592⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6864,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3412⟩⟩,⟨⟨⟨Z174,Z3715,Z174,Z174⟩,⟨Z1099,Z5293,Z1099,Z1099⟩,⟨Z1885,(R Z6270 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R Z7333 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4036 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1284 90),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2079,(R Z6458 u94 94),Z2079,Z2079⟩,⟨Z2916,(R Z7534 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z590 u16 16),Z4644,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1458,Z5758,Z1458,Z1458⟩,⟨(R u43 Z2249 43),Z6702,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3169 64),(R Z7776 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1634 64),Z5972,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2457 u16 16),Z7069,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32364 ok32364)
