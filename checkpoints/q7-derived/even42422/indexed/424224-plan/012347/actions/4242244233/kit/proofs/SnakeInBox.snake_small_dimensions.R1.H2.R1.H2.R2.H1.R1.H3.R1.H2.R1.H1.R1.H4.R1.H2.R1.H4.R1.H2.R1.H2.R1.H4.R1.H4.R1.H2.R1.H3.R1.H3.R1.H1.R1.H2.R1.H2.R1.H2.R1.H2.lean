import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 129787) (lf 3589) (lf 3589)) (node (lf 24607805063) (lf 33337176160) (lf 24607805063) (lf 24607805063)) (node (lf 102083) (lf 12531129150516) (lf 102083) (lf 102083)) (node (lf 6381115388755739682) (lf 16787446984724) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13766483840132) (lf 202021) (lf 13766483840132) (lf 13766483840132)) (node (lf 8468586023) (lf 17062862796824) (lf 8468586023) (lf 8468586023)) (node (lf 5984586550283113484) (lf 16383594257428) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33483510501) (lf 13078997000230) (lf 33483510501) (lf 33483510501))) (node (node (lf 10876100109) (lf 214357) (lf 10876100109) (lf 10876100109)) (node (lf 15717393957) (lf 32257400860) (lf 15717393957) (lf 15717393957)) (node (lf 28105874121) (lf 28369779768) (lf 28105874121) (lf 28105874121)) (node (lf 17074802223) (lf 16383181627440) (lf 17074802223) (lf 17074802223))) (node (node (lf 81563) (lf 19344930832) (lf 81563) (lf 81563)) (node (lf 50166451) (lf 11566103679006) (lf 50166451) (lf 50166451)) (node (lf 23374361) (lf 14312462639116) (lf 23374361) (lf 23374361)) (node (lf 16808995381) (lf 8390123883911230) (lf 16808995381) (lf 16808995381)))) (node (node (node (lf 13351210519684) (lf 66443965) (lf 13351210519684) (lf 13351210519684)) (node (lf 7663276581) (lf 14175560022032) (lf 7663276581) (lf 7663276581)) (node (lf 8036082504795268) (lf 17069305282632) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30726757) (lf 8596416264948772) (lf 30726757) (lf 30726757))) (node (node (lf 7118946179815563) (lf 215343) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32128196267) (lf 8738251655375896) (lf 32128196267) (lf 32128196267)) (node (lf 31867640461) (lf 15972892200996) (lf 31867640461) (lf 31867640461)) (node (lf 29153899) (lf 8177090283216934) (lf 29153899) (lf 29153899))) (node (node (lf 39660179) (lf 202083) (lf 39660179) (lf 39660179)) (node (lf 32932981427) (lf 13768073439260) (lf 32932981427) (lf 32932981427)) (node (lf 109267) (lf 16383604743228) (lf 109267) (lf 109267)) (node (lf 32138698415) (lf 8386823738390578) (lf 32138698415) (lf 32138698415))) (node (node (lf 15281266961550) (lf 22566162460) (lf 15281266961550) (lf 15281266961550)) (node (lf 17205419926682) (lf 16513910226974) (lf 17205419926682) (lf 17205419926682)) (node (lf 63059) (lf 8600948529221644) (lf 63059) (lf 63059)) (lf 33484557013))) (node (node (node (lf 51718789) (lf 8989227831901374) (lf 51718789) (lf 51718789)) (node (lf 20492642436106) (lf 17065553489936) (lf 20492642436106) (lf 20492642436106)) (node (lf 11547632702886470) (lf 17074673999968) (lf 11547632702886470) (lf 11547632702886470)) (node (lf 8601235784829092) (lf 16789594464292) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14041895736452) (lf 217399) (lf 14041895736452) (lf 14041895736452)) (node (lf 15179472401) (lf 12390725860380) (lf 15179472401) (lf 15179472401)) (node (lf 28105870991) (lf 16383598976038) (lf 28105870991) (lf 28105870991)) (node (lf 12815647716463716) (lf 23905461296) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 24333593221) (lf 209263) (lf 24333593221) (lf 24333593221)) (node (lf 7664854567) (lf 14183076237340) (lf 7664854567) (lf 7664854567)) (node (lf 32939281045) (lf 16795926849616) (lf 32939281045) (lf 32939281045)) (node (lf 15195230769) (lf 16243057784888) (lf 15195230769) (lf 15195230769))) (node (node (lf 18979) (lf 34142485532) (lf 18979) (lf 18979)) (node (lf 16543279) (lf 14041347037224) (lf 16543279) (lf 16543279)) (node (lf 128667) (lf 14312731078670) (lf 128667) (lf 128667)) (lf 65400563))) (node (node (node (lf 44380807) (lf 209815) (lf 44380807) (lf 44380807)) (node (lf 31855040141) (lf 17061789089808) (lf 31855040141) (lf 31855040141)) (node (lf 20748875) (lf 14525348215822) (lf 20748875) (lf 20748875)) (node (lf 16267922985) (lf 7331290688813092) (lf 16267922985) (lf 16267922985))) (node (node (lf 27829019279) (lf 204101) (lf 27829019279) (lf 27829019279)) (node (lf 47539859) (lf 14041341775900) (lf 47539859) (lf 47539859)) (node (lf 13040393801) (lf 31999188016) (lf 13040393801) (lf 13040393801)) (node (lf 32408705709) (lf 13081949796400) (lf 32408705709) (lf 32408705709))) (node (node (lf 40185479) (lf 221561) (lf 40185479) (lf 40185479)) (node (lf 8668436843023510) (lf 17070110579740) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 11288799365132) (lf 126681) (lf 126681)) (node (lf 63298257) (lf 16386402865208) (lf 63298257) (lf 63298257))) (node (node (lf 30783396517) (lf 26220216374) (lf 30783396517) (lf 30783396517)) (node (lf 34275683999) (lf 16520099979340) (lf 34275683999) (lf 34275683999)) (node (lf 33880910028) (lf 19878928404) (lf 33880910028) (lf 33880910028)) (lf 13237654830231608)))) (node (node (node (node (lf 34323) (lf 128755) (lf 34323) (lf 34323)) (node (lf 12530342776454) (lf 17488621141116) (lf 12530342776454) (lf 12530342776454)) (node (lf 5840188786643076100) (lf 14592713467956) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117443) (lf 8599300335509524) (lf 117443) (lf 117443))) (node (node (lf 3938827) (lf 197927) (lf 3938827) (lf 3938827)) (node (lf 14914708015) (lf 6344752262828056) (lf 14914708015) (lf 14914708015)) (node (lf 31863445189) (lf 15347303339044) (lf 31863445189) (lf 31863445189)) (node (lf 33481411241) (lf 16377544466470) (lf 33481411241) (lf 33481411241))) (node (node (lf 12853773) (lf 214359) (lf 12853773) (lf 12853773)) (node (lf 15719494197) (lf 12392873352220) (lf 15719494197) (lf 15719494197)) (node (lf 28105872017) (lf 29985120312) (lf 28105872017) (lf 28105872017)) (node (lf 32409245391) (lf 16798721298480) (lf 32409245391) (lf 32409245391))) (node (node (lf 16005653) (lf 19352552976) (lf 16005653) (lf 16005653)) (node (lf 49637035) (lf 17477874023454) (lf 49637035) (lf 49637035)) (node (lf 31765065) (lf 8175025209238540) (lf 31765065) (lf 31765065)) (node (lf 16807930421) (lf 8600957656027216) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 18094597) (lf 13449173917031518) (lf 18094597) (lf 18094597)) (node (lf 10418428882209828) (lf 17061789054992) (lf 10418428882209828) (lf 10418428882209828)) (node (lf 20746823) (lf 16520084242508) (lf 20746823) (lf 20746823)) (node (lf 30722597) (lf 7330053738222628) (lf 30722597) (lf 30722597))) (node (node (lf 9434638162336266) (lf 198961) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 32123997839) (lf 7262019845134360) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976780) (lf 16795915315236) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65919723) (lf 6908391831135274) (lf 65919723) (lf 65919723))) (node (node (lf 47003283) (lf 199017) (lf 47003283) (lf 47003283)) (node (lf 25414683285) (lf 16516862994460) (lf 25414683285) (lf 25414683285)) (node (lf 109141) (lf 15971288404030) (lf 109141) (lf 109141)) (node (lf 8460704723606702) (lf 8598479728314418) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 15897) (lf 26894700572) (lf 15897) (lf 15897)) (node (lf 96829) (lf 8883525435584542) (lf 96829) (lf 96829)) (node (lf 113363) (lf 11426504657934) (lf 113363) (lf 113363)) (lf 34021427893))) (node (node (node (lf 73351) (lf 66450161) (lf 73351) (lf 73351)) (node (lf 31587130027) (lf 8738113142679568) (lf 31587130027) (lf 31587130027)) (node (lf 54891207) (lf 14519710525452) (lf 54891207) (lf 54891207)) (node (lf 29150759) (lf 6908391025828900) (lf 29150759) (lf 29150759))) (node (node (lf 10615529999) (lf 208189) (lf 10615529999) (lf 10615529999)) (node (lf 29647377) (lf 14177439071260) (lf 29647377) (lf 29647377)) (node (lf 32132404879) (lf 28366627888) (lf 32132404879) (lf 32132404879)) (node (lf 12815647716460620) (lf 15966836646960) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 12389946041476) (lf 216433) (lf 12389946041476) (lf 12389946041476)) (node (lf 5588619561984091174) (lf 17069305270300) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8599858840176788) (lf 16386966215788) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 12955629021876272) (lf 14319173532728) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 84517) (lf 26216546344) (lf 84517) (lf 84517)) (node (lf 33324591) (lf 8458840408369192) (lf 33324591) (lf 33324591)) (node (lf 25475661) (lf 8389842563551246) (lf 25475661) (lf 25475661)) (lf 66973427))) (node (node (node (lf 44376709) (lf 203021) (lf 44376709) (lf 44376709)) (node (lf 31859235469) (lf 10878086297624) (lf 31859235469) (lf 31859235469)) (node (lf 61710027) (lf 14521860114452) (lf 61710027) (lf 61710027)) (node (lf 16267907625) (lf 7331840444631076) (lf 16267907625) (lf 16267907625))) (node (node (lf 23529856647) (lf 214345) (lf 23529856647) (lf 23529856647)) (node (lf 63794867) (lf 16515252375580) (lf 63794867) (lf 63794867)) (node (lf 13040393745) (lf 14525089216562) (lf 13040393745) (lf 13040393745)) (node (lf 34019318445) (lf 16243057784880) (lf 34019318445) (lf 34019318445))) (node (node (lf 41758343) (lf 213919) (lf 41758343) (lf 41758343)) (node (lf 14970393) (lf 16521157978140) (lf 14970393) (lf 14970393)) (node (lf 108183) (lf 8174063136557068) (lf 108183) (lf 108183)) (node (lf 31254067) (lf 16799526607928) (lf 31254067) (lf 31254067))) (node (node (lf 15692244011652) (lf 14183106911304) (lf 15692244011652) (lf 15692244011652)) (node (lf 16546353) (lf 17070929539156) (lf 16546353) (lf 16546353)) (node (lf 48671) (lf 16237689069588) (lf 48671) (lf 48671)) (lf 65400553)))) (node (node (node (node (lf 75397) (lf 13378667733375036) (lf 75397) (lf 75397)) (node (lf 15829952974470) (lf 10877012555792) (lf 15829952974470) (lf 15829952974470)) (node (lf 30789702341) (lf 17478939361332) (lf 30789702341) (lf 30789702341)) (node (lf 124651) (lf 8390118246766612) (lf 124651) (lf 124651))) (node (node (lf 40704651) (lf 216361) (lf 40704651) (lf 40704651)) (node (lf 14910510631) (lf 23125344280) (lf 14910510631) (lf 14910510631)) (node (lf 31864494789) (lf 28362960932) (lf 31864494789) (lf 31864494789)) (node (lf 33481396905) (lf 13078997004326) (lf 33481396905) (lf 33481396905))) (node (node (lf 9575653213215756) (lf 213345) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8201194005) (lf 14179586563100) (lf 8201194005) (lf 8201194005)) (node (lf 32401365649) (lf 31999188024) (lf 32401365649) (lf 32401365649)) (node (lf 32409243311) (lf 13080607617074) (lf 32409243311) (lf 32409243311))) (node (node (lf 81439) (lf 13424765463576) (lf 81439) (lf 81439)) (node (lf 50161307) (lf 13765126950942) (lf 50161307) (lf 50161307)) (node (lf 56994457) (lf 14312462643212) (lf 56994457) (lf 56994457)) (lf 33484564181))) (node (node (node (lf 72325) (lf 6885977045520137278) (lf 72325) (lf 72325)) (node (lf 31317118629) (lf 7188488930737168) (lf 31317118629) (lf 31317118629)) (node (lf 60661447) (lf 16520352677966) (lf 60661447) (lf 60661447)) (node (lf 61196997) (lf 12254091698212) (lf 61196997) (lf 61196997))) (node (node (lf 27552717451) (lf 197939) (lf 27552717451) (lf 27552717451)) (node (lf 16378768215182) (lf 8740313239693336) (lf 16378768215182) (lf 16378768215182)) (node (lf 14919441935) (lf 28363485222) (lf 14919441935) (lf 14919441935)) (node (lf 62772939) (lf 13491852308522) (lf 62772939) (lf 62772939))) (node (node (lf 11422413333) (lf 199021) (lf 11422413333) (lf 11422413333)) (node (lf 12943601780884) (lf 14180660309020) (lf 12943601780884) (lf 12943601780884)) (node (lf 6128138514200037396) (lf 14527778299972) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 123505) (lf 8389847395389490) (lf 123505) (lf 123505))) (node (node (lf 14873) (lf 27700010012) (lf 14873) (lf 14873)) (node (lf 16793233949) (lf 12392079583272) (lf 16793233949) (lf 16793233949)) (node (lf 114379) (lf 19073622030) (lf 114379) (lf 114379)) (lf 8883537143507124))) (node (node (node (lf 39657095) (lf 66711792) (lf 39657095) (lf 39657095)) (node (lf 61693611) (lf 7262018771392528) (lf 61693611) (lf 61693611)) (node (lf 31329718981) (lf 14525079255052) (lf 31329718981) (lf 31329718981)) (node (lf 61197991) (lf 12941289091108) (lf 61197991) (lf 61197991))) (node (node (lf 21378702987) (lf 215361) (lf 21378702987) (lf 21378702987)) (node (lf 15449483827) (lf 17063668104220) (lf 15449483827) (lf 15449483827)) (node (lf 8389164252632206) (lf 29979867184) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34019333837) (lf 25248690224) (lf 34019333837) (lf 34019333837))) (node (node (lf 14592727393412) (lf 205173) (lf 14592727393412) (lf 14592727393412)) (node (lf 25683650199) (lf 14595931543580) (lf 25683650199) (lf 25683650199)) (node (lf 45591) (lf 9776970865676) (lf 45591) (lf 45591)) (node (lf 32409246441) (lf 16244131530808) (lf 32409246441) (lf 32409246441))) (node (node (lf 5263726380768838660) (lf 13424771230766) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50163375) (lf 17339889270824) (lf 50163375) (lf 50163375)) (node (lf 32815701) (lf 6625951826855956) (lf 32815701) (lf 32815701)) (lf 64868023))) (node (node (node (lf 52777605) (lf 206095) (lf 52777605) (lf 52777605)) (node (lf 16243074880652) (lf 12389920552984) (lf 16243074880652) (lf 16243074880652)) (node (lf 105037) (lf 28358766612) (lf 105037) (lf 105037)) (node (lf 6489413298765205544) (lf 8388196248887332) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 6132957785691270) (lf 212301) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8202250803) (lf 23398997020) (lf 8202250803) (lf 8202250803)) (node (lf 10891858449) (lf 15352407302194) (lf 10891858449) (lf 10891858449)) (node (lf 8882986311850156) (lf 16243326221360) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 78361) (lf 211867) (lf 78361) (lf 78361)) (node (lf 16255315481) (lf 33317503004) (lf 16255315481) (lf 16255315481)) (node (lf 126663) (lf 6907563170876428) (lf 126663) (lf 126663)) (node (lf 64349875) (lf 7331843665856572) (lf 64349875) (lf 64349875))) (node (node (lf 13838868007) (lf 14183643782220) (lf 13838868007) (lf 13838868007)) (node (lf 32305) (lf 12392884889646) (lf 32305) (lf 32305)) (node (lf 12391577405141072) (lf 6626913899537428) (lf 12391577405141072) (lf 12391577405141072)) (lf 17144231350488)))) (node (node (node (node (lf 99975) (lf 66451189) (lf 99975) (lf 99975)) (node (lf 14103629349) (lf 12388846811152) (lf 14103629349) (lf 14103629349)) (node (lf 28642216581) (lf 17066889363510) (lf 28642216581) (lf 28642216581)) (node (lf 28627557) (lf 11429459545124) (lf 28627557) (lf 28627557))) (node (node (lf 44899979) (lf 204075) (lf 44899979) (lf 44899979)) (node (lf 5444222897855679502) (lf 6415945641256984) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31864494733) (lf 14526159292452) (lf 31864494733) (lf 31864494733)) (node (lf 8741766846058664) (lf 16789862903846) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 54862477) (lf 220075) (lf 54862477) (lf 54862477)) (node (lf 5552520258781471764) (lf 17065815596060) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 16520780028048) (lf 14526165583932) (lf 16520780028048) (lf 16520780028048)) (node (lf 34288293583) (lf 16241715605554) (lf 34288293583) (lf 34288293583))) (node (node (lf 25677344399) (lf 16518886776856) (lf 25677344399) (lf 25677344399)) (node (lf 47011483) (lf 14177443814430) (lf 47011483) (lf 47011483)) (node (lf 17071611154584) (lf 8176262159829004) (lf 17071611154584) (lf 17071611154584)) (lf 32947153589))) (node (node (node (lf 39131781) (lf 66973423) (lf 39131781) (lf 39131781)) (node (lf 87595) (lf 11564224630800) (lf 87595) (lf 87595)) (node (lf 102985) (lf 16521157984340) (lf 102985) (lf 102985)) (node (lf 62245541) (lf 14315683864612) (lf 62245541) (lf 62245541))) (node (node (lf 27560059533) (lf 207155) (lf 27560059533) (lf 27560059533)) (node (lf 6589010449) (lf 17475181264920) (lf 6589010449) (lf 6589010449)) (node (lf 6020685853485730830) (lf 14526159816742) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 121453) (lf 8386822664648746) (lf 121453) (lf 121453))) (node (node (lf 4974933053049678340) (lf 207213) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8597930391455892) (lf 17066889341980) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 32940337813) (lf 16795923703876) (lf 32940337813) (lf 32940337813)) (node (lf 15195755089) (lf 13081949796408) (lf 15195755089) (lf 15195755089))) (node (node (lf 49693) (lf 51167260) (lf 49693) (lf 49693)) (node (lf 66419373) (lf 12529518537768) (lf 66419373) (lf 66419373)) (node (lf 128723) (lf 15962004807694) (lf 128723) (lf 128723)) (lf 126583))) (node (node (node (lf 52252295) (lf 201987) (lf 52252295) (lf 52252295)) (node (lf 23264578189) (lf 8458424870280208) (lf 23264578189) (lf 23264578189)) (node (lf 61186761) (lf 14521858541582) (lf 61186761) (lf 61186761)) (node (lf 64868007) (lf 15964957601828) (lf 64868007) (lf 64868007))) (node (node (lf 23526186631) (lf 222127) (lf 23526186631) (lf 23526186631)) (node (lf 10774258872239122) (lf 11979749609500) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 10892384841) (lf 29985120304) (lf 10892384841) (lf 10892384841)) (node (lf 32408718029) (lf 31165804592) (lf 32408718029) (lf 32408718029))) (node (node (lf 14433815) (lf 214393) (lf 14433815) (lf 14433815)) (node (lf 16930540709030) (lf 17482160576540) (lf 16930540709030) (lf 16930540709030)) (node (lf 6165082517612825622) (lf 10189285632012) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32409244369) (lf 16245742149688) (lf 32409244369) (lf 32409244369))) (node (node (lf 30781297317) (lf 16518892544046) (lf 30781297317) (lf 30781297317)) (node (lf 66944687) (lf 24204329012) (lf 66944687) (lf 66944687)) (node (lf 32815645) (lf 8596276678510612) (lf 32815645) (lf 32815645)) (lf 16271069753))) (node (node (node (lf 52777625) (lf 214297) (lf 52777625) (lf 52777625)) (node (lf 6589011495) (lf 14176633763864) (lf 6589011495) (lf 6589011495)) (node (lf 12502469133) (lf 14527765717012) (lf 12502469133) (lf 12502469133)) (node (lf 32407670441) (lf 8601364067310628) (lf 32407670441) (lf 32407670441))) (node (node (lf 7259959083474566) (lf 218447) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8201201189) (lf 27425544220) (lf 8201201189) (lf 8201201189)) (node (lf 15192072777) (lf 16795918985266) (lf 15192072777) (lf 15192072777)) (node (lf 17075330639) (lf 16244131530800) (lf 17075330639) (lf 17075330639))) (node (node (lf 56963733) (lf 219519) (lf 56963733) (lf 56963733)) (node (lf 16255314473) (lf 17486992433180) (lf 16255314473) (lf 16255314473)) (node (lf 111193) (lf 18805186572) (lf 111193) (lf 111193)) (node (lf 125557) (lf 8389848737566780) (lf 125557) (lf 125557))) (node (node (lf 24607806119) (lf 17482178690124) (lf 24607806119) (lf 24607806119)) (node (lf 29233) (lf 16516057710638) (lf 29233) (lf 29233)) (node (lf 54887) (lf 12939141607444) (lf 54887) (lf 54887)) (lf 33355371))))) (node (node (node (node (node (lf 5637) (lf 66975475) (lf 5637) (lf 5637)) (node (lf 31052357287) (lf 33874049120) (lf 31052357287) (lf 31052357287)) (node (lf 104131) (lf 8738255413472308) (lf 104131) (lf 104131)) (node (lf 118501) (lf 6697969839011860) (lf 118501) (lf 118501))) (node (node (lf 13766483845254) (lf 204069) (lf 13766483845254) (lf 13766483845254)) (node (lf 6589009423) (lf 17337741752344) (lf 6589009423) (lf 6589009423)) (node (lf 28105348805) (lf 16795911120916) (lf 28105348805) (lf 28105348805)) (node (lf 32407669449) (lf 13491315433510) (lf 32407669449) (lf 32407669449))) (node (node (lf 12853775) (lf 217429) (lf 12853775) (lf 12853775)) (node (lf 15717393941) (lf 33331146780) (lf 15717393941) (lf 15717393941)) (node (lf 32401366733) (lf 29980392504) (lf 32401366733) (lf 32401366733)) (node (lf 17074789935) (lf 16795500060720) (lf 17074789935) (lf 17074789935))) (node (node (lf 79507) (lf 26210220048) (lf 79507) (lf 79507)) (node (lf 50166443) (lf 11980315843614) (lf 50166443) (lf 50166443)) (node (lf 25473609) (lf 12250872046604) (lf 25473609) (lf 25473609)) (node (lf 16271067733) (lf 8317831799152708) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 68101) (lf 34021431997) (lf 68101) (lf 68101)) (node (lf 14105727525) (lf 14587878455312) (lf 14105727525) (lf 14105727525)) (node (lf 8036632260609156) (lf 17344184238152) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 6274522567693348) (lf 28625477) (lf 28625477))) (node (node (lf 72205) (lf 216367) (lf 72205) (lf 72205)) (node (lf 32123999887) (lf 7191376222523416) (lf 32123999887) (lf 32123999887)) (node (lf 8318658068976836) (lf 16246159497252) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28628523) (lf 8388196517322790) (lf 28628523) (lf 28628523))) (node (node (lf 40708755) (lf 204131) (lf 40708755) (lf 40708755)) (node (lf 24340417173) (lf 14042952394780) (lf 24340417173) (lf 24340417173)) (node (lf 108227) (lf 16795921606716) (lf 108227) (lf 108227)) (node (lf 34288279215) (lf 8597929972496434) (lf 34288279215) (lf 34288279215))) (node (node (lf 7824008685366414) (lf 51206172) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17205419922586) (lf 17063668138014) (lf 17205419922586) (lf 17205419922586)) (node (lf 63051) (lf 11289065703438) (lf 63051) (lf 63051)) (lf 33484556981))) (node (node (node (lf 51726981) (lf 66976505) (lf 51726981) (lf 51726981)) (node (lf 10492233332311050) (lf 6415532250651664) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11547632702886468) (lf 17486992433248) (lf 11547632702886468) (lf 11547632702886468)) (node (lf 118375) (lf 12254093272100) (lf 118375) (lf 118375))) (node (node (lf 73231) (lf 220471) (lf 73231) (lf 73231)) (node (lf 12866065) (lf 12528165338140) (lf 12866065) (lf 12866065)) (node (lf 32132931215) (lf 16795915839526) (lf 32132931215) (lf 32132931215)) (node (lf 12814822679300172) (lf 12943168136240) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 28628560517) (lf 211313) (lf 28628560517) (lf 28628560517)) (node (lf 8470687271) (lf 14595394670620) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530564) (lf 16248990390376) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 15195218481) (lf 16380497262648) (lf 15195218481) (lf 15195218481))) (node (node (lf 20003) (lf 21231584798) (lf 20003) (lf 20003)) (node (lf 16543263) (lf 8458290652551208) (lf 16543263) (lf 16543263)) (node (lf 8811378329097370) (lf 7331287736023054) (lf 8811378329097370) (lf 8811378329097370)) (lf 66974455))) (node (node (node (lf 52769415) (lf 220075) (lf 52769415) (lf 52769415)) (node (lf 25412586125) (lf 17336668045328) (lf 25412586125) (lf 25412586125)) (node (lf 54368971) (lf 14526153525262) (lf 54368971) (lf 54368971)) (node (lf 16270021193) (lf 8175715625236516) (lf 16270021193) (lf 16270021193))) (node (node (lf 23529856651) (lf 206149) (lf 23529856651) (lf 23529856651)) (node (lf 63793843) (lf 14178781253660) (lf 63793843) (lf 63793843)) (node (lf 15187877449) (lf 32804497456) (lf 15187877449) (lf 15187877449)) (node (lf 34019330765) (lf 13494268229680) (lf 34019330765) (lf 34019330765))) (node (node (lf 48050839) (lf 199555) (lf 48050839) (lf 48050839)) (node (lf 14970421) (lf 17344989535260) (lf 14970421) (lf 14970421)) (node (lf 111255) (lf 6625950753114124) (lf 111255) (lf 111255)) (node (lf 63296209) (lf 16798721298488) (lf 63296209) (lf 63296209))) (node (node (lf 30781295237) (lf 17343528368182) (lf 30781295237) (lf 30781295237)) (node (lf 34275679903) (lf 17069855797324) (lf 34275679903) (lf 34275679903)) (node (lf 49759) (lf 12939141603348) (lf 49759) (lf 49759)) (lf 13237654827085880)))) (node (node (node (node (lf 4650039322884967428) (lf 128747) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15829952975015) (lf 10464695169040) (lf 15829952975015) (lf 15829952975015)) (node (lf 5840189336398889988) (lf 16516863017012) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120551) (lf 8319474624155668) (lf 120551) (lf 120551))) (node (node (lf 11278859) (lf 200999) (lf 11278859) (lf 11278859)) (node (lf 14911036943) (lf 6415121007530008) (lf 14911036943) (lf 14911036943)) (node (lf 27567950477) (lf 29973569572) (lf 27567950477) (lf 27567950477)) (node (lf 33483510473) (lf 12254361707558) (lf 33483510473) (lf 33483510473))) (node (node (lf 21242381) (lf 218455) (lf 21242381) (lf 21242381)) (node (lf 7664323093) (lf 12530312829980) (lf 7664323093) (lf 7664323093)) (node (lf 32401366673) (lf 31193878584) (lf 32401366673) (lf 32401366673)) (node (lf 32409245359) (lf 16386939738160) (lf 32409245359) (lf 32409245359))) (node (node (lf 16005645) (lf 26210254864) (lf 16005645) (lf 16005645)) (node (lf 49637019) (lf 11978420542494) (lf 49637019) (lf 49637019)) (node (lf 31765017) (lf 8597237677450252) (lf 31765017) (lf 31765017)) (node (lf 6705586425683814452) (lf 8390126299830352) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 9710085) (lf 13449173917023294) (lf 9710085) (lf 9710085)) (node (lf 5335924988247821348) (lf 17336668010512) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 54366919) (lf 17069842153548) (lf 54366919) (lf 54366919)) (node (lf 26511909) (lf 8174478674646052) (lf 26511909) (lf 26511909))) (node (node (lf 9434638161548292) (lf 201009) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 32128196239) (lf 14039199553560) (lf 32128196239) (lf 32128196239)) (node (lf 8318657665534092) (lf 16797525927972) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248651) (lf 8175029235770410) (lf 62248651) (lf 62248651))) (node (node (lf 7400970914441363) (lf 201065) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32932981413) (lf 17341499861020) (lf 32932981413) (lf 32932981413)) (node (lf 12504566293) (lf 16246166313022) (lf 12504566293) (lf 12504566293)) (node (lf 8953355324464302) (lf 8177091893829682) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 15889) (lf 27431573532) (lf 15889) (lf 15889)) (node (lf 16017949) (lf 23129538600) (lf 16017949) (lf 16017949)) (node (lf 113355) (lf 6626088460504078) (lf 113355) (lf 113355)) (lf 34021419701))) (node (node (node (lf 77447) (lf 34157490416) (lf 77447) (lf 77447)) (node (lf 45438603) (lf 8878850632083472) (lf 45438603) (lf 45438603)) (node (lf 61182663) (lf 15346491738124) (lf 61182663) (lf 61182663)) (node (lf 62771943) (lf 7330603494040612) (lf 62771943) (lf 62771943))) (node (node (lf 10615537167) (lf 209815) (lf 10615537167) (lf 10615537167)) (node (lf 10703752285147152) (lf 14589757504540) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 32132402831) (lf 55341104) (lf 32132402831) (lf 32132402831)) (node (lf 34020383467) (lf 16241715602480) (lf 34020383467) (lf 34020383467))) (node (node (lf 14588969297028) (lf 218023) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984091158) (lf 17344184225820) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8600133718083732) (lf 16799283079276) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 12955629021863984) (lf 16243326221368) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 10277415441155076) (lf 17480963652648) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 33324575) (lf 8740315387177000) (lf 33324575) (lf 33324575)) (node (lf 32817757) (lf 11289871009812) (lf 32817757) (lf 32817757)) (lf 64874167))) (node (node (node (lf 52765317) (lf 206093) (lf 52765317) (lf 52765317)) (node (lf 12942525941900) (lf 11565283686424) (lf 12942525941900) (lf 12942525941900)) (node (lf 54367883) (lf 14522128550932) (lf 54367883) (lf 54367883)) (node (lf 6489413298765219912) (lf 8387371615160356) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 27824823943) (lf 216393) (lf 27824823943) (lf 27824823943)) (node (lf 63792787) (lf 17065010286620) (lf 63792787) (lf 63792787)) (node (lf 15187877393) (lf 14525357653042) (lf 15187877393) (lf 15187877393)) (node (lf 8882986311862476) (lf 16380497262640) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 48053911) (lf 215421) (lf 48053911) (lf 48053911)) (node (lf 31748663) (lf 17345794844700) (lf 31748663) (lf 31748663)) (node (lf 114375) (lf 8385169370662924) (lf 114375) (lf 114375)) (node (lf 32302643) (lf 7331431348993084) (lf 32302643) (lf 32302643))) (node (node (lf 15692245060228) (lf 14595423774792) (lf 15692245060228) (lf 15692245060228)) (node (lf 32317) (lf 33331146848) (lf 32317) (lf 32317)) (node (lf 114383) (lf 16375128547348) (lf 114383) (lf 114383)) (lf 65399529)))) (node (node (node (node (lf 99973) (lf 13378667733366844) (lf 99973) (lf 99973)) (node (lf 86569) (lf 11564209944592) (lf 86569) (lf 86569)) (node (lf 30791799493) (lf 14180665039926) (lf 30791799493) (lf 30791799493)) (node (lf 120515) (lf 8601224480872468) (lf 120515) (lf 120515))) (node (node (lf 44898955) (lf 197931) (lf 44898955) (lf 44898955)) (node (lf 14910510607) (lf 16515799769112) (lf 14910510607) (lf 14910510607)) (node (lf 28105345677) (lf 29973573668) (lf 28105345677) (lf 28105345677)) (node (lf 8742248285587656) (lf 14315952304166) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 38084237) (lf 215393) (lf 38084237) (lf 38084237)) (node (lf 15719492133) (lf 14591904996380) (lf 15719492133) (lf 15719492133)) (node (lf 32401363601) (lf 32804497464) (lf 32401363601) (lf 32401363601)) (node (lf 34288819919) (lf 13492926050354) (lf 34288819919) (lf 34288819919))) (node (node (lf 5155429569463331854) (lf 13770107686936) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 65896115) (lf 8458014432464926) (lf 65896115) (lf 65896115)) (node (lf 65385161) (lf 15961736376332) (lf 65385161) (lf 65385161)) (lf 33484564149))) (node (node (node (lf 76421) (lf 66975479) (lf 76421) (lf 76421)) (node (lf 61166247) (lf 10877029858320) (lf 61166247) (lf 61166247)) (node (lf 54365831) (lf 17070110589006) (lf 54365831) (lf 54365831)) (node (lf 61196965) (lf 22026412068) (lf 61196965) (lf 61196965))) (node (node (lf 27560057483) (lf 199987) (lf 27560057483) (lf 27560057483)) (node (lf 16380782793870) (lf 16513104920600) (lf 16380782793870) (lf 16380782793870)) (node (lf 6020685853485732934) (lf 29974097958) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62772907) (lf 15965762908202) (lf 62772907) (lf 62772907))) (node (node (lf 11422415381) (lf 200045) (lf 11422415381) (lf 11422415381)) (node (lf 16792832795812) (lf 14592978742300) (lf 16792832795812) (lf 16792832795812)) (node (lf 6128983214411523092) (lf 15971289976900) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 15195757161) (lf 8600953629495346) (lf 15195757161) (lf 15195757161))) (node (node (lf 25442841) (lf 28505319452) (lf 25442841) (lf 25442841)) (node (lf 21732013664284) (lf 8738116363905064) (lf 21732013664284) (lf 21732013664284)) (node (lf 128735) (lf 12938336296974) (lf 128735) (lf 128735)) (lf 8742593090398388))) (node (node (node (lf 43851399) (lf 66187504) (lf 43851399) (lf 43851399)) (node (lf 61691531) (lf 14038125811728) (lf 61691531) (lf 61691531)) (node (lf 56988357) (lf 14526153000972) (lf 56988357) (lf 56988357)) (node (lf 64872167) (lf 13078728568868) (lf 64872167) (lf 64872167))) (node (node (lf 23526186635) (lf 217409) (lf 23526186635) (lf 23526186635)) (node (lf 10770135703634962) (lf 17338547059740) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 8389164252630158) (lf 28369779760) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34019333805) (lf 25517649968) (lf 34019333805) (lf 34019333805))) (node (node (lf 14592728181380) (lf 203659) (lf 14592728181380) (lf 14592728181380)) (node (lf 33201942195) (lf 27405621276) (lf 33201942195) (lf 33201942195)) (node (lf 60999) (lf 8383657542163468) (lf 60999) (lf 60999)) (node (lf 63299309) (lf 16381571008568) (lf 63299309) (lf 63299309))) (node (node (lf 10280715586651140) (lf 13770113454126) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 50163359) (lf 17477328748584) (lf 50163359) (lf 50163359)) (node (lf 24422941) (lf 6696320571557908) (lf 24422941) (lf 24422941)) (lf 8953906156129462))) (node (node (node (lf 44380817) (lf 216337) (lf 44380817) (lf 44380817)) (node (lf 8316454338906252) (lf 12527360030744) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 14651005509) (lf 14525081352212) (lf 14651005509) (lf 14651005509)) (node (lf 6489413298764681256) (lf 8599302482993188) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7258857692533894) (lf 216397) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7664330277) (lf 24204306460) (lf 7664330277) (lf 7664330277)) (node (lf 15192072781) (lf 15971285258290) (lf 15192072781) (lf 15192072781)) (node (lf 8882779749193900) (lf 16380765699120) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14955029) (lf 213375) (lf 14955029) (lf 14955029)) (node (lf 14969385) (lf 33855422492) (lf 14969385) (lf 14969385)) (node (lf 102039) (lf 8385306809617420) (lf 102039) (lf 102039)) (node (lf 64874163) (lf 8177093236006972) (lf 64874163) (lf 64874163))) (node (node (lf 5299825684777029154) (lf 27431583820) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16020017) (lf 12530323844142) (lf 16020017) (lf 16020017)) (node (lf 52837) (lf 6697282644239380) (lf 52837) (lf 52837)) (lf 128635)))) (node (node (node (node (lf 75403) (lf 66451181) (lf 75403) (lf 75403)) (node (lf 7663276583) (lf 12526286288912) (lf 7663276583) (lf 7663276583)) (node (lf 30789700229) (lf 17341768319030) (lf 30789700229) (lf 30789700229)) (node (lf 30724709) (lf 6626091413294116) (lf 30724709) (lf 30724709))) (node (node (lf 53288587) (lf 207147) (lf 53288587) (lf 53288587)) (node (lf 25681548967) (lf 12389932099608) (lf 25681548967) (lf 25681548967)) (node (lf 31867640517) (lf 14527769911332) (lf 31867640517) (lf 31867640517)) (node (lf 8742248285573288) (lf 8175715893671974) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 27955371148) (lf 221537) (lf 27955371148) (lf 27955371148)) (node (lf 5552520258781464596) (lf 17340694551580) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 16520780026000) (lf 14527776202812) (lf 16520780026000) (lf 16520780026000)) (node (lf 34288293551) (lf 16379155083314) (lf 34288293551) (lf 34288293551))) (node (node (lf 15277104901262) (lf 17343520503832) (lf 15277104901262) (lf 15277104901262)) (node (lf 65889963) (lf 14589760677918) (lf 65889963) (lf 65889963)) (node (lf 47691) (lf 8177086793555980) (lf 47691) (lf 47691)) (lf 34022484709))) (node (node (node (lf 43326085) (lf 66973375) (lf 43326085) (lf 43326085)) (node (lf 20484589372426) (lf 8878025998356496) (lf 20484589372426) (lf 20484589372426)) (node (lf 14114132549) (lf 17070915895380) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 15964957597732) (lf 64342725) (lf 64342725))) (node (node (lf 27560057477) (lf 212277) (lf 27560057477) (lf 27560057477)) (node (lf 15179472425) (lf 11566088993820) (lf 15179472425) (lf 15179472425)) (node (lf 6020685853350202382) (lf 14527770435622) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16806894187) (lf 8176266186360874) (lf 16806894187) (lf 16806894187))) (node (node (lf 24333593235) (lf 209261) (lf 24333593235) (lf 24333593235)) (node (lf 16792832788628) (lf 17341768297500) (lf 16792832788628) (lf 16792832788628)) (node (lf 32941386437) (lf 15971293122640) (lf 32941386437) (lf 32941386437)) (node (lf 15195755057) (lf 13494268229688) (lf 15195755057) (lf 15195755057))) (node (node (lf 12817) (lf 32263430172) (lf 12817) (lf 12817)) (node (lf 34006723245) (lf 8738253802859560) (lf 34006723245) (lf 34006723245)) (node (lf 108187) (lf 16236883763214) (lf 108187) (lf 108187)) (lf 33354359))) (node (node (node (lf 40182407) (lf 203659) (lf 40182407) (lf 40182407)) (node (lf 31855040165) (lf 14587881629712) (lf 31855040165) (lf 31855040165)) (node (lf 61190857) (lf 15346492262414) (lf 61190857) (lf 61190857)) (node (lf 60657319) (lf 16239836557348) (lf 60657319) (lf 60657319))) (node (node (lf 27821153927) (lf 198981) (lf 27821153927) (lf 27821153927)) (node (lf 48065203) (lf 12392068042780) (lf 48065203) (lf 48065203)) (node (lf 13040393805) (lf 31193878576) (lf 13040393805) (lf 13040393805)) (node (lf 32408717997) (lf 31703724080) (lf 32408717997) (lf 32408717997))) (node (node (lf 14429703) (lf 215971) (lf 14429703) (lf 14429703)) (node (lf 16930540709014) (lf 14596199980060) (lf 16930540709014) (lf 16930540709014)) (node (lf 111315) (lf 5992632050796556) (lf 111315) (lf 111315)) (node (lf 63299281) (lf 16383181627448) (lf 63299281) (lf 63299281))) (node (node (lf 24337795717) (lf 17343526271022) (lf 24337795717) (lf 24337795717)) (node (lf 66944671) (lf 24472764470) (lf 66944671) (lf 66944671)) (node (lf 58043085) (lf 6626089265810452) (lf 58043085) (lf 58043085)) (lf 16267915833))) (node (node (node (lf 11565311003780) (lf 210207) (lf 11565311003780) (lf 11565311003780)) (node (lf 8468586027) (lf 14588952197144) (lf 8468586027) (lf 8468586027)) (node (lf 14649952781) (lf 15352399437844) (lf 14649952781) (lf 14649952781)) (node (lf 33481412297) (lf 6626366559638566) (lf 33481412297) (lf 33481412297))) (node (node (lf 7259959083209862) (lf 221519) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8201201173) (lf 27693980700) (lf 8201201173) (lf 8201201173)) (node (lf 13040390673) (lf 16797529598002) (lf 13040390673) (lf 13040390673)) (node (lf 17075330607) (lf 16381571008560) (lf 17075330607) (lf 17075330607))) (node (node (lf 29031214228) (lf 221567) (lf 29031214228) (lf 29031214228)) (node (lf 14963225) (lf 17350626701340) (lf 14963225) (lf 14963225)) (node (lf 25473621) (lf 12938067861516) (lf 25473621) (lf 25473621)) (node (lf 16271074901) (lf 8600954971672636) (lf 16271074901) (lf 16271074901))) (node (node (lf 31050257063) (lf 27700019278) (lf 31050257063) (lf 31050257063)) (node (lf 21998569812016) (lf 17065815621678) (lf 21998569812016) (lf 21998569812016)) (node (lf 58983) (lf 13076581085204) (lf 58983) (lf 58983)) (lf 66976507))))) (node (node (node (node (node (lf 5639) (lf 66975467) (lf 5639) (lf 5639)) (node (lf 31050256007) (lf 34142485600) (lf 31050256007) (lf 31050256007)) (node (lf 100933) (lf 14042957649972) (lf 100933) (lf 100933)) (node (lf 120549) (lf 8175713477752852) (lf 120549) (lf 120549))) (node (node (lf 13766483845252) (lf 207141) (lf 13766483845252) (lf 13766483845252)) (node (lf 14911036967) (lf 17475181230104) (lf 14911036967) (lf 14911036967)) (node (lf 31864494795) (lf 14522132745252) (lf 31864494795) (lf 31864494795)) (node (lf 32407669417) (lf 14315952300070) (lf 32407669417) (lf 32407669417))) (node (node (lf 21242383) (lf 218453) (lf 21242383) (lf 21242383)) (node (lf 8202250789) (lf 33868019740) (lf 8202250789) (lf 8202250789)) (node (lf 28105874065) (lf 28371355704) (lf 28105874065) (lf 28105874065)) (node (lf 6597710796861000750) (lf 16248963387440) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 79499) (lf 13421542128656) (lf 79499) (lf 79499)) (node (lf 50166427) (lf 12530071661598) (lf 50166427) (lf 50166427)) (node (lf 31769177) (lf 6908387804603404) (lf 31769177) (lf 31769177)) (node (lf 16271059509) (lf 8319482677219408) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 5511685) (lf 8918858818762940) (lf 5511685) (lf 5511685)) (node (lf 14107824677) (lf 19352533008) (lf 14107824677) (lf 14107824677)) (node (lf 8036632797480068) (lf 14183617829964) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625445) (lf 11704337454116) (lf 28625445) (lf 28625445))) (node (node (lf 9431338016052228) (lf 219439) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 25681546895) (lf 7261744967225368) (lf 25681546895) (lf 25681546895)) (node (lf 7754883078391948) (lf 16383598451748) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 29152811) (lf 12942094393386) (lf 29152811) (lf 29152811))) (node (node (lf 47000211) (lf 207203) (lf 47000211) (lf 47000211)) (node (lf 32930883237) (lf 14180391872540) (lf 32930883237) (lf 32930883237)) (node (lf 124627) (lf 14526166108222) (lf 124627) (lf 124627)) (node (lf 8953355324476622) (lf 8176267260102706) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 15901) (lf 26218093596) (lf 15901) (lf 15901)) (node (lf 17205148865690) (lf 17338547093534) (lf 17205148865690) (lf 17205148865690)) (node (lf 63003) (lf 6274107298039822) (lf 63003) (lf 63003)) (lf 33484548789))) (node (node (node (lf 69127) (lf 66976497) (lf 69127) (lf 69127)) (node (lf 45963947) (lf 11976541494288) (lf 45963947) (lf 45963947)) (node (lf 31325523653) (lf 17350626701408) (lf 31325523653) (lf 31325523653)) (node (lf 29151847) (lf 6626916047021092) (lf 29151847) (lf 29151847))) (node (node (lf 6316368399) (lf 203069) (lf 6316368399) (lf 6316368399)) (node (lf 29647401) (lf 13765120637980) (lf 29647401) (lf 29647401)) (node (lf 32132404935) (lf 28364529706) (lf 32132404935) (lf 32132404935)) (node (lf 12815647716463692) (lf 13492926047280) (lf 12815647716463692) (lf 12815647716463692))) (node (node (lf 28635902613) (lf 213361) (lf 28635902613) (lf 28635902613)) (node (lf 8470160935) (lf 26868748316) (lf 8470160935) (lf 8470160935)) (node (lf 7755433910044820) (lf 16386429344872) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 15194169905) (lf 16792815695928) (lf 15194169905) (lf 15194169905))) (node (node (lf 22051) (lf 21231601182) (lf 22051) (lf 22051)) (node (lf 33324599) (lf 8880503120762920) (lf 33324599) (lf 33324599)) (node (lf 113245) (lf 8175712672446478) (lf 113245) (lf 113245)) (lf 65400551))) (node (node (node (lf 52777607) (lf 198925) (lf 52777607) (lf 52777607)) (node (lf 31859235493) (lf 17474107523088) (lf 31859235493) (lf 31859235493)) (node (lf 61709003) (lf 15352397864974) (lf 61709003) (lf 61709003)) (node (lf 16270021161) (lf 8386821859342372) (lf 16270021161) (lf 16270021161))) (node (node (lf 27824823947) (lf 209221) (lf 27824823947) (lf 27824823947)) (node (lf 32662447763) (lf 14591099686940) (lf 32662447763) (lf 32662447763)) (node (lf 10892382737) (lf 28366630962) (lf 10892382737) (lf 10892382737)) (node (lf 34019330733) (lf 14318905096240) (lf 34019330733) (lf 34019330733))) (node (node (lf 41758355) (lf 201607) (lf 41758355) (lf 41758355)) (node (lf 16255315509) (lf 17482429013020) (lf 16255315509) (lf 16255315509)) (node (lf 108231) (lf 6907425731921932) (lf 108231) (lf 108231)) (node (lf 16593399697616) (lf 16386939738168) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 12392635386500) (lf 17480967322678) (lf 12392635386500) (lf 12392635386500)) (node (lf 17480430476446) (lf 27693989966) (lf 17480430476446) (lf 17480430476446)) (node (lf 48719) (lf 14313536380948) (lf 48719) (lf 48719)) (lf 13237654558650424)))) (node (node (node (node (lf 69253) (lf 129661) (lf 69253) (lf 69253)) (node (lf 15828877659782) (lf 5569595485728784) (lf 15828877659782) (lf 15828877659782)) (node (lf 5840189336935760900) (lf 17066620928052) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124647) (lf 8389843368857620) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 202023) (lf 11279883) (lf 11279883)) (node (lf 8468059687) (lf 11565298372632) (lf 8468059687) (lf 8468059687)) (node (lf 31863445133) (lf 14523743364132) (lf 31863445133) (lf 31863445133)) (node (lf 33483510441) (lf 8175028698899494) (lf 33483510441) (lf 33483510441))) (node (node (lf 10884489741) (lf 207763) (lf 10884489741) (lf 10884489741)) (node (lf 15718443557) (lf 13767268129820) (lf 15718443557) (lf 15718443557)) (node (lf 32401365705) (lf 31197024312) (lf 32401365705) (lf 32401365705)) (node (lf 34288819943) (lf 16799258171440) (lf 34288819943) (lf 34288819943))) (node (node (lf 24410653) (lf 26212317208) (lf 24410653) (lf 24410653)) (node (lf 65895091) (lf 12390737405982) (lf 65895091) (lf 65895091)) (node (lf 56994505) (lf 13075507343372) (lf 56994505) (lf 56994505)) (node (lf 6705727369733253172) (lf 8601369972890704) (lf 6705727369733253172) (lf 6705727369733253172)))) (node (node (node (lf 18098693) (lf 13449173914926142) (lf 18098693) (lf 18098693)) (node (lf 10421728492671526) (lf 17474107488272) (lf 10421728492671526) (lf 10421728492671526)) (node (lf 60658375) (lf 17344721109068) (lf 60658375) (lf 60658375)) (node (lf 62247653) (lf 8385584908751908) (lf 62247653) (lf 62247653))) (node (node (lf 9434638162336260) (lf 203057) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 13080233331854) (lf 14176638508056) (lf 13080233331854) (lf 13080233331854)) (node (lf 8318658068973708) (lf 29974093862) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62248619) (lf 8597241703982122) (lf 62248619) (lf 62248619))) (node (node (lf 76309) (lf 202089) (lf 76309) (lf 76309)) (node (lf 32932981397) (lf 17478939338780) (lf 32932981397) (lf 32932981397)) (node (lf 15725791765) (lf 16383605267518) (lf 15725791765) (lf 15725791765)) (node (lf 8953355323415726) (lf 8388198127935538) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 25443857) (lf 27669317148) (lf 25443857) (lf 25443857)) (node (lf 32799285) (lf 11979762719784) (lf 32799285) (lf 32799285)) (node (lf 128733) (lf 11701382566926) (lf 128733) (lf 128733)) (lf 8883537143515348))) (node (node (node (lf 85639) (lf 66713848) (lf 85639) (lf 85639)) (node (lf 61692587) (lf 12526297312272) (lf 61692587) (lf 61692587)) (node (lf 31327621829) (lf 28356665356) (lf 31327621829) (lf 31327621829)) (node (lf 64869095) (lf 8386134664569892) (lf 64869095) (lf 64869095))) (node (node (lf 4865508142411944966) (lf 211265) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 91699) (lf 21231582236) (lf 91699) (lf 91699)) (node (lf 8389164252632262) (lf 58486832) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408721101) (lf 16379155080240) (lf 32408721101) (lf 32408721101))) (node (node (lf 14592728181394) (lf 219505) (lf 14592728181394) (lf 14592728181394)) (node (lf 5588619561984085014) (lf 17481623703580) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45639) (lf 16799551514734) (lf 45639) (lf 45639)) (node (lf 12955629020815408) (lf 14319978842168) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 10280715587439138) (lf 24472749622) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 17062194735) (lf 16515252404264) (lf 17062194735) (lf 17062194735)) (node (lf 25475613) (lf 6274108103346196) (lf 25475613) (lf 25475613)) (lf 66973415))) (node (node (node (lf 44380805) (lf 208141) (lf 44380805) (lf 44380805)) (node (lf 16243074880676) (lf 23125309464) (lf 16243074880676) (lf 16243074880676)) (node (lf 61707915) (lf 28358762516) (lf 61707915) (lf 61707915)) (node (lf 6489413298765219880) (lf 8177090014781476) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27829018247) (lf 218441) (lf 27829018247) (lf 27829018247)) (node (lf 16654588274322) (lf 17339889242140) (lf 16654588274322) (lf 16654588274322)) (node (lf 13040392777) (lf 14526162962482) (lf 13040392777) (lf 13040392777)) (node (lf 8882986311862444) (lf 14319173532720) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 48049799) (lf 219517) (lf 48049799) (lf 48049799)) (node (lf 7664849433) (lf 17483234322460) (lf 7664849433) (lf 7664849433)) (node (lf 126687) (lf 8596275604768780) (lf 126687) (lf 126687)) (node (lf 64875251) (lf 8175856285416508) (lf 64875251) (lf 64875251))) (node (node (lf 85543) (lf 26894712904) (lf 85543) (lf 85543)) (node (lf 16544305) (lf 33868019808) (lf 16544305) (lf 16544305)) (node (lf 130783) (lf 16787446980628) (lf 130783) (lf 130783)) (lf 65399513)))) (node (node (node (node (lf 71303) (lf 13378667731269692) (lf 71303) (lf 71303)) (node (lf 6587436581) (lf 23123212304) (lf 6587436581) (lf 6587436581)) (node (lf 28641168005) (lf 14592981903414) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 11429457447972) (lf 124611) (lf 124611))) (node (node (lf 53287563) (lf 199979) (lf 53287563) (lf 53287563)) (node (lf 14910508559) (lf 6415533324393496) (lf 14910508559) (lf 14910508559)) (node (lf 31867642573) (lf 14525085546532) (lf 31867642573) (lf 31867642573)) (node (lf 8742248285587624) (lf 15965226037286) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 28089589389) (lf 217441) (lf 28089589389) (lf 28089589389)) (node (lf 15719492117) (lf 23379074076) (lf 15719492117) (lf 15719492117)) (node (lf 16520780028104) (lf 32807643192) (lf 16520780028104) (lf 16520780028104)) (node (lf 34288819887) (lf 14317562916914) (lf 34288819887) (lf 34288819887))) (node (node (lf 21381328527) (lf 14044985595928) (lf 21381328527) (lf 21381328527)) (node (lf 50157211) (lf 14040004859934) (lf 50157211) (lf 50157211)) (node (lf 56988313) (lf 16236615331852) (lf 56988313) (lf 56988313)) (lf 34021435093))) (node (node (node (lf 84613) (lf 66975471) (lf 84613) (lf 84613)) (node (lf 61166245) (lf 8455126335372304) (lf 61166245) (lf 61166245)) (node (lf 60657287) (lf 17344989544526) (lf 60657287) (lf 60657287)) (node (lf 64346853) (lf 12941289087012) (lf 64346853) (lf 64346853))) (node (node (lf 23257750149) (lf 202035) (lf 23257750149) (lf 23257750149)) (node (lf 16380782791822) (lf 17062862831640) (lf 16380782791822) (lf 16380782791822)) (node (lf 6020121941324106766) (lf 14525086070822) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 61707947) (lf 16790399774762) (lf 61707947) (lf 61707947))) (node (node (lf 4973805503337735172) (lf 203117) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 16792832795796) (lf 24452819996) (lf 16792832795796) (lf 16792832795796)) (node (lf 6128983214008076308) (lf 16246167885892) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 15195757137) (lf 8390122273298482) (lf 15195757137) (lf 15195757137))) (node (node (lf 14865) (lf 25183772) (lf 14865) (lf 14865)) (node (lf 49638061) (lf 7190141419416616) (lf 49638061) (lf 49638061)) (node (lf 114331) (lf 13488094208014) (lf 114331) (lf 114331)) (lf 8883330578753716))) (node (node (node (lf 52240007) (lf 197891) (lf 52240007) (lf 52240007)) (node (lf 16103756617354) (lf 8458287431325712) (lf 16103756617354) (lf 16103756617354)) (node (lf 61182661) (lf 16795909023756) (lf 61182661) (lf 61182661)) (node (lf 62770887) (lf 13491047002148) (lf 62770887) (lf 62770887))) (node (node (lf 27821153931) (lf 219457) (lf 27821153931) (lf 27821153931)) (node (lf 10774259140945442) (lf 17475986537500) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 8389164117101710) (lf 28371355696) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31871310509) (lf 26324529200) (lf 31871310509) (lf 31871310509))) (node (node (lf 77335) (lf 211321) (lf 77335) (lf 77335)) (node (lf 33201942183) (lf 16520084232220) (lf 33201942183) (lf 33201942183)) (node (lf 36375) (lf 5780426305054732) (lf 36375) (lf 36375)) (node (lf 32409246417) (lf 16793889441848) (lf 32409246417) (lf 32409246417))) (node (node (lf 24338846373) (lf 14044991363118) (lf 24338846373) (lf 24338846373)) (node (lf 66944695) (lf 23399022638) (lf 66944695) (lf 66944695)) (node (lf 32815693) (lf 7329639273875476) (lf 32815693) (lf 32815693)) (lf 127609))) (node (node (node (lf 52769425) (lf 202005) (lf 52769425) (lf 52769425)) (node (lf 16243074877580) (lf 13764315330584) (lf 16243074877580) (lf 16243074877580)) (node (lf 10891856397) (lf 14525349788692) (lf 10891856397) (lf 10891856397)) (node (lf 33483510503) (lf 8389845516341284) (lf 33483510503) (lf 33483510503))) (node (node (lf 7259957204161670) (lf 210255) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 7664330261) (lf 24472742940) (lf 7664330261) (lf 7664330261)) (node (lf 13040392721) (lf 16246163167282) (lf 13040392721) (lf 13040392721)) (node (lf 8882986310277292) (lf 14319978842160) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 9857679021583380) (lf 215423) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 14969369) (lf 34124382236) (lf 14969369) (lf 14969369)) (node (lf 126615) (lf 6907838048785420) (lf 126615) (lf 126615)) (node (lf 65922739) (lf 8388199470112828) (lf 65922739) (lf 65922739))) (node (node (lf 5299825134215644166) (lf 16520106008652) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31289) (lf 14179591298094) (lf 31289) (lf 31289)) (node (lf 54885) (lf 7330601346556948) (lf 54885) (lf 54885)) (lf 33356411)))) (node (node (node (node (lf 99979) (lf 66448109) (lf 99979) (lf 99979)) (node (lf 14105727527) (lf 13763241588752) (lf 14105727527) (lf 14105727527)) (node (lf 8036632798268098) (lf 17479207796790) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576901) (lf 7329778860313636) (lf 27576901) (lf 27576901))) (node (node (lf 44906123) (lf 208171) (lf 44906123) (lf 44906123)) (node (lf 23533014671) (lf 8738114216421400) (lf 23533014671) (lf 23533014671)) (node (lf 29715958413) (lf 15352403632164) (lf 29715958413) (lf 29715958413)) (node (lf 8742248285049000) (lf 8386822127777830) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 13380115) (lf 197987) (lf 13380115) (lf 13380115)) (node (lf 25414690469) (lf 17478134029340) (lf 25414690469) (lf 25414690469)) (node (lf 16520779501712) (lf 15971287879740) (lf 16520779501712) (lf 16520779501712)) (node (lf 34288291535) (lf 16791473516594) (lf 34288291535) (lf 34288291535))) (node (node (lf 15281266963606) (lf 17480959458328) (lf 15281266963606) (lf 15281266963606)) (node (lf 13081980261530) (lf 8740314044999710) (lf 13081980261530) (lf 13081980261530)) (node (lf 63069) (lf 8599299261767692) (lf 63069) (lf 63069)) (lf 34022484693))) (node (node (node (lf 51714693) (lf 66969279) (lf 51714693) (lf 51714693)) (node (lf 20492643227170) (lf 23123247120) (lf 20492643227170) (lf 20492643227170)) (node (lf 5912387943877872708) (lf 17345794850900) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342693) (lf 16239836553252) (lf 64342693) (lf 64342693))) (node (node (lf 11839114384516) (lf 210231) (lf 11839114384516) (lf 11839114384516)) (node (lf 12869137) (lf 23126883356) (lf 12869137) (lf 12869137)) (node (lf 28105873039) (lf 15971282112550) (lf 28105873039) (lf 28105873039)) (node (lf 16806894181) (lf 8177090820087850) (lf 16806894181) (lf 16806894181))) (node (node (lf 28628560531) (lf 201071) (lf 28628560531) (lf 28628560531)) (node (lf 93751) (lf 17479207775260) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 16246171031632) (lf 29718055573) (lf 29718055573)) (node (lf 15195742769) (lf 14318905096248) (lf 15195742769) (lf 15195742769))) (node (node (lf 49689) (lf 33337176092) (lf 49689) (lf 49689)) (node (lf 33872505004) (lf 7191378370007080) (lf 33872505004) (lf 33872505004)) (node (lf 128715) (lf 16374323240974) (lf 128715) (lf 128715)) (lf 31780407))) (node (node (node (lf 44376711) (lf 205711) (lf 44376711) (lf 44376711)) (node (lf 25412589197) (lf 8740312165951504) (lf 25412589197) (lf 25412589197)) (node (lf 8177645701663940) (lf 28357193742) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8671741968485542) (lf 16377276035108) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 23529857679) (lf 200005) (lf 23529857679) (lf 23529857679)) (node (lf 24609384083) (lf 12529507520540) (lf 24609384083) (lf 24609384083)) (node (lf 15187877453) (lf 31197024304) (lf 15187877453) (lf 15187877453)) (node (lf 34020383437) (lf 31972683824) (lf 34020383437) (lf 34020383437))) (node (node (lf 40185491) (lf 217465) (lf 40185491) (lf 40185491)) (node (lf 16929599868054) (lf 27674057756) (lf 16929599868054) (lf 16929599868054)) (node (lf 114393) (lf 11288797267980) (lf 114393) (lf 114393)) (node (lf 63298281) (lf 16795500060728) (lf 63298281) (lf 63298281))) (node (node (lf 30783394469) (lf 17480965225518) (lf 30783394469) (lf 30783394469)) (node (lf 25683648159) (lf 17479219870774) (lf 25683648159) (lf 25683648159)) (node (lf 66435797) (lf 8314939138657300) (lf 66435797) (lf 66435797)) (lf 13237654830239832))) (node (node (node (lf 13764334259332) (lf 198949) (lf 13764334259332) (lf 13764334259332)) (node (lf 6589011471) (lf 20426274840) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283113540) (lf 15971277393940) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33481412265) (lf 22294847526) (lf 33481412265) (lf 33481412265))) (node (node (lf 74257) (lf 211285) (lf 74257) (lf 74257)) (node (lf 15719492147) (lf 28499290140) (lf 15719492147) (lf 15719492147)) (node (lf 15187874321) (lf 28369254456) (lf 15187874321) (lf 15187874321)) (node (lf 15195741743) (lf 15970863194160) (lf 15195741743) (lf 15195741743))) (node (node (lf 41760403) (lf 13420736819216) (lf 41760403) (lf 41760403)) (node (lf 31748649) (lf 17488066179100) (lf 31748649) (lf 31748649)) (node (lf 23374409) (lf 13075507339276) (lf 23374409) (lf 23374409)) (node (lf 16807945781) (lf 8319480261300286) (lf 16807945781) (lf 16807945781))) (node (node (lf 24606232199) (lf 28505325652) (lf 24606232199) (lf 24606232199)) (node (lf 35395) (lf 17340694577198) (lf 35395) (lf 35395)) (node (lf 58987) (lf 14313536385044) (lf 58987) (lf 58987)) (lf 66451187))))) (node (node (node (node (node (lf 9735) (lf 130811) (lf 9735) (lf 9735)) (node (lf 31052353159) (lf 17487010528368) (lf 31052353159) (lf 31052353159)) (node (lf 11428729413) (lf 14180396604468) (lf 11428729413) (lf 11428729413)) (node (lf 124645) (lf 8597925945964564) (lf 124645) (lf 124645))) (node (node (lf 71179) (lf 208165) (lf 71179) (lf 71179)) (node (lf 8468585999) (lf 10878103600152) (lf 8468585999) (lf 8468585999)) (node (lf 28105348749) (lf 15346766466084) (lf 28105348749) (lf 28105348749)) (node (lf 33481411273) (lf 15965226033190) (lf 33481411273) (lf 33481411273))) (node (node (lf 10884489743) (lf 210263) (lf 10884489743) (lf 10884489743)) (node (lf 8202250773) (lf 34136456220) (lf 8202250773) (lf 8202250773)) (node (lf 32401366729) (lf 28374507576) (lf 32401366729) (lf 32401366729)) (node (lf 34288819947) (lf 16386402865200) (lf 34288819947) (lf 34288819947))) (node (node (lf 7612941) (lf 19352536592) (lf 7612941) (lf 7612941)) (node (lf 65896125) (lf 23126917150) (lf 65896125) (lf 65896125)) (node (lf 25473561) (lf 7330600272815116) (lf 25473561) (lf 25473561)) (node (lf 16807938613) (lf 8389851421921360) (lf 16807938613) (lf 16807938613)))) (node (node (node (lf 9705989) (lf 130687) (lf 9705989) (lf 9705989)) (node (lf 14107828777) (lf 16512031143952) (lf 14107828777) (lf 14107828777)) (node (lf 101959) (lf 8458432923343948) (lf 101959) (lf 101959)) (node (lf 30722629) (lf 6907841270010916) (lf 30722629) (lf 30722629))) (node (node (lf 9434636550935556) (lf 220463) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32128196263) (lf 13764321644568) (lf 32128196263) (lf 32128196263)) (node (lf 8317833031813260) (lf 16385209064484) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62773995) (lf 12254898578474) (lf 62773995) (lf 62773995))) (node (node (lf 47001235) (lf 209251) (lf 47001235) (lf 47001235)) (node (lf 32930883221) (lf 24184383516) (lf 32930883221) (lf 32930883221)) (node (lf 108179) (lf 14527776727102) (lf 108179) (lf 108179)) (node (lf 8953355324476590) (lf 8387373494208562) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 25443869) (lf 26220194844) (lf 25443869) (lf 25443869)) (node (lf 17205417301146) (lf 17475986571294) (lf 17205417301146) (lf 17205417301146)) (node (lf 114397) (lf 6625951021549582) (lf 114397) (lf 114397)) (lf 34021427925))) (node (node (node (lf 10231303) (lf 66974449) (lf 10231303) (lf 10231303)) (node (lf 23533541003) (lf 12388858357776) (lf 23533541003) (lf 23533541003)) (node (lf 52793029) (lf 17488066179168) (lf 52793029) (lf 52793029)) (node (lf 27577895) (lf 6697284791723044) (lf 27577895) (lf 27577895))) (node (node (lf 10611335695) (lf 205117) (lf 10611335695) (lf 10611335695)) (node (lf 15179469329) (lf 14039999593500) (lf 15179469329) (lf 15179469329)) (node (lf 27836386959) (lf 28364533802) (lf 27836386959) (lf 27836386959)) (node (lf 12815647313021004) (lf 14317562913840) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 28635900549) (lf 215409) (lf 28635900549) (lf 28635900549)) (node (lf 5586648824694721558) (lf 16519547359260) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600134121530516) (lf 16798746208360) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 12955629021876304) (lf 13494536666168) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 26147) (lf 26213924894) (lf 26147) (lf 26147)) (node (lf 16539167) (lf 14591102855208) (lf 16539167) (lf 16539167)) (node (lf 25475669) (lf 8386818906552334) (lf 25475669) (lf 25475669)) (lf 65400503))) (node (node (node (lf 40182405) (lf 199949) (lf 40182405) (lf 40182405)) (node (lf 31855037069) (lf 8883523556536336) (lf 31855037069) (lf 31855037069)) (node (lf 53843595) (lf 16383592684558) (lf 53843595) (lf 53843595)) (node (lf 15194165801) (lf 8597928093448228) (lf 15194165801) (lf 15194165801))) (node (node (lf 27829018251) (lf 211273) (lf 27829018251) (lf 27829018251)) (node (lf 48064147) (lf 22573764636) (lf 48064147) (lf 48064147)) (node (lf 15192072783) (lf 29977243698) (lf 15192072783) (lf 15192072783)) (node (lf 31869737645) (lf 15968178829360) (lf 31869737645) (lf 31869737645))) (node (node (lf 48049811) (lf 212349) (lf 48049811) (lf 48049811)) (node (lf 14970409) (lf 28479367196) (lf 14970409) (lf 14970409)) (node (lf 126675) (lf 7329638200133644) (lf 126675) (lf 126675)) (node (lf 30729779) (lf 16799258171448) (lf 30729779) (lf 30729779))) (node (node (lf 15691170269828) (lf 14045667956808) (lf 15691170269828) (lf 15691170269828)) (node (lf 16546361) (lf 16521173721172) (lf 16546361) (lf 16546361)) (node (lf 65119) (lf 15962810114068) (lf 65119) (lf 65119)) (lf 65400565)))) (node (node (node (node (lf 71301) (lf 16807942717) (lf 71301) (lf 71301)) (node (lf 15829951401606) (lf 10464712994832) (lf 15829951401606) (lf 15829951401606)) (node (lf 28642218693) (lf 17341499883572) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 8600949602963476) (lf 118467) (lf 118467))) (node (node (lf 37558923) (lf 214313) (lf 37558923) (lf 37558923)) (node (lf 6319525391) (lf 8737289582694424) (lf 6319525391) (lf 6319525391)) (node (lf 29717011141) (lf 15348377084964) (lf 29717011141) (lf 29717011141)) (node (lf 32407655081) (lf 12941557526566) (lf 32407655081) (lf 32407655081))) (node (node (lf 21258769) (lf 211297) (lf 21258769) (lf 21258769)) (node (lf 15718443541) (lf 14042147085340) (lf 15718443541) (lf 15718443541)) (node (lf 28105347729) (lf 31730751544) (lf 28105347729) (lf 28105347729)) (node (lf 32409243343) (lf 12943168139314) (lf 32409243343) (lf 32409243343))) (node (node (lf 8194894349) (lf 13423691717656) (lf 8194894349) (lf 8194894349)) (node (lf 50161323) (lf 12528176360478) (lf 50161323) (lf 50161323)) (node (lf 65385173) (lf 13487825776652) (lf 65385173) (lf 65385173)) (node (lf 34022484723) (lf 8390129521055848) (lf 34022484723) (lf 34022484723)))) (node (node (node (lf 18106885) (lf 13449173378055230) (lf 18106885) (lf 18106885)) (node (lf 44388005) (lf 7047751441333264) (lf 44388005) (lf 44388005)) (node (lf 52792967) (lf 17482160586828) (lf 52792967) (lf 52792967)) (node (lf 64344805) (lf 8596691142857764) (lf 64344805) (lf 64344805))) (node (node (lf 23257750155) (lf 208177) (lf 23257750155) (lf 23257750155)) (node (lf 16380782793894) (lf 14588955371544) (lf 16380782793894) (lf 16380782793894)) (node (lf 106063) (lf 14523743888422) (lf 106063) (lf 106063)) (node (lf 65920747) (lf 13079533875242) (lf 65920747) (lf 65920747))) (node (node (lf 11416121877) (lf 209257) (lf 11416121877) (lf 11416121877)) (node (lf 32930876053) (lf 13768341875740) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523140) (lf 16795922131006) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8953285932850350) (lf 8319478650687538) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 49695) (lf 27669333532) (lf 49695) (lf 49695)) (node (lf 32799261) (lf 8878441536445480) (lf 32799261) (lf 32799261)) (node (lf 113307) (lf 6626363338413070) (lf 113307) (lf 113307)) (lf 8883537143515316))) (node (node (node (lf 102023) (lf 66713840) (lf 102023) (lf 102023)) (node (lf 45962891) (lf 13763247902736) (lf 45962891) (lf 45962891)) (node (lf 54891205) (lf 28356669452) (lf 54891205) (lf 54891205)) (node (lf 61198023) (lf 8597240898675748) (lf 61198023) (lf 61198023))) (node (node (lf 4866635141830415366) (lf 213313) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 7395894803) (lf 16513910193180) (lf 7395894803) (lf 7395894803)) (node (lf 7825252091006094) (lf 28369254448) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408721069) (lf 16791473513520) (lf 32408721069) (lf 32408721069))) (node (node (lf 7471476828873860) (lf 202101) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25683650215) (lf 14183613110300) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 9776968768524) (lf 61017) (lf 61017)) (node (lf 12955628752379952) (lf 15969252575288) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 10280713976038404) (lf 33331146819) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17062194719) (lf 17065010315304) (lf 17062194719) (lf 17062194719)) (node (lf 24422989) (lf 11289873106964) (lf 24422989) (lf 24422989)) (lf 66973367))) (node (node (node (lf 52769413) (lf 197903) (lf 52769413) (lf 52769413)) (node (lf 16241060825228) (lf 11977602119704) (lf 16241060825228) (lf 16241060825228)) (node (lf 8247326714725514) (lf 14523739169812) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6489131342348980264) (lf 8317827504185380) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27829026447) (lf 211277) (lf 27829026447) (lf 27829026447)) (node (lf 92725) (lf 17477328719900) (lf 92725) (lf 92725)) (node (lf 15187876425) (lf 14527773581362) (lf 15187876425) (lf 15187876425)) (node (lf 8460567284127916) (lf 15968447265840) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 6414433838244998) (lf 210303) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315497) (lf 32241664028) (lf 16255315497) (lf 16255315497)) (node (lf 114327) (lf 6626088192068620) (lf 114327) (lf 114327)) (node (lf 65923827) (lf 8316593774820412) (lf 65923827) (lf 65923827))) (node (node (lf 7394316839) (lf 17344202864712) (lf 7394316839) (lf 7394316839)) (node (lf 32313) (lf 34136456288) (lf 32313) (lf 32313)) (node (lf 114335) (lf 12251945788436) (lf 114335) (lf 114335)) (lf 65393369)))) (node (node (node (node (lf 75399) (lf 13378666925963324) (lf 75399) (lf 75399)) (node (lf 7661178405) (lf 11976528377872) (lf 7661178405) (lf 7661178405)) (node (lf 30791801541) (lf 16517131452470) (lf 30791801541) (lf 30791801541)) (node (lf 16661580728514) (lf 6274247689784356) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 40705675) (lf 203051) (lf 40705675) (lf 40705675)) (node (lf 5444222897855681550) (lf 11977615236120) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29717011085) (lf 14525353983012) (lf 29717011085) (lf 29717011085)) (node (lf 8460291869348008) (lf 16377544470566) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 54862479) (lf 218465) (lf 54862479) (lf 54862479)) (node (lf 15717386773) (lf 16516057685020) (lf 15717386773) (lf 15717386773)) (node (lf 14390073069712) (lf 14525360274492) (lf 14390073069712) (lf 14390073069712)) (node (lf 32409231023) (lf 15966836650034) (lf 32409231023) (lf 32409231023))) (node (node (lf 25677346447) (lf 26212352024) (lf 25677346447) (lf 25677346447)) (node (lf 65896107) (lf 8458289310373918) (lf 65896107) (lf 65896107)) (node (lf 65385113) (lf 16786373242892) (lf 65385113) (lf 65385113)) (lf 34021435061))) (node (node (node (lf 100997) (lf 66975423) (lf 100997) (lf 100997)) (node (lf 31182900388) (lf 7189176125509648) (lf 31182900388) (lf 31182900388)) (node (lf 8106588688450694) (lf 17482429022286) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245573) (lf 13491046998052) (lf 62245573) (lf 62245573))) (node (node (lf 27552717445) (lf 205107) (lf 27552717445) (lf 27552717445)) (node (lf 12869161) (lf 17337741787160) (lf 12869161) (lf 12869161)) (node (lf 6020685853485732878) (lf 14525354507302) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8812479994762410) (lf 8175716430542890) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4974933052512019460) (lf 204141) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16791892478100) (lf 16517131430940) (lf 16791892478100) (lf 16791892478100)) (node (lf 32940337861) (lf 16383606840388) (lf 32940337861) (lf 32940337861)) (node (lf 15195757105) (lf 8601365946358834) (lf 15195757105) (lf 15195757105))) (node (node (lf 25442833) (lf 25200156) (lf 25442833) (lf 25442833)) (node (lf 66419381) (lf 7471616398224424) (lf 66419381) (lf 66419381)) (node (lf 108235) (lf 14312731074574) (lf 108235) (lf 108235)) (lf 8883537139837108))) (node (node (node (lf 43855495) (lf 199555) (lf 43855495) (lf 43855495)) (node (lf 25412589221) (lf 14175564766224) (lf 25412589221) (lf 25412589221)) (node (lf 56992457) (lf 14519711049742) (lf 56992457) (lf 56992457)) (node (lf 62770855) (lf 14315683868708) (lf 62770855) (lf 62770855))) (node (node (lf 21378702983) (lf 220481) (lf 21378702983) (lf 21378702983)) (node (lf 5516420680164066322) (lf 23129509916) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 107089) (lf 28374507568) (lf 107089) (lf 107089)) (node (lf 34020383461) (lf 27938287664) (lf 34020383461) (lf 34020383461))) (node (node (lf 14430743) (lf 213369) (lf 14430743) (lf 14430743)) (node (lf 13081309170838) (lf 17344721098780) (lf 13081309170838) (lf 13081309170838)) (node (lf 60951) (lf 5850795049756684) (lf 60951) (lf 60951)) (node (lf 63299305) (lf 15970863194168) (lf 63299305) (lf 63299305))) (node (node (lf 23264053893) (lf 26218119214) (lf 23264053893) (lf 23264053893)) (node (lf 50159263) (lf 17065829265454) (lf 50159263) (lf 50159263)) (node (lf 24418845) (lf 8174064210298900) (lf 24418845) (lf 24418845)) (lf 16271594041))) (node (node (node (lf 52777617) (lf 205077) (lf 52777617) (lf 52777617)) (node (lf 89647) (lf 14039194286104) (lf 89647) (lf 89647)) (node (lf 14651005453) (lf 14526155098132) (lf 14651005453) (lf 14651005453)) (node (lf 32407670473) (lf 8600951750447140) (lf 32407670473) (lf 32407670473))) (node (node (lf 7259959083474570) (lf 216399) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15718443571) (lf 26888671260) (lf 15718443571) (lf 15718443571)) (node (lf 15187876369) (lf 16383602121778) (lf 15187876369) (lf 15187876369)) (node (lf 122479) (lf 15969252575280) (lf 122479) (lf 122479))) (node (node (lf 40185493) (lf 217471) (lf 40185493) (lf 40185493)) (node (lf 31748661) (lf 17349552955420) (lf 31748661) (lf 31748661)) (node (lf 8670640303869078) (lf 8174475453420556) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8813030826419378) (lf 8599305704218684) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5299825683971458054) (lf 17344739735628) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31281) (lf 14591908161582) (lf 31281) (lf 31281)) (node (lf 58981) (lf 8597238751192084) (lf 58981) (lf 58981)) (lf 33355379)))) (node (node (node (node (lf 99987) (lf 66448061) (lf 99987) (lf 99987)) (node (lf 14107824679) (lf 14038120544272) (lf 14107824679) (lf 14107824679)) (node (lf 7473132551373956) (lf 14595397822536) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576869) (lf 8174203796737060) (lf 27576869) (lf 27576869))) (node (node (lf 53302923) (lf 210223) (lf 53302923) (lf 53302923)) (node (lf 32123999911) (lf 12527371054104) (lf 32123999911) (lf 32123999911)) (node (lf 31863442061) (lf 15971281588260) (lf 31863442061) (lf 31863442061)) (node (lf 120427) (lf 8387371883595814) (lf 120427) (lf 120427))) (node (node (lf 13381139) (lf 200035) (lf 13381139) (lf 13381139)) (node (lf 25414690453) (lf 12531118139420) (lf 25414690453) (lf 25414690453)) (node (lf 43603) (lf 16246165788732) (lf 43603) (lf 43603)) (node (lf 34288291503) (lf 7331292567861298) (lf 34288291503) (lf 34288291503))) (node (node (lf 15281266963598) (lf 26213891100) (lf 15281266963598) (lf 15281266963598)) (node (lf 17205419926698) (lf 8881051534403614) (lf 17205419926698) (lf 17205419926698)) (node (lf 42571) (lf 8389842295115788) (lf 42571) (lf 42571)) (lf 34022484661))) (node (node (node (lf 43330181) (lf 34290392767) (lf 43330181) (lf 43330181)) (node (lf 10492233332311050) (lf 16515797671952) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11546532115680324) (lf 17483234328660) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 60132005) (lf 16377276031012) (lf 60132005) (lf 60132005))) (node (node (lf 14038137640068) (lf 214327) (lf 14038137640068) (lf 14038137640068)) (node (lf 29647407) (lf 11978407427100) (lf 29647407) (lf 29647407)) (node (lf 32132931271) (lf 16246160021542) (lf 32132931271) (lf 32132931271)) (node (lf 16806894157) (lf 8600952555753514) (lf 16806894157) (lf 16806894157))) (node (node (lf 28635900563) (lf 205711) (lf 28635900563) (lf 28635900563)) (node (lf 8470687283) (lf 14045636759580) (lf 8470687283) (lf 8470687283)) (node (lf 32941386389) (lf 16383609986128) (lf 32941386389) (lf 32941386389)) (node (lf 15195230801) (lf 15968178829368) (lf 15195230801) (lf 15195230801))) (node (node (lf 49681) (lf 33874049052) (lf 49681) (lf 49681)) (node (lf 97855) (lf 7473128226723880) (lf 97855) (lf 97855)) (node (lf 104091) (lf 12938336301070) (lf 104091) (lf 104091)) (lf 33353271))) (node (node (node (lf 52765319) (lf 206083) (lf 52765319) (lf 52765319)) (node (lf 31859235499) (lf 16512031178768) (lf 31859235499) (lf 31859235499)) (node (lf 104011) (lf 14525079779342) (lf 104011) (lf 104011)) (node (lf 119401) (lf 16789594468388) (lf 119401) (lf 119401))) (node (node (lf 27824824975) (lf 202053) (lf 27824824975) (lf 27824824975)) (node (lf 32662973107) (lf 13766462820380) (lf 32662973107) (lf 32662973107)) (node (lf 10892384785) (lf 31730751536) (lf 10892384785) (lf 10892384785)) (node (lf 34020383405) (lf 32779563056) (lf 34020383405) (lf 34020383405))) (node (node (lf 41759383) (lf 219513) (lf 41759383) (lf 41759383)) (node (lf 16930540702870) (lf 16520352668700) (lf 16930540702870) (lf 16930540702870)) (node (lf 111303) (lf 6274107029604364) (lf 111303) (lf 111303)) (node (lf 32408720081) (lf 16248963387448) (lf 32408720081) (lf 32408720081))) (node (node (lf 24338844293) (lf 14044993460278) (lf 24338844293) (lf 24338844293)) (node (lf 34275684015) (lf 14595954616396) (lf 34275684015) (lf 34275684015)) (node (lf 66435789) (lf 12251944214548) (lf 66435789) (lf 66435789)) (lf 13237654830239800))) (node (node (node (lf 13766481742980) (lf 199973) (lf 13766481742980) (lf 13766481742980)) (node (lf 14911036971) (lf 16513104885784) (lf 14911036971) (lf 14911036971)) (node (lf 5984022775292528652) (lf 16246155302932) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 31333388969) (lf 12941557522470) (lf 31333388969) (lf 31333388969))) (node (node (lf 6581132813) (lf 212309) (lf 6581132813) (lf 6581132813)) (node (lf 7126927893) (lf 45137948) (lf 7126927893) (lf 7126927893)) (node (lf 15192072721) (lf 29979867192) (lf 15192072721) (lf 15192072721)) (node (lf 17074804271) (lf 16245742149680) (lf 17074804271) (lf 17074804271))) (node (node (lf 41760395) (lf 19336542224) (lf 41760395) (lf 41760395)) (node (lf 31748633) (lf 17488603052060) (lf 31748633) (lf 31748633)) (node (lf 31765077) (lf 13487825772556) (lf 31765077) (lf 31765077)) (node (lf 16808995413) (lf 8389849006002238) (lf 16808995413) (lf 16808995413))) (node (node (lf 31052354215) (lf 32263430240) (lf 31052354215) (lf 31052354215)) (node (lf 101059) (lf 17478134054958) (lf 101059) (lf 101059)) (node (lf 58947) (lf 15962810118164) (lf 58947) (lf 58947)) (lf 66451179))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82683365ed877e1eb818606f97aa5f2856e0f78e06417a1df14ca1db4bb91474a59145875cdba2ef90494b3c4721d246b31ac92cd874e0c64675c0b1d69da1395d00e1ea830287187463959c09873e1923f061cb0a3827e01061c72f782d60c08345870cbba41261bf2318b8586ecb7e25561b709e804186cce2a42961af2248aed1acd2d24ab46af1ab8aea1ac61ab8508fb9869c2c6868cb220bd619f2d68b5e1d0619b28f8efe29961971eaa0d9864cce64ab618f03380b6010618b1bb8f0a3f060c32f7a0c1861cf7682f61832ca82f585fca3e2038a5d834cfea834517b4b8917985ee0e64aa520f4b8920e2ac61773e48f9a30b4a8f2c88a8d46bd1b246b61734bb91ef4a591ed85bcf023f0423f1a4869a08f85b185acbde1ed9f29859c28a2a361632c4a15f3318fc5856c5b619a61572c189f22f8615306f9f55853ca4a2e1614b04a8041851ca1626961432a98881253ca3e2bd8be229889ae202894d84fcbba2a3613b1a5a1374ad917d43cd2b643c61333e28f8230b60a782992dd4a7d2a64a75007402900630b612f29290063bb5167290916584ac52677561272f6900e1ed9081848ca422ed8a8d847ca422a3611b2078a85845ca0a2318949844c8be255610f2908a8548bd23248b410b0b4885e2bb4107041801a04260373258c5a80d610b38d8e3e30b61073c98f4630b610316d873983fc5b61d060fb2cb82f583dcb2e82c60f30bf81a20cd518746c918582ec75a82751ff82e91fd83bcd5a12a60eb487a0e74b892dd838c75e82760df3e382d6836c5b61ad60d72f38f7e1e290555d5c3022f79f2a1d082ca0b585d956bd5ae5d560d32f38f7e1e79055833c4a230b60cb3df878a82f60c74b492cd4b5d2d68318a65480d20240992b64b560c74ad9201830c7a60b59f2982fcbce3faa09e41592ce82ed2d24b955af0dc95ad82dc2be0bd60b30b182f582bcf1e3cd8c2d82ad22e48c92bd829d2e246660a30b18f9e1ad609f3fa9025826c2be7ca439f017839d825cbb62078a89824ccb632c8aed823cd66393603332da031822c49230b60871228779820cc5e34a607f3168ddd7eeccae3599fba108607b2cba0773e18fe181cc0a22bb518f49f918d81bcc96393447f046851e11f606b2c98d223f860671fe88f62066063238814d471d12643e494348691c5246c91a2508b85817c24a816c0720a460573518d8d814cc9a30b6047399a04548ece6648e604f1fe8a5a205604b29e82a1811cd42360604304481fe052603f3988dd580ecb1a2bb60373a88d2d80cc0b21075f6f0209f6d496d2a6496602f0c28306010602b1718c2d433d2ca43344770e28475809cc2239350ab42a8015808c53a02984aa3058421807c3061d0601b0e1868216a601731c8dd9804cc8a803ce76336484b1ff893e212600b1fe8c4e2968819801cb1a2a3600324d89122e151634b191617ffcb7a254523b3508c8a3608c0249892c648e52a3084814949dc7fe21250bb02c8aed42bcc9634b4f1749d926509bc23a3b3838e46d91c242b90ba45890ee4a885ae3c586e209b4deb351838a04588f637a5ffb02984197fdd0ce49dd2ca4554deb37a847d430d0c249d51134b191117fcc11623d8dea1205fef0218c7e0f4511b3258fd634a50b742d91197fad13a493cc02430924d7f9c80202a899632a886d7f8cdd6354cd523558b857f7d1124b191517f6cc2e010840e30b80423e89fd70b686bd7f4cee23d75fcf40f8fd63d75fcb045847544ad2ca44a45a708e85a545bd0ba45b5fc71ff808631f88417f0d07a4285fbf1ff808631f8845459cb1e2a451274b191250fbd1164b29165003c38e10f86820fb800e16b5fbb00a84a9256c95a2d5894d7edc8ce2545fb349c90d748690d57ebd0d246fd2a646f5fab0218c7e0f35fa749a91034a99101015cc4a01583a5490d0b64908c01702c13235984a937acd8644992c64984de33788c0a37a55170e2808e14783e943dd2e243d41f33188d2507bc1ee00a81f1533cee21928f6552ec6fa1b586fe545549352494ba3c494cd6ebdc0a6eb862a7315c0b189862e7025fa304f8b857e7ccae3538e5d7e6d2b24ad91a1475d2ba34ed2964754d3734e8c0634d5f972f59f497e4c53e7e25f8f228888a2bb5f8b3598e517e1df863a28e867af5f8776c8e7e76d5f837d98e497dfc74a7ded0164048c2d7dddf3e0d19f730bf80410fbcc8e0fb5f6f1ff8a8231d88497dad0764285f673588d5e2e15f634888ce74b491fd338cce62f98ce17d7c2fe05048ff23088fd419cbda2bb90662e150c743191f17d6c7ae1e997e57d5cbd621588c6280899d7d4c48a1595f4f400848a1dc87457d2c8562695f474009049396c8c62514e572f68f9e403908215187451cfce5a3058e551cec73e2e087397d0cd463605f3f0b282fa0d15f3b38c8e3607a5f3715484217cccda23718c2d7cbcda63728c2d7cac3020ce580760195421b19539601c6ea1b4980504ac12204a8b857c9c24a1765f230e0839d) (ReplayFast.packedGroup 6 0x1f090818c7c02e0a4631b3ff8b855eccef25ec631737d90598c4c06e01889598c3c8ca30b630b232894516fcf9616f8eed8c1cb46414630312787458bfc8d238489998bed24649562f747b896d8bcc06603e62ef00d82918aecc1a3d642cf0b3a2b9264df6626488dd885c6e288562eb2148969484ccda48492558b9c06e20f62e331a8dd98b7c8ca2e152a70b692a57d8df6229762db85c89658b5c97285c90598b4ca6233992222f862cf43192998b2c2ca01062c73dda2c33fa8bcd8afc3020cd62bb16e82558adcc7621062b38648a5d8abc8c626662ab21489713dbcdfa25c4f633db8c0e3d862a70b282558a8df66394629f31888418a6c3f21af5fd70fe9fd58a5c126060487b21e8fb98a4c08631f83d521ecaa621e628f2a98fc5897c8c2259625b19184621ae614716d86ad844e10e838c082210606706fa047231899d7fccdf61e6905d7f2c90a2e15f7737c89654b8cf8e3f852d3024809e26752cb019806e2a252c70b692b70278aed4acc82e84352a70b38041477c9ba35f88fa25991ea4774bc72f2a111253cbc625352972c8a2594a0cc467fc426f17b826d49fcbde7dd48872be888545fcf7e45f526718aa25d497cbd6851439f315839d492cbb2838410b2f7810948ccc32811447f0e1847d415cc4681945a70e385a5299c38a7f240570e0805516bc38e16b45ab0e385a916cc38e16c43eb0e183e90f9c3860f944830e2848111ec38a11e44870e28485204c7fa20448171fe8815206c7fa206439b0e083990e9c3820e9496b2f2896928fca3e2994a5f28f8a5d29aca3e29a4be32f18be12f3cbce41543272f48325416cbce41650532f39051418cbce41849772f2897525ccbca25c49672f2896525bcbca25b43a30e083a10e5c3820e550b348c90b1476d23247640174a9801543ad2a643a52134b2921146ed2ca46e50ff4b290fd491d2ca49951e74a591e5439d29643951234a591212acd2b62ac511f4ad911d48fd2b64ac51e34b491e145dd2d245d513f4b8913d465d1964a0521b465925d472d19647250e348690e143bd27e43b50ab4b190a9437d2c64374c034918c01485d24a300521348f8c012acd2122ac50b34858ab1005d0b200561572f1a1557f3cc5e7f3611b2c68bb6846628b0af8339417cbce4174a872ee8a8588bca0e88b600b016a009533cc7a5335f9332b9f9120ec7fe20e48471ff88453bbca4a3bb425729382552a5ca422a54a8b2908a892a4ca422a448df20188dd20fc7fe20f48431ff8841267cbd6267486f200886d268cbd6268499b2f58999269cbd626949ab2f589a9420cbda42043432f783410cdcbde0cd433b2f78339871c7a6871612f3e4a12d7cfcbde7cf488727888858a1cb263458fe10d1cbde0d162832168aed89fc80e21f627b00b829d89dc8c6254627306ea26f0c087ae0cfcbde0cf626b85e8fc12a1ca423d38a85899caea0bd62632f588562bb625f187862e728625b0bda25709ea18d83ccbde83c62532258aed893c7a60b586b54b5ca5a67147633c48a3e2ec87624b5624b48292d9869cc6634b52d740982664b557cf06881ae01055270a2a1a5097d52609797cd891df9a1fd624327c8e9988fc3de73f623b09682f588de0a61fd4fff3ff8ffa30b62332d78b8241251d34ad91d1365cdae3658c2d88bce2e7d261f70d2a1f588ac3de73e62273f192aa4b7d2e22f392de415516b4a99169888c2be2f781ba0cda21f02d80ce0be9f71844ce8e2598d72844621b1b7a2173de8fc5884cdfa0f79d11221ccd22038885826cb2282651cf47a91cd7d2cbde7d2620f05b80417d2c1de7d24a6328f8a6187ec85222061e73a792b24ad928d84fcb1e84f61e32038879548c6665488669395c34a39550bf005921a42f61671eaa1f983fc7a246c83060c2a18d826cf5685957cb3168c2d2a3ca422ee8a8d5edc30a2338b855ecca3e0968a65548c07e0f3520b48c920947ad2e247a51f33258e4946cd0021dba0fd453cbce3dd914d45fc79a879514f37d8e9a417a0e64a14e5787d8e561db97b20dc95222f7a09a0af837256b86e61e997b61eb97aa0f7856e1ed97de3df8bce1df83022f7836a0cd947a06181be5f28e0614c914a450914e48c92b646c91f245f92f687890622aa8b4625d613f290a13d882caa22a78699881ca3e2bf82663c28ba6299611b290a119825ca4282562033348b1221489ca22061ff0dc9521878c77e1eb869a0f797a95ecc3725ec52934a59291395e1e2395a1f587ec5b68284e572f690021ed83021d18e560dca1fa7ca8aea84985460cf61fb56b97b61b3a1fa5ea4a872098a8587ec56e1e09da5801ca422ee8f568014e573e78e5684961eb1ed8bda82661e387aa1e287dc3725c3613f3cea13d878e1e20dc952287ccbde8265f2b2f79f29878c7a60dca1e1548c36254861e356b97b63dfa1e1859ca422eea16587bc2be2f783360bd81a209da18d87ac3725f761e70f78699878cbce0da83720d8970e51e95222f7830283082be)) (q (ReplayFast.packedGroup 6 0x643e64e6438442659664f10d842a6494deb3118de9992cca2991c09a1076643351848598fccae10542cf09d82cd98ec0a610466371718eed98cc06603f65f3328a5f198bcaae98da63298b999998dcaae10999166498436988990d98cc42610a8442988996598bc42e1098aae988995998ac09a10666270268411988c09a987cca2106661b1918749985cfd63d6661321c8a29983c48a13566072f7a5fe981a60b0dc836a519660797f8bde980d59a0df942197fc3560d2835e51265fb97b9575916e45a05265f72f6903a42765f3106803230b440f10386b955dd5760dc970197bc34a0d795cd97ad5ce0d79575979c09a978ccae106467f19f85a9977c6860f965db0da837e56665d704ca5d302481f5973cd4a12165cb07e817d90fca8290f65b7023852a96d65c70268041004c5b2004924d970c7ea66665bf3258bd62f68d4e3a88e4996ed0b60fa65b732483e996cc76a13665af398a55d96acdaa30b65a70b994d5968ccae7fe659f084a589966c04e0e54aaf2ab9a1a6668446649594318386167334aaf2ab99ba11299152abc44211399411a4dcbe7b1844676f468f1a48aae1a365972c98b2e040644f0bba44d964c13214e84a9963c0b2029899d7e9cc4a9619fa6361658b045a3f9961c04e7c865832279fc58fecd4a13f85968fe848595ec08e95e657f15184a97fdc5967fd814d95ecc8e7f7c5061659fde0fa4be72f98bf2361657704584f21215bdf95d9bde1889c8595dc5f617c9b9d95cce06416656f21489c225a656b273896d959cee21765beb6fa9bfa72b85fe78a64e30188226938656318585ea7185beb9589bea1859c95958c5e617a9ba9957cd4e375655b02582ee94365572c78bba3cea10d954ce1e2188999953cbb62318a0636c882e251631b2efa319952c8aa318806e21165472c189c22f86543091812e010653f145852a742653b2c18b962f8523b30c923994dca163b26533029a4cd94bd2ee4bc91ee48b89662a68be18cecdf27dd8f7e8ce652b3448fe1806cece806652701b8c6222a8841948deb276b8e827ab418312c8076060651f0f7879a748651b4a49229945cbba2ef9275944c872349650f0198101942c43210e9c69941c06a940cc720f364ff14f841582ae0aa3f164fb00d82a16fbe4fa6fb9c9e1879b996fbc61a1859bed93ede3a6f7862e72164f701c82a17cdccae7cd64f33268fa593bcb922f864eb2e489da2f864e707581ca01064e3047817d937c12605f63ff2d7a3fe2a464db01f80862a264d73078c2639464d33028e51933c4223e68cae42064cb2d189653d7cc6a3d764c3843a4c284764c7847a10e092a4c3020829192fcb5a2d7874592ec48a13664b7824842192ccae60b4899e92bc8d601064ab26989a22b98b7e0d160972c6a095929cd5623764a301c807a2a262db3818852230a2da41857cf92197ce7dce4860d0833e0b49f7106cc1a606c8041927c0d202e8041926c11e07a64972de8945924c3020cf648f21981b6267648b3088f65921c2fa0b28339920cf7e1a563b38ec88118a9c2fa8a9647f3f086b240b647b12284e191dc2fa2e16473018817d91bc8c225b646b1228739919d0021d064630c185d98b2c2d28b25f7727788c22149f7542cd0b23f1645f4029081916d10243464573c08efe604645336f84e9913c2420b7644b3068f6589ec01a89e43d731e83d5453ccc6453644700780360a764332c2a431910cdbe136643f020927590ed05e85e8fc590dd05e83a8be190ccafe2c5955d90bcc9e3268aed90acb8e28f55635588b0e61d64270e2839d4b7d2de2f8642306f8335907cb8e8cd641b2038a61892e24a82754973c29495905cf0289acfea89a8bcd904cfc282ae0aa2f8640f3dd8f7a60e640b3b99f25901c11a13e847583bc4c283b64031268c2d461d1864bd63ff2b1833984ecf7e84e92e98fed12a45563f736e8e594b7d2de48742a72ef8dba251429b0a980220a663f38d389718fbcefe3f063eb2c98d1622e63e737d905d8f8c132010602304ca0218f7c1de26a47633fa8761805cd5a80563db2018b858f5ce2626663d323189558f3cc963178c2d46cc30246c63cb3dd8fc10fcc3f211b63c731aa3c33538c2d485d21625088118efd00e1d063bb7eb88118edc3a68ecd1ca4434e3338e8e3230b63af31b88418eac2fe07283354afc86e2bb50b342c92bd8e9cc1a3d763a323389558e7c11e05e639b1b28fc18e5d00e420639321589998e3e0f24a5638b1519f898e1cf823bb638301e8c76211637f214a25d8b4cb8e2bd89da203a2d18dec1b601063772118c6e25463730d1a36f07181d20105f370299f358daccd288663678ca90498d8d0021db9049396ca0639661ab334a1a98d7c5d23bb62c33dfa2c18d6cd1230b635723189a98d4cc7e49d634f47b92298d2c09a11b63471f083398d0cdba28689468cfcb7a412633b47b92ee41763378738a3d8ccc07a21062f78bd92ed8cbcaea0ce632b2de89558c9c3fe3e88cb98c8cf9e) (ReplayFast.packedGroup 6 0x5b964bf122a4bd54cc6d61bb86fe54c687b3a9a395a1dce26a1768732038afe2e78a5d9f6c2c29f66857a158e2638a97e9a15d86239197f1915e856915981da1bcfa28a0686b1619799a19c6fa1b59771a18d09a3ada85f3e787aa8e5685b31b883921ecb1221e6857177a4563c29879a14cf523cb8c2da13e1da14b51e747988f9a12c9de878684738b89a1a0ddfc6a0d884121eca5e4818ce634e92ae21e68433328fbd35acd6a237683f1e5a2c5885ccc6885683b0f084d9a0dcc6e13668333e787be420682f38b8ec9a0acf7a1b58fc1a09c7961e19839a08e8225fc858a5d6682315b857e5e666ef19d8c6a9bb668f1d2a68e1d1681f3e69081a06cf523cba10986ce1b242068173e7a72da04cf4e372904936bcf4e36b90497e5ca127e5680f01da7958e9cc068e9680b7a2862272f5bdf6f79ca278785fe6fc67bf824841d709cc069ef5bdb6f69c263a09c1da01cc1e30a8fa69d5680369c88f66a566c7307880230988069b163372bfa3359ffc11e02481e18d4c0868d467fb37d8cca90e67f73028c1634a67f301f83d19fbc8b234d67eb0ea86759f9cfa23e59f2d9f8c41210580ae82467df39b9eb59f6c85e80e5fdb1739fd99f5dda217d9d819f4cac22b186b99f1e7c631b8b864058dd58a7c89a8a767cf0928741866cafe86667cb76d9eca39e9eb125ec97a2e167c731b8d5637567c331c83d19efcc1637567bb2b08ac61ad67b706389699ecc09203d5ebf10086bd1a9ddb67af8e767b246a31a986a22bb67af2ae8b8560fcafe2c4983d9eac8c226d8e069e9e52e41767a326da4ed8dec1aa8de679f07082359e6c4961d1679731e83d1905cf7690567932f5885680e678f122855d8acccd22e7880e8ac678b07680419e1cb7e26767832c28b923c29f619dfc3be13a677b3678c2d8d2e34a03e67773fa92dd9dcc8569a8639b3dea3999dbc09a03f5f63276880e7d88be19d9cc6a917e55e9178dd5922cc0a9225477162859251d61d31d68f029d986b23ef50271d68f0240950231fda1d2408676b37ea46d879e1e63f167673c0a76335f90219d7cb161bf8fc59d6d9be6a18e766a467572008a462bb674b9d289b65a067534cf835e4dc674f057816a010674b26c89da5ae62b32bfa2b1980e5fe98067473b18ec27826743170a7359cfddae6d8896276e673b3028c1634c67370ae8255899cab62b482f51f8cac289947df1f887ea1f787f277047e31f89da61fb9e711f8c7e21f59da19ccc09201880fd9cbc7b286ca3959cac9ee27989ba52b53674d980414d3d34e0104fcb91ba2ce3a64fbf3ef8a9e3f267273dd8baa3c0875a82f6723417a17291b62b38ac8fc98a6c7be3e782c68a661cf2c48b9e2038f0a873671f1eb9f299c6cf761e5a0bd9c5cf9e3e485d99c4c2d61ee83419c3c1c239189a59c2cb7e0cd641b2e7a419543c3760de94490dbc36e0d5835e507436f0db950d95ec43a95e65237e1a521857cb0685763432efa341446cc5e446601b17ba0197fccf7e7fc67070b28335650c61e650556390c9561885cb1688566df2f6a6dd9a7cb8e9a7635b31da35993fcfea835644f32ba4fd8d1c0969134183049818146cc2d68d1439f1e991b10e0c3820e7505701490557eec53e7ee4eeb3b98c223068e523ba90812a1cb1a2a16703171a12d932cdf293290599bfcf762f364af26989a2219a4ad9bee15627c922a4a48e9d80eca4280e66f73bfa1cf8738a5d9bcc9c22148965264cb8604d8991865cf9e86551df2308baa47766ef19d86623b88f599bac3022f790022ef8b859b9c2be83ca18d9b8c8c295b66df29188022cba6db3e18aed9b5c0e634b52033c4920228f66d30bb8aed9b3cfea2e58b0a3dd92dd7c2df0a77e8e6e7c366cb6fb9c021799bb19b1ce4e26a66c337e8df24ee66bf0d393059aec72a2e166b70989c019aacbda29188024f8cf9e9aa42a728182a54f4d3e226d89da4f453e34f889c24f342a71ff88060a963eb1ff88028fa66b32c78a899abcb2e29188023e3a6ab0b18aed9a4c2d61af5e874cb83624dc5e439a49371732de427329cba17c9e85732c5e61789cc9790dc9a78d860a79066a71da83aa19966a306a88d6267669f2bd8be19a6dc7676c860a773635b2a0884540bccfa8d650234088b3a40b657f04c8d6695f60eb2f8a0ea416484b01e8c6e212541b3888e1630b53b74ed8c2d0dbd41a0db94d183bc12683b669735b8c2d9a4c34a4e35fdf0239fdd9a3c5b61f2668b02680f5940c076940668730283cd9a0c34a5d3667f0d8837254359a36688bde87da67b55e835e57f4adb2b68bda2ae9042426909e3ae8fe199dcca210566733b385b199bc44656b666b2f6909a346909d999cc6611a806a0f3664b119a649998c8ee57c665f0d49579996c31e29695f9995ccae107665322c80fd993d18a45a85a9970cb662d88e1635b645b91683a567fcca210759a31da996765987ee970596766887f267f595b026809215859170c3a041643d90e666991610b9959))) (q (q (ReplayFast.packedGroup 6 0x543642b2bda429a4dc306a4d635f3e5a35d60fcb0a60f641b2bea4199ccc2269cc511b3ab91199c1c2fa9c1494f2e3894d004c38e00462db26ca2d992cc2ca92c641f2bfa41d4a0c38a4a069a32328d6da55c64aa46cee23da690b231900236e8a06a55a91a4128c76a42699f3408fe1a66e54a01b884631d8fe1a65cec63ae8959a64cb622bb698f3708a1a254698b33d885a22e4e4339089a9a61c7b28e5698331e8f69a5fccce9be697b138a7c2135697726b8959a5ccc6a3da5fdb1749fd940acfea40a696f2938a4a176696b391a931a59cfea416696312781411b6c6da45f695f2c7a121a56cd0e3f869574058e12874cbd62318a06874a2ad9c3ca129c3695331c83aa3776773284a771a53cd06a53515f4578595a53ccee30b694b23381418f6ca468f669471bea841a50ccaa394693f3048c2a3d9693b2928f65a4dc5ce9cd69330708a0aa4bc8c6268692b37490498cfc95a2548a828cf692743b91c185bc6ee85b69232318a06254691f101855d86fcbd686f691b2f588c6281a5523968db2366a14d8d5cdee213a3559e2c3f611b41cf073a789a45ccde20491bb46e9255a44c8c6280a391a42cbd6954a14f30b9f7a85363d72318a068f56207218925d864cf0a881a1923ef614b2b482c285269072188aeda3eccd21bc8fc59eacb929ea68278d38be18c0e02e8c08041993ccca88665ef1dda7e98fbcef28f2635b8478a962c69fc58bccc6e49d62b3092807e0a843270d283250e6cc4a0e662571b586fe54f62431ec877291a6227020a3597d4e74e13852c31b586fe53943270c980e68bc50f71518ec942cccc68904bd32a2a2b6847432797b834a0c94b4b1e89f510c9e8faa42a8fa1bea9063348b122f492c2895835e5baa40e8898fc62d28b424aa90f6839905e37b966a0ac90b20c9884e214818649796b9895c35ea0952c38fba8fa1bea906334a8ba2c483220d796ea3dd87968898fc63fb92c246ba752a4487f61d4901a57f8dbe993a2565a98a2205c895a7fb84e9895cdbe400964e8ac904a21c88e287396ce2c880ce9e5a2b613a8a8a057a255993c67a17785b61d9a64e760691315b962a57f87a21dc87dd889cf7688968fb0d2a3ee0d7a9061be908aa3e8cd221c8faa34d9db1a34cbbe05c8dd2a3462b32ee8bbe5b396a63c2a2b1a43df3241255131bb86fa1bf9511a42cfaa428674309da741a41e8ba03aa9059aac48a156498b0b18f9e1eaa3962f690022908bba2c8a6aa2bba02e32a886e2628b85a41c34aa40c35e5a2651b9468e99a30c5b6a3068ff3caa35da3ed6de16295cd9c3c8569c361c33d5a1c1a3dcdc213a68f32f588c6953a5527de8b86923a02d21fc85226c887da3bc566029841da3acc6e31aa10d8b3c9c6214819637ea2cd96cc3aa122a5b1811ca0a81168e79d384d5a38d2ea48f8fb9905c6f290552032e89201a27cdfa14b4f6f2148f6da1fc832252607302aa071a0fc09201063ef20ba87d866cafe8fb482f97fa8e2a0f92e633983520d7834a20b94faa27828a866689fa0f92ea48f8f7603995ce1bea8e6a279669a39d52682c96ce2bca3eda38e8baa38835e0d2966a5ba82b21e186d63de834a0c8a6020d7882e03995ce57fa8e645e92aaa27e36aa2768e71a686960f7859aa2696298dacb128da68e3a2e835e0d296ea859882d9d0c3069d063778dd89495d7c57e162975d9a1c07604984b29a184a9a37c0b69d38235866c25a86696cda36ca222565fb37ec8d8592fc7b292f61b33e787be86c64bf1daa4bda35ca2208d68d32318a0a25468cf30f83a5a26c7b2a2668cb53683aa53568c731583a5a30c7a2a26c76a91a688b928817d9c6c56e574637f26ca37d9bde10aa0c482f20ba719866cba2866482f20ba87d905ccd23ef482fa2e834a0d7882e905a5fe2c4a89d20bc35e0d2882e5ba62f30d7a88989ee27a8bc64171bb8796905482f9c6835e0d2882e5b9647f2718e9920bc82e97f61d32b28b8520be8be8748a2220ba89a1d68f021bb835e0d296ce59a8afe2e88f7a9bda47e2028d7257f817225661d30d7834a87496a520be5fe874834a0d796a6a2f8faa0c8937257f8a222ed8dc205c895208d895a23288ce231809220b81f685da72da2fcfaa429689b1bb8faa0d7a899a2ec352a2dc35e0d294f92f1c8522f168b37fb84dda2be02e2e168ab23284a235b68a72e5a4132c2a411a18e86242968a338aa8318b3ce9a8b3897125fc97e2bb6857391a831874e1d29c6c34a0d7964d874e87e2ea8f021d6a71a874834a0d796e9874c35ea1f86ee3ea83220d2835298094faa26966a874a89e0ac87863de875a3c086ee2ea8bd22c4a82a4aa92ae4b090f645ea0c646b869a40987f60f68b4a2d083264838186141885258aa8561ec8569874c6ee8748cc6a27c0ea5a2689b0d2835253e832298087aa3e780e69cba5ee58a878e15b9da5a25c48a137689356c858650b687f0d7a87da23dfe62bb688b0d494f9a21c34a0c880ea980688335f96dda1fc34a) (ReplayFast.packedGroup 6 0x4d1a0664a595f9819e0665799092581960e2ef8f0a2e3934688895e23dd8b0a1bb87923f092aa03aa0e657b905e9bfa30637b8fe657d8302874606758390925818f7628893460de94da826a22257e95e22e3934687b80ea2af95ee8c1a06657d6b2b0af91b9ac9d5fe57cab26583837a53682be3dfa2728af9f2a57881be1dfa7aa57d6b2783095e9ac8d2ee47ba37da6ac852a6a57bb1e187965ee6b1f10b9db116fcf2e16f514f1e4914dac6cb7e2516b173e585d21ad6b130a28a91907ea5e173aa651b2cf0a3de86ca90757db3dfaa9d582d60a0dc97d9887c7c606ea21dac3c28aaad62db0afa71d601cf7e1e6a2d91b8c6e257a43d793683d542ed0ba6016b0b1b39cf991dca4e91d4467119a6218fdcbbe8fd5d1774c9c321809d15abdcba2abd6a0b3b8aa09ac1cb5a35b6b03ac09dae749842a72b6b03ac09c7210d9c39ac0c42e1109d091b6c2ae1b660cf8338565abfce0e35b6afb74a844673e6af72be8a3dabcc56e73e451f73f9b661479d49abbc54e98f51bb0de94d9335ca168dea4ad258cc1a34c452730e887639c881246e8cd5067c11a14989620678485813cb22843405b016a04da49e00a0168a5aa49667308ea671abacbda4286ae701ba3adab8cc223da6927a49827103ec87203e6adf496912dab6c6560f56ad75ac837261751fb47ea419ab4d1b22e0a321ab3e2ca2bb6acb21489ca25c62d7381a2d5a8cea329a76a4b2d1aa49ab1cf7e8c1656f2c289c2ab1a56e47a91ee48792ee2f88b3a9bf6ac72c28f762d18b364b744530f7845189acefe3dda269ab0ce6e3a09a89aafd99e40799c516fcffa16f63079518e0648791ea839a3069bc51fb47e91ea8df6abb85ca25d4b2d2ca5f36ab73d2a95daacc7ae0d06aaf01880fa00a817d81acf8681a6aab872a11daa9cbba2e1582f2cba1ed59bd66e0dc982daa8cf223d0a109aa7c7929ea6a4f2e489b6a936a9b0aea0f98d9cbbe374a365933c9861cf551731ea4cd2fcc30240387b61d1400b3248d4a148800911fd11244995162fc847daa5cf764176a931be8cd23dda0a990ec7923818f7690e681f105a63ea076a8f3168dd5aa2c7c607790822de8b8226a8ae60d16a873c2a335861cba23bfa18520bd01a20b66330ae827683e6203026a631475d1d688067b70af83352cfcbca3de82b28e692aa47a920e2cfa7b55d4c62a1fd573f04d81e95ced73e5d48f125ce573f3c08f0a5cf5de37779de63999de1aa0dfae05553e32f693e1916c2c24ad5497312a459524d4925259445a9fc892027886da50caee7d9a941852c2ba85254973bf949525ec32e25e6a7b27e8cc677e60df1e9a0dda02cc9a90b9f8e2118b1e34d63b70bf83356fcc05e8ed8811499dbf2499a809a9dc6267216a7317e9ccd787de1e17b861a7225e1f72886027876a6f010a79b80ba7997c1ce128e45cdf30b8d2a7de8f26171a385734df067378c467345f073158c4a7c16a6b47aa0e68978aa64146a673e386b5a98c2c61ad6a5f83daa5b01982a1a95cc06328aa533da8fe18c5cfea8c56a4f38188c294ba571a8fc302a8f6a4b2a98975a91c3aa40b846da90e2de30b6a3f1eb9f4da8ec992420514f15f914d0cec33a88760db3e3a0d952dc0b2106544752d83725116a372928aeda8ce9b24876a2f1d686c61fd4db336c8c2da8ad2ca2f45ffb05981760105f5316e87767d452171fe921514ec53a3289ff99a5ca462928b6e2dca695a85c116982cd4612066033289af56edcdc22565af780c841e02b8aed6b7c8aaa85417b8af87c9048c17a04883356b1e5fe982a6016acc02a00780fd6abc4b69995aab6aa9ac60c383126b7842a6bd5aab6ab9aaa0c59ba16abdaae0c59bc610a9bb56abdab210a9aad6b1c30e0c49ac5438c02a00780f516bcece16b419f06790e244d6a2700a801e106848e0f3400b0fa800a1216a173188d318cec79e8ce579fa85979da88c0929266a1f0afa6e608baa1b0be8335a85c3725756a130b081ae0cd541f0dc836a5076a0f0da8372523426b08e8269a82c64e7c96a0700b803607a697b007a979a80cdf2a6c56a32e38b922e696a1a5ec132a5e60ab2c2a0a9a29cf02a2969ff11ba9fb0268421950d5ae15b97a90f2e7c213883c90cec33a0bd8092019a541a7dc06aa7ccc660f467f30f79761977ca4e29082a194ccb224b264cf197a7f17a2e4ce94c82d20d15e471298c2d78ec4369775ccf7339c9e791860a78e5ccfa7c9cce1799e89a7cc5e217c9cbda7bc1ba87169b347aa0e6a6c69eb2c586fe3f069e70f78531a78c04a0c78149a77c44696169db02385060fa69d77199cb210e9c316e7db9e1819cbd601e0924af553354c9805a74cf7e1a669cf1dca479a72cf7e4b769c70918291a70ca422928f69a6fc7928f969bb0afa2bda6dcf9e42069b325c896e2a9a305a6bcae60cd69ab417a17225d621f0af8341700c69e7cd5bf36fc9c021899b9d87be21e87b60bf2a7a0bda69c2da1ad52b33d08b1e4ac676b26ea769543c362)) (q (ReplayFast.packedGroup 6 0x543941e53e837e505540f0c0a3bd4ebcefea1c534b4eb83724d254072868a1e51f53f730c8c8a48ca2fa33753f301394954fbc04a64553eb047a9790a9cbbe0a9537f017937d4d8c5564d853e72ecab85402d00aabf53df2e49f614eccc564ec53db12da0154f5c60699c53d3089a7fd4f3c8d27c1405b31380594edd0124ed53cb9b180254f1c4ce9404d6b04f8d694accbb64ac53c32eea33d0a9c2a6a424fcb26e8fc94efcb12a3e528335192814eec172a3d53b73e5a8fd36bcbba36b53b301788194eae172ab253a77cba7e64e8c4061af5397018a39d4e0d0128d7537f315a3b20e0537b2cb90a54ddc552968411b13e811a990536341ea4cd4d5c7167d944334d5843271c843a736443310c842a77e53577509d0a1119c394cfd3564cfa9d610d843e71d53574d5aafa110844a743535770c9c2a1139c3d4cfc42a10cab1d4cecc0aab8533726d94b14ccc01e00e81327dc52a30c392a14cad5b60f7963d4c9c44e336532321c886d4c7d7365d28efe5d1520fa2ea67e534837a5664af31e4a3152acce46aa2402700983220d2a75100cc3266b1402700c9e864c7920e0af80322f780263ea93622018a465028f76830a2da87c93c2a0193ae1df86d62bc8b222ca92fa38193fa4f692ee89a91ee501a37e2ac531f87a920d00cc03248349732ee93f500cc0320098faa25c90994bece061e4905d25cc806291a6ea25c8032ad993560098f764d8aa9e2b183729c7934925cc0320098bde3ea8372830a8060afab7500cc3020098faa1ff880200e80321ed900e8f68b8a4bea16a0cf8ac62ba8186849a72e4298dee3ad81ea3ab8ea622e8972089a8d925cc0262c289724f4a8254c2c7b60c0a32e9cb52fb2018a469ba93561eda4924d880262c2a7a248791ea26d818691b8dee492d24a84949734d893d291b897221493cd492caea85a520f4cf83724e350531e4a185309cefe3dda19a4924bcb1d7a0c92d0cdf2417403f2e8875aadb40270099e4200f8b42adf836aad74b43adf92fa0d893052ace6ea4f9403f4d8802600f904e3098c1e00ca0c289c93c24eb8e5e1088e064dc83624cb80e62f2939100fc03e2d0937900fd40a009d37a4c2803e0098ab2423ab652accb424d88c26307940e39290528b68ab1414e6c24ee8c1e00ca0c24f284220de933a03993962f2c6ce0f79d2d2d0e2724df4ab36fb9339009d37a009930a00f932a4d889b62e488c24cd93763dfa7a63df933641489b62e48bca37c8ab22c382ae2f892de4878b42483885289c93212acd33641493262c1885226d8b922f28be24b7921e4898b4247aa6e22ac81860aaa9ba0d087ae4c753274e0a2da4cca3ea4c953834c780ea4e95377414a0c289c93a14cdc77e41489b62e4a272924a1f24c781862c38be248791eaa6ca6e237c93234cd93a5414c9b62e48e064148fea4d9a7aa8c1877e1e6a492061a9b2a8c921e4f5a7a22c98b0e9d5a1f24c8536726d8b922a78aa62f8a34e897532b4d89376830a2724ef937e4ea93f2381879a3df936641792ee4bc91ee48b8be22a68b0e25c932a061a9b94ddd36227393d28fa93e94d9cb8a2ce8b964fd93ed4d4ccbe87e50532e488c294baa6a414921e2a78be14c2c37e0dc9305009d37a0df80264d4a6be4c25353009803a00cab7aad6534f1e2a4c94cde3ea4ec4b9b2eda6b1009c02600fc35e4d940274d8a2724dfa0c289c8b9a2018a469ba802600f803a00c93360dc93764e0934e4d2878a3df8fea8c1a9ca4d48b0e03a93194dfcf86423a4d684953372e68c2630a8c1e304937e4f193b6ad59336ad880ea504aac64f76b871d790294ded37a0dc9401ae0c172374a9cdadfc03a00cab7ba6ea2da07a6a4f488a7a14fbd4064fbaa4e504619b1aca199addc37a4c66b5fad79319adcc1ba9ed53570dc93556edca2205c9bb59b2ca462008b224f85f632bd9f616fbc3664e0537727089ce4d4a3ea4dd5b9f9b29bee17b86026e76b5b4be83664c16a77733ab5aa9d9e1dad6dcce1849e1d2e6cb9a4dc8bb22e9ab594f5c7fe4f5a5564f74b9b2e58b99adbcf128326b6b1b3858a1fd53670dc933d2e6cb9a2e39365ad9c3724e06b630afa6ddad7c3764c163eb289a3e9ad6c7fe501a5564fe53671ff802600f803a00c9366955937dad5c36650153f7400a3d94d8d3624fd6b533d2ab114d8c3724d86b4f2c88a898f6cbde0c0a3d9ac4cb22ac466cb6fba6ca17a85fe72f69f711aa9f59d5cf8e2f782d69d56b4b2dc8b662bb6593356a591ad1cbba843677b36da779ad0cc6a30b6b3f3e38f9e4286957214880e47751cf31ea95525ac85220388c221f91ce25a6b3b195a795868c28a8686b373c4a429accd2965fb6b2f0e18c924936b2b3ba85d9ac9cbbe86f63f395188528fc496f25b960d819e272578496f25b878a1e495eaa7b95e125be06657fa0c257aa2725789ff237d92ee47b837a536a9ba06181be57d89ce25c896e2a68b462cda9c9874c9ce37caa31819eb2658295fe58091baacaa0f2) (ReplayFast.packedGroup 6 0x691916a68e826e9529a31120c476192848204590ea65a9a4667e843645a95ae11a9a3943ac476192977e43a87e668850eb290831e57e804a045976e44d90d605588e28d487e63c6da262969a0911dc11611d98d265285ab01285a911dc482177804e11d90fa0e28f1a0e5447704591265db998213c8475120c01204585de1fb848263998de64098e218e976e46598d1120c0121fb90ea04585de1208c924a786426a69a2647299514a7c11669099fa64a91cb5db91974718389324c64a18e9a45120c0121fb90ea11c8a4a2918a42324848218e9a3a3288462319826e9a58c2e68ca35236a9fa9120c0121fb8c92012811617785aa0458a4a2919a226529a8a0e28ca243e91261208d3e3518c2e3169a91324c04a43a8116177916a18e91966888c92652519730d976e44b910249683a644c992145acc3669099fa5dbaade44c50eb045847217799ee674976e44b910249699ca0e2991a19599f245a99e63228c3643a516b19599f23288462319826e9a599da1329fa944ccc8a43ac44e3eca00d004c4722dd8b7216680121d487493c6c42a6584deb31483a20e94c930e283a30e89109153ccae15384212ffda5a6958cae2feca4a291a3c52fdc45e98a4bef10d86820f9cc920f948f3352976e39d8c8a44e919638245ab16a976d16ccea641e9042425401300498e2045804a23c823a012811617785b22fe848216ac3a244d401304585de0048bee43285aa01292a116ac5de04580122fb90fa0e28a4a29198e6634865616a916e44ca60a120847663f8d3e13c8c72635867f32b8c2d16ad9063b385de0458bee43e838a6348ace2ada01a16a867e635867a63a9f36abb854e62b84620ea84fa3f886d65eb4bef449916212084769018bfa13c85aa16c867a08e98ae7cd98d5004c01204585de6409a4208e8bee652838a43e912645884822fe85b12fbc04a04586566a693d623cd1720e8d0d64a8438b01384420e5401765a99861959909004c1165db912e45a910244e8d4a11c85de00598e60e298fa1138c8a96698d2195990630d8ece004438b1668a42022990619b826e95298ed022ca4a2908de9005c1165db912e496916a440859a0e285de2928a42012823a4f585a616c867a1a086ce1b58bee2ff8bf60e88016022a00e23c993e64a866e37acc5e40fa61523cc8f268e86566a348f323c84620ea83b665aaada66148f356b99fe0ef996aace9985194c7e665a454b1f998e509bcc4e6628116177806a11a826e194998e1528a5a23c8dea23888ea0b99a4268d976e22c8ebe9fba05244b8faa709929e4068f190b9ca5a014998a0458a420c7976a472805a21c995ea7890d243290ea449976e0b99a21657d5ca07e857203f995a589576b04590da4a84deb014811680291b64729126436976e055831e69048f32968052667831e23caa8280248f335c8cbe29088ea23c99ae22c8ebe5a196d29be96cd152c652663826e11a8c4e1fe998a045838a37a88ea15299c263699ae352864622c99928148ece3219fea120454b11a998a045838a5da8d4a5db912e15298e668d864622c99d28148ece3219241152c46a01a854a191977f1f998e1152d98a04581462dd8b6e2918a4e2b38ad25df8ca2026a62a99280421ad854a050577f5db912e44e8d4a0e2977e3b387e6672577f490ab2e321997622ca0515dad98e2dd8b72986990137ac652663846a01a8c4e6628dea5da576f13fa5cd5dac052045990263684fe352848644b913646f90d6204814e21c81fa07f80fe02498ad37ac26e8c1465309ba66605184e109bc46a999880a0518b6e2908b52194863a132895637a826e67299ea637995e66488f629684365df426f2b38ad237a86ba0518b522028b6e255846a09b8a5a63898da63f88f663584361a0976937ac46a3198ace2b48ca298aa64a9a5854e1ad426f0518b522028b6e255846a014998a0458a425db977e09b98da63f856e1628de95dbc46a2908ace2b488ea23d99be69e9a1e22ca32e1ae997e10d86825db632f11a8c662928a46328a62a30b8d2e385a69509bcc4e290977e80291b609b91266659a1e15ba6418c5c8e28d463072dd8b7298662fb323a9d9866c06e8bc617f21c8105814cc5a3af8d2d663cc96814598b662998d85cca5a23d97bd814ca4a2918c5a8f060173538e51662c7f26625f6301ca5dd733d046733464f2908a4e019864e0a85f072dc8b761d242e70b9830e296827120fcb6e2908b5220f5e87407960920fe37620f5e430188a46293811ea0f5e1f2ada7ad74bc3c21995cdb2be8a5d733cc6aa7057671bd976570acc063028e4d480cafa1d69201703c8ee69a5bb349987026e75b2b2bea17d263cbd62b2898e2e159436c89c2a6ca52674999bb26509ba21869c0d6fbdbee7879ccd70ec2c61ae5c2b2399b1d6fbea72a9d5bb3499994218286126ec59174308d8d543cf8e3e187c91cbc72e9ae54b3428909e3f59049525cf9681442970928295507d41e15e85925fc541f522857e52f5413)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c38a004998a0e884ae1c4865695f847e2b38ad21ae801266287061f6996e63098ea69799d60e18112023804a806868208e91724e690bd11fcace2b4847d0e8c38a004998a3598a4a29183a232b8c2e0ee8c7a856a44d0e8c38a004998a3598a4a291854a30b83ba0f08c660e895ad152c65232583a2321838a004998a359854e95f95ae152804a1f998be13d811207fa9da3a99116a5490ce818454f004998a2918a4e12d83be125804202487e613dd8be68e84f668f450362b98fa13d98fd0e8c43611399790e2c0126628d6605183a2153867613a82e62fe8c8632b846e4cf8662004998a17785b61c785020e2992a634990a64b831e1a195b9140d0fa444865214087e668b45031409e39153c76a0e844f707f8e8295e448363f88f663b43a3004998a3598ace2b484761c4866e0e8847f7ee87061ad4477004998a359866219d85b67ee83a309782e72928a468f340131fc8011097c46e4cf95ad055c44e899a5a5004c25e004815611c83a263882e601284750b9c48205199fa648831e0b98a4a29183aa0f084e23538eaa6638c2e5749a1632b843a658447700483a212098e2097815611c81462928a46398847613583c21388d4e66399fa30b9a161f4831e32b9a02658936210e98ba810847e432448318e992111dce6200483a2638825e0558a4267e99221f4831e1929a0257e93623c698ba8d49fbe07f8a1e50a43a309781560e884826388e62013811617799fa1f4831e680936262e81fe81093f24349a1e440a8ce11d4483013801204585de12043a3013801204585de0e8848319098e237a9a250e8c392097815611c81461358eb658099fa0c798e10b9ceb6580425f004815611c81461778b6e2d4825e18e86420b9895213785b20e88552120854e68384f668745532d481462db8952651993623b84f73a18eae5f044830e290fa44291264358116290aa1669e821a053a54a16a43a30e89a8664f9a1669d8d4623b8e861109fa50e8cab62b38fe211c81461378b522db89520458a4a2918552113848256b8c8211b8cae1c08c2e34f8c92a3390fa449848613b84f60e89a563a285aa7e94c931f6992d16cc04e01298d1154c54e9489a1e6488d461119fa5120cab62b38fe211c81462dd8b6e2918a42293844e56b846e8b98702026806e03b804205085520e8821a52087da3ec85b10e8da826938fb213d97ad0b9c012097864218e815604585de2b38ab66638fe20e8804a12082e669d44836638116290821a120993e685838a44290d605388e223aa19a699448312084462ffc44e64844833a2821a1209922a3390fe455859613d8702680448312087da16c8fb22ffa9de1c0992d2ffce8a0868116290910a44390fe435921a455814e3388cda16588e223a887232384faa1698c66929c0265c45b31c09a5d120cc3e30d99510e8d8e21f685b263a425f05581160518b6e2928a462d4825e63c821a0e88d4e66398fa3a28482238894a31b8c2e3218cae63584f210e85967fd915a000a5b9120c15609783a263c84720518a4212088ea86698ed120d8f266398fa3a28a422b28ab612084d60eaa35263898ee22e844e21d9779120cea65f043a363c98e60518b5211c8b6e13898fe25488ee0c595f1097c15604584720518b6e2d4804a09784e225483a20c79a3668f821a35188ee3a1814e5f090da3ab90c268e8c3236143a32d481462db825e254847213895f20e89a3623b9a3d0e8c1462d4847209784e22db895257c83a212045ab23a9c0d120ca4212088ea23b9a6a9529a85120ca4269d9a7a23da54a69843a31f481462d4847209784e22db895257c80120e88482153da1e23b9a0d120ccbe004815637b844e19d95ae11b809a1208bfe23b9a4d120c69e15343a332f95f229095fa2b28ace2ad864a8d48fe222e8f1a58195ee3ec880e69c425f004815604585de2b38ab6663825e68d9a760c783a21929a0e3f89a821138fb258183aa57543a301282e764d83a2a33425f0048156663814611c8a4208682e60c79a3a3a28482135992a99b8ea609780e651f44836639a3a3538a4a2918c723248c2e67e8c363ec8c8632b844e336996a48684f245742e7086998e353804a04585de2928a4605290d2440925a0b99a3a3a2a8ce64a8c723248c2e67e8c363ec8c864c942e705182e611d8e8a3a9960111dd98e11d42e76638d4e11c8a4a29184d60ea83c230b8cae0b984771f99a150b9ce8a0b9843a11399610b9cea6574426f254a661004c012637826e1fb99d109bc04a045847209b991a0e885de0e299c909bca422b38ab619599ca67c82e6676826e2968fe2679844e3ec97960ea97d10b9c04a290a3527ef88e20b9814e434925a21c8a42952889e67999de1138fb23a28ce10b9c21a22799dd055c0120458476055863a0b94157004811605582e767b85aa637415711d811611c85de290864a12083aa0ef90ea45a98e26889a26012831e5db9136435815623882e68d49a0945ac4761f990eb192811611c8a42) (ReplayFast.packedGroup 6 0x7ef91be2559a3241587fa23d8a5621d923a5e18ed64229782ab587da4b743ef1f99a410eec48200383ee0ea8b722b38ad22d483ba582904a192845e1ae43bb120800e0ee8faa2928a424068f5a85644830ed80126628a46293854e0fb838a015819a120845e68898ba6879a166588e6e32281fe7f744830ed83ba0e2819a004998a2928a462938aca2b38482030845e0108cba791448300383ee0ea838a015845e194850213d831e1b8a8c90fbc3aa0ee8faa0e2819a004998a2928a422b28ace0fb8cba8c9a592120903a3d644832dd800e0e2819a004998a2dc8ace2b4866a1c790820d180161f998e2680831e152401768e99fa3ec9a45003c38a06680126628aca2b38656005800e0e983ee12086390e9c3a66a1463b12ba505003c0162ad838a1958ace3f8801266284ae0158a420039faa5e5a50616ad8fe6a58a5a69a400f0058656004998a1c4838a06685de16a9a866a499ea6a59a1e3b38c3644c92524449162003845e65f45ab0e28ace004998a0668aca154c3ee120c45e32e43a76a58fb268740170e2801266284ae06681462db8a422d48d72005a3527ef8952ab08212501401735c8ab60e286562b38fe2004998a1c484ae1d4805606681462db8b52255848200588f62fb9a6e69999da69c9a0a3508c8a30c838e3b38fb24e79211005d5ae2ad8ace3f8839229097be5f18f1a0e99a9a6a399f239b8d4230c8d864989112117868600543a73ec83a5120c1462d48b6e2558ab62b38fe263e848264198e23ec97c50e2c012662838a12ba6650e2c1460e28476015819a154863a190848216a831e1f48bee69a846a1a04bef23d8e6e69b47d357483aa580464306680560e28552190863b0518b522db84762559a3e6909a3239b88f611a9785154c1462d4838a2db8476255805618e9a3e6399a3223d830e15446871428bed18ec46a051838a11d8056190848216a831e18e868329095ca23d880e69e88b256f46430518b520e28b6e11d89560158316154463b3b19a61154d5c20ea95f10e2c0126ab9989015c01266284260e2805612da505015c05610a843664845373168eba377438b015842a10d9922015843a10d819a004998a0518b6e2918a4e2d4838a6389a226879a16012831e142806a99984762559a0a31188f60b9961e49c848e4358042810809262e438b015843a10d801266299fa12ba66668540570e281462db8a422d48536015a3527ef853b2278951015c05614d997e0e28392635804a066998265c8c4623d82e649a927246f90d680280160c7821205645370e28056635842606680126628a422b28ace12d83ee7ea8cba65c8eba4f6876e40e996a99699850e2c056642844265842e739b8d4223d8d85015c426066801266285de29082e6012838a14d855214e8ca208e863a110a54a6878056190910a6339a6e435811207f88f60534643290a54a1778c4a0158e6e350910a44390d64308d8623d93ee631463b328823a109853a290994a62c863a49c994639b8d42190867f9529931190c6423118d8508eca4a291823918ec1fe044804a435863a64c814e190c8e223a88f664d99463af8d5a12fa07d18eca4295245530e2855114dc38a14d8ca2154c5522ff993d154c4421119a1514dc42614da645152d5ea583879e55e45370e285b6198438b0b98426004998a0518b6e2908b520e283ee1528bf6026855214d841e123aa267ea8c7a255863a68f9a4685c9a3118ecace2b485af1c486b5152c012662838a0b984261528c7a16b454b0fb854a16bea26154ca46293806a971454b2d48b721d4904a0c781462db8a4231f83c225595fa58295f2a008a5a4079a6911fda864079a8d11dcb6e2908b528d49fbe22689510fbca4a2918d5a31c8c2d0e9ca5a699438b10980126628c0601a83ce2918a4e026849601042e70b98ca263e844e63842e7177801266282e62918a4e01a8bf6026849e01042e71098a4a2918a4216c98d211198fa14e8ca295298ae63b811207f8c560e9910a435814e120823b35697c9066c19a0e298e1066c38a004998a066a57e1da87ee67e419b0fb87520c7819a0b9823a051847e13a847511fd98e19d8bfa32b990a11199790b9c23a16c838a17798ba81090d2440a59a648419b0e2823a16c80126628d660b9842a177839644290d643e90de06698b90b9c14662ca04243490b60b9993e10ea2f90b9c7522dc8b5266382e613a904a6519e86654419b04481fe141808e810834a06643ef0fb838a1da99f90fbc38a004998a0fb99fa658871211f43ef08e838a004998a0f699fa1c483a3097808a19b423b004998a35983a20e285de6389a161529a0215499fa12b8712195a57e11f99ca68998ba658823a1a2843a8be83ee16b45530e2854a1f49a01152c0126628d660e8838a68598e22928a4629385421c199fa0c7854a0ea83c20ef8c2e32b996210e95b214198ba153c132a0f454b1c185423598a4a291a57e57898ba1c7850619a996231e867d0e8ca4a2918c963198c2d)) (q (ReplayFast.packedGroup 6 0x52ec92613a54831da848a2fc43670d9837253d547f37ca569506c7b640383022b98ae22b2aa3a0d0540f8298b410f3cf8e2cb82c640085b61db8f3e42486ba19a86663f88ca20a08c668969cde0f38da6126904a2d7a68d263c0aa2b28b86263973d501c4d656b4e1f387a2054fbc076a7c53974fb93954e6c1be4558a164e693f70188235497e63e80c925d23bc8ee65053f36fd9ca617f9e214fbd5121ba86e654753db06f8a16268925e4e7cb7ea6b539b06f804292ca70a9235397544976654e53633dea0a94d0d07e3e9ceda3e9496330389614c9dd721459b5d4a8d0021d2515720191554a7c802201899a00952732149721496d62a56681965ae5247170a01d48ccb9e6ca419f352819d455c8024558025472ce2e0099419465cc7a0f48462a4fa48a53392a652586b945cd19645c9bc1465e7d645cd17218385ea76151736f185e26ef516b1419cf5457ca42aa95157285899d1aac6aa1a78eee97c51370bca5de9b4513300b801a0a851178db9f7143ac07201d9b9d0f5cb220f5412301893960484be32c28be1437c8c695443d72eea2920f5ab453a8cd4e3a8a06d34ce42e34c50db43690de6f085fe76050df18585e66ef50db719a5626e550d3007a4f9433c5ee64650bf01982910fbd0be0fb9be542fc5e617a9ba5415de321809ecd411cc068ae4fb738f8f9aa614de337886ad3ece146a1785b6378ccae3784faf3e782d61af8f5bab493760d04f1f824a6293c6cc1a8094ed74008ed32efa92937acb0a8e64de3105841a3e7a9a5377d0021dba301376cbb62c7a10d361ca1e3748959349c78aa724c93403874d1f6d0ba1ae436f0db83761f64c370c995992ffc29a0a5866519fc67e52e8bfd30cd56a0d896e12ffc6f61b395412fec3720df94292fdcdc62554bef2fb8bf676785e67204bf718685ee7184bef76f9c661809d812c0c6e6295c56e1fd4a470b587ba8dc48132b39f6684c47db0db837a0d494651f4c7b650346e3192a7951a2cc4601488111a0c13207a467f19f94ba547467f1b494ba5dd466f53e89e653f465753f94de37e94f1194d6a60de94ed190d8520dc96a918ecbda2f5873d16ccf1e3bb45a72ef8951154cc627e38aee349854f2c78845152c5ca3bb45372eda1bd144cb1e2bb450f2eda275142d56290c8af62c09569140c01a8c744f737084ab05c8951120c3fe1af447f007a2ed0fdc0e66b143f33188c5e84343ef1859c8d0f9c02203f43bb0d795810e8c3de15b9cfd0e5c3720d297190e3d5820dc97190b9c34a0dc974509bc82e566423b7fba10d066c07ea7c414f73f852a775410f0dc834a5d2408b1b99c09015e2368b040171e8a0d9004c7ae8dc400f0e38012662870606680160e385de015800e16c823a0e5910e48690fa458801266287121da810e2b38b7242085de2dd8ad219b83a2022a0220d1814e5ee970a1e29711053da5663a9a5a69499d66808c4a322a00e1b585a5043cace2b486b5005c38e177805600385b208e839643f915643e911206680126628b722b38ab6356904212f95ae1c190821c4801604ca59212a84ee04390960b9a52a376410f3988ec2165821a6939a7e65d99de1a2826d005c012662838e12f871200385b2177805608e839644290d61c195ae4108d5a43f91560668a4a291810e12a856a0fd8015043c10e12783ba0f981fe05388e23788e62165850e1459a590f9cad22dd834663398c2144834a5c143bb81095e26338512630438f003801266287de1c786610e2ca4a290a6150b9d0468b8426f14283e508ec23a1da800e09b423b003823a09bc7ee64a423b015800e066823a6348012662830e56b994a2dc8ace1c1908264b960e144878a57883f257a423b00398d20c3800e08e819a652994639b826e63485b229082e65b4808a6548a5a19f42e76528d4239b808a3b1995264d8c4208688ee7ec815909bd94663481462db8b5213a992a0c796023b1826e64d423b003819a65298d201580126628d5a08e8ca2642850a0b9992a0c7838a0e3848a56c438f634994a356823a0e282e63288a4a291aa46290a6ee40e86750e2cc5a29095ae14d95fa33c8dda580903a39e995264d8a5a24899310b9c23a3168d5a12f95ae33c90423764017ad0866d003c38e005800e0e2805606680126628aca2b387ee15482e50e3c19a015838a0038016004998a56b84b61fb82e72909a3e6909a3aab08d423228c32336925649182e6361a31668c40170ee800e015801266295ae12d801668f81571f99a1d005c0560ee95ae0f0801266284b63ea800e0e28a4a290838e3d6801663e99063ec98e1005cfaa2908a4a3d680160c795ca5768efe11f8156689438f066838aab0801266280560ee95ae12d8b520038b72290901a4128ef219283ee6389a2267e9a16672831e0e395ca57493423b2923a26b95ce3b48b8e90443ef2d48b72003801266280560ee95ae12d904a192901a066838aab081462db8a420fb87e66399a3a6748fae4fd92323ed838e21c926a) (ReplayFast.packedGroup 6 0x61b97a698ea2110f3cbfe0e583160c383ce0dc82be5f887563688f7e1e286c60daa2be52281be03997eaa08a2362d04da37d6a1f10f3c3725ff43970dc8bfe0c59a4e0c3836a0d2a6320e58da20f39ac5371cf8ea9843cf6688b2e0f387ca039971e5c587925c086ce680a7e29474da30daa6320d283960afa0fa2cb806698c839e87ca2be1df8186371857e37d976a52693167fc98c24bb94ae47b91469da853252983de36894715dad76a60b4dc74d2982e52244673e382c61194da369f8f3e2efa3623719f32368a13233e8fe12ffd20e2ff83160c383620dca0c255c952e54d953e54a996a15f9ff21d5a2352ffc316693830e0d8837255c83620dc952e37d857e1e49412294876e0e7953e7fc92ea4bba1364519a8e1faa1fe2ff951a0f7917e14c82aa061a2bd6a3c3620dc952e54f9ff24bd91ae1db87925048a52ada951a87f8bff3cf83aa97b80d22ff5a8b32a9f816a1c36a6a243170c59a868b686356a2d4be4ff982d18dc37218d5a870c595670d883725595a7b89c9411621c3726214397532940a9b9974d0c5da7269e87568b6839669c9a7a8b6a7420dc834a6b187ea1fb831687d938e6909af169eda72294960269ca2da69e9ac60c383720d2971a5c7974e0998f7e1e280e65c0ab6a466919e8398ce62d0905e5cc8dee070a9327e5972a906972169eda728b69ac66939a721dba2da0dc834a0399a796a0c3729a05a7f4008f8217185b169ed71e5c0858a1b39da169dcbbe8455a73504a2724835a6f18ca459699e3b60105a63679895a25488228c357b35ec8661005c2c600554b72bba09252d5a5f077a92d696c36a0dc94c5695c1de5f15a53523803e52657679028aed1f6c2be2cb8f8e5d9a0f6a9780ea293824a1f65a4f0c3909d692e0a62c05a43057a18d1d8c75e2e98f1282f876168dd7e600f982e5f85a23830920d54ac7921e29529687e02e0b185b69d086ba010a62a1258cb6ad28749685e24a28f53a70da94c120dcbbe7cc883625147bf3c49889100c5be3fd82c63e787bea0c8e4682886be4e99f921009f513d6c2c61f099820398f59679cdce96a430f0c399e60b95a0f3cba70167fe8ee9e359e787a99e567bcc06342a9fd065c9c606559eb339a419679c30e30c59833e787c29a451171f18ab292180264454ab31f18ab20779981677d04242959db3e787c25f05987661a1255f0d7c242059d76d9a12a752414f0539b65661c7b6660caea0d0597f1ed83021d34c330dc8c3165ec0626ac817d65dc90e24b8b8565cc4da4fb84e14afc02e0ae92bd65bc4daa0384e1149cc8a149596b54d86c654f430f423830d64bd51a1b3953d485cc1a64b517739180268424e370da94bd0f8c6ce1b197610c3c3e20c38d7b87a9ac535dcd0e42e463f164858a51c43e30dc83e20c3a1ea18dc34a5d043e30dc83e118ccb760cd43e318f830e421996a38d83e1168e7f260043e363f8f862e9a1ea0d2810e5c697164e182660f8971e0b187aaa1780e697986bd0f8cf121e086c61fd9022466919e35f8d7a35d917a45d8ce618c863628faaf629a85a2017a20a0f8921538dd0860c3997238d830e65a996d65ccb2ead8a1ed65bc34a87aa1665c7a1f61da80e676886ce5c0596b18f830e658c0e6a08595f0d2971538dc75e043463f0dc995e0c38a5238d87be828a0f6092aa5e18f87dd38dc34a887971e421810e3e18bda3ed8e365c682661b18f122cb999676f9bc23f580e65c09af6545933d38de21e3e1a986391973238d8dee3ed938e2cba742841a7023f8a10a3439722a55972a36ca18d657c30e162a21e0dc834a652c0e65c0430f0c3941164bcc22394430f0dc920e3e18bda294900e1ed9086849a2720c383027ca833e2b499090c3c36264b953e54b8782559857e1ed932e5f3816e652830e6be594b0d887b60c0833e06f9f2a2b1992e54f952e1e0908655b875e657994a87f595f294829a54d86c66fd594b3e1a1261ed876a1f48bf27019f8aa828c963f8594706fa04564cccce3a6592f1f082d67ca590b2f08991640cdfa9bc58ff1d5875e60758ef841938294a8c2d63ac57e2798e99635cd7e3a458cf391a985365c76e16fa8523659f45630e3aa075804162ece2628581be92a58b33708ec95f4c3de882a64d5f2cf76a6f57c70afaab15e0c48a9d0876a5e057c33fd90a55efc77255057bb1eda4915ebc1de7d543670d9836255748d32348d6d550d5427d1579793784d95e1cb7a2df87415e0c3aa02ea8e54eace0606493a95dfce72773577b0de94f55dac1be00957672f7a6ae60b44672cb8fe211986bd5d1e4868db83415cfc1765c4c3be914570b2d68b7a252570703aa6d5065c1963db4db305888ce0c281a6a584d9b3668db15b4c1769df56ab1dc8ed557ecdc257e9bb605c8706a2c50634188aaa2d18975580c7a257c43cf0f399a29ab55fb6ed9fee4ee55f30b1a0da90755833eda5b2a268dce36aa029558cdaa12484e1550d4ce136553b3e19081547c16288355132b98341))) (q (q (ReplayFast.packedGroup 6 0xa675a53472a0cd13dca2213d59ff12299fd64bc9b28ba4ed73b5992d693e02e01084963245a371cea4621d15a1b2c78a420b18f862f687aaa1786b61af85d268680e652d5a1b3e18bda2c78a42391aaa245da95a42e595f37ea47d63fd176a0c58ef9c0988f45da985622c53e3975887a819f3d620c7ae07795122674bcb2ec8bc961bcb1e3d2aaa9291da560098b1e3e38a45619c592a1a4a470af87a61ad85ce1af8a422f783026958a4603790b9004c302004585f84b9175615e5263f840ab02a89961a0584729092b22ed98437deaa4160cc27a0a1a36d603cf8a84c9f7a8b757fb86f90167dea132a41579f20a8a9125cc9721db979d5fde6a24e6579f3d283022908bde400979e2eea5568009f455f9d3fa1f6955d5f5ce06ac8a5714d9ce064d9aa9d5ecca42a3a9fe15e7cbde2ee8302290a13e95580823ce8b1e69fa3628eb8d52a3aa13230b979b33d8fe15dce6ae4a5571309ea735580d66e5fc83de5e653a726780253b5c6d21bd9771209c8262a44a6b287a98925ac17206888ce1259f5d1d8c832aa88dd91aacafa26c89690c5c02606c430fa869399005c37200582e60058316606830e62396021e48762622875609984ee2e9836a30c93a683094c20af817a60c99620618f7e60998666208e064be92e64bb92f633991ee46b8b025e797d61dc97122028a6a2988ef22a68ed61aa89755c4c0ee6ed98428df9855580c37200597f60b980161eb93a787c8c310c5c3720c540576588026015431700583164e9556b0ea86620a080c2010431700583160b955235ec8665103c49a1258c2e0108fa210353db3d49d2d0c5c0160c5875e62297d650087520c3836255a805642846ab23098550c5c0160b9a0c20c544a737b93d90c5c372005836a53082e630c831660c878a3dfa2da65884a65fd986e61944a70afa0f2500a7428b683025fdaa1201080da5fe979d0c5c0160c3837262340579d083020afa0f2a84a74e5c48041005c01660397e601583160d2952229484a60dc96021aa5523424810d1aad71a5218761129c3725c6914a1d84017603831601597e60d290926688b2e2e998463e382c600585b69ab86ba12994b61aa8ef20dc810e6b1a0f603a97221d7825a2be9a151aac2c63e385b61aea0da0058b2e2dc85b63e38fe23408cea3ab8eba1aaa6961c1849a548585b3819731611d0929d08ba60dc810e6b1914a4e3971e1d7a4fe4b992f683191ae40a8d7203997021b387f615ba1f65c5876a690a47960dc9da878581f3708a224ee9bb63b28d167ef580f0d2830e015980d16bc70616b44a70b18f8e16d86ba9d08b2e34680da0fe83fe83e8fe280b804263b865a3d184a67df580f0dc974d602cf8a3e0a7795f9c05648354871e487965c5514b1e287965c740570c5909201543e30f897721b99801450c7921e297e5431d1ca201a3de00950631e4878a52145a3600980e5f8980a3df8e06168914a4509146431a1364bb90621a6580b60397e238185a214c57a30af8bde8ea98c269b80410a5cb522db8955015e0c20a582be0c38ba6015836a0dc9a5a8b6a1f28af9316526948a532875e3fa877e061a4fe69492e64bda74283e8ce683191ae09682824f980926308d7292694ae5e8949e03c94725fec6ce29557a32be88526018a628b594a6202a97547ecf7e4be43a3161857a5d640570c082960c380e68b6a1f2658aa12104877e00983a25e88372621980a015981e61a97fa0998e0647e80ea611405763f80e61d89a365d8856e015580b5e9983a5ff86ce0f7aaf15e8c3726179886616876260243a30a5a1f21df80e60c0aa128b6841265883160c3837262195fa63f877a950995e01587625e898360e897f9015d76260798021b38055657d7a660e83a25ff5887009982d605d83a5e983de5ff42970c590920a553ff416a57238dcdee4f695590a5c2960d88372368e0c254f4bff1e48e064beaa4a95c43cf0dc95710a5c2960c383620dc957255b803e54d42970c38ba6294a0de69e8362504837254b957254f956e1e4875e2f2a4fe3bc92f646b83ce1fd829664b43cf0dc94120d8856e546829787f876a0eaa6a619d80d20a543971d796090c5c3720f3830e0c583962ff86364ff8a5236887da38d4da359b8da2605995e621596306fa9b9507d962507595f1b18f7e0af87561e4836a8af94be03981bea0898621fd986f82992f9368da8618d4bff0e595650f3c3960c583725fc43970c5830e2ff83960f38da26a083722cb8a520d29ac65c68756609971e3e382c6a97a0f603980ea293824a5c097221ae86e6333a62268694b5609c79215f9825368c3ce0c5837265747db0af8bde9b987da0bea4210f3c3962ff83ce3688372830879215f976a0daaa0e5268756609dff21b1a2355dacdf61e4857e039a9ba06181be5da875661b97726098b0246691ea8398b42a92905961bc79215f9ff20f8a2355dacdf660085a28779ff1368c3ce2ff83160c38372830857e0af983a0daa2be53281be039873e) (ReplayFast.packedGroup 6 0x3c90b92e9c6d62e953db1dfa1f12e9e246a0a42672e98266aa153cf15fa9be1e4a2354d0c57ea6f8df6a1352cb90087454a7d29e92b43e30f8a2214acd016a2a52732f69419431cca64d04faf1f08fad2fdcbbe2fd4d8705c8d85309cc26005505b2bfa2690f8c8020f840ab15180a93b5d00e65f468b23d8689387d01298d45b33e085b10e2cc5e0e24e1330fa9dd043cfaa0434e0f3868e0e389802630b4db3306aa55368cc06a024d972b7a14925ecbd625e412b04aa889335d23e8fb4c330b08aed30ac2be8684c13645910d004e2ca0044bcb381ab224be4b43170a2a52a8d00e1ec8c928218741174c27aa4d40170dc836a005433f0b187ba5d142e78a9a6e5005c10e530810e0b985d2005810e0cf9875262ce1212688d1260cbd63e8a90525aca0e4f38a8630b48132608aed1d8e4a293684dd18dc8c264b45bf1db85b64f68a1616f840e8dea68e92b8e1e2d78e1236545d30438c310f8cc1230a90c50cfd4020adc2be8e342572908b224f88f9e0b1a262067c866262410f043834a0dc80160cf83e25cd83720d29a525c68756423974e4e39ac6424974a3fa819e5c59486095971e83d80e6033827a5c08b02466a0e6416a57237b8cd65cc42571d5828e652419f0dc834a4e390925d29ac6067971e3e39a6e174419f0dc834a694971a423974e1e286c619e9ac60da8bb293f8bca4b992ea4bb91e283191d284d91ee4f98d72039a1f6122819e38b81c2158a64a94d419f4e39a523bc86363df8b2e5cc819e09e83060958a92a5780ea166880a5ca97221a58aa221f419f5cc938e6948ef218d80ce122867a5c68a422cb81b203a97221d883da1a3a9d216686020ad819e02da7bd067cb4e2d98b6a843874e2029fee57eaaee13798b6644972a653814606788fd1d8c48a156856257e8dee8df972918dcb2e2ba82ba0b0a74ea259fee2a4828669b83d10f8c3720da83620f8a2da0dc836a1d8948a18d88124249a59204e0c252682be8af9a5252387564c58bde2cb8fea2f2828e3bc947234680f283e8fe20368092527827a3e28f826309a9252b980652947638b68b2e2908bde03982be83c97729f880ce6948302658aa120098042a6ea1f2033827a8a982261c787020f29aaa50146370dc836a18d908e53246378b69a5229082be2f78b2e039a0f25dca7e20af80ce83c83720c0a1ea87caa125ff940a60897a6605804215b875609e9a9a8a943e34fe94465f9982e039982a604978e1d5a2225fb908e61f828e42498790a3c7820a3433f04383720d880165579a720cf83620dc920e36883720d8920e54b908e55c8bb21d78fea1e494124ff92e6831a09e3bc93e635c92f646b932e19e83e218d8d1a3b2a1fe1d89556204955a5f5882b03b954d204c1be8af93f692c47630c08b1e2908bde4ac8bb6846a122376817225a881202082368b2a88d18dced629595190f8ca222898a16555954e60195590cfd09255b410f005810d0a3da4a93f410f0d283720da83620a3833e0f883720d28b2e6b18762039970218d82c6694971a4e392961d59a1a5d3882a5c594862c0919a8398af204387fe87d482b3e38db24278f3a615a5551d8c3720d29a520f8971a1d59ac618d971e1d8974e4528f7e60997164b29702ada919a839a4fe4178b420438dee5cc8f3a84fa5562ee81c27e5a9320a1a3ae7d1877287d47630f886360dc834a4b297021629a522f6971a5c786c62908b2e1d897169f8a2291d8d2ca0dc834a0f890865d28f862f6938e6b186362908b2ea6187b23ed9af61d8882a2bba1f69aa91df03a9fe520ac2ba0b081b2010849e156476339197324e3aaa237b8b2e0a187622a4972a202882a49c91dd4b2c3f60f8e0c24b29a520dc987269482be03983e283c80ce2f78a422cb830289ca1f2658a9baa84941e9f8914206185a21d596025da940e3df9f59580d04e1cf80265fc96026188042381827a9cd870274e540f45099625da87f650397e961cc3720da949a52f948e1d598268b694894b2c2be0dc836a87a940a8e394c90cfd8725cd93fa51197e660b982a604875687a987e609a2725fb428f0dc8362483955e83095660dc836254f828e55c92ca0cf95354b2d20e0dc83621d5982669e952d0cfc28e4838972427428f0d8837254f8b1e290920e2f794120a38ed6546a27254ba7e20f787821ed9d210a3c3620dc953e2c7932e504920e559833e54b857e1e0828e65a87b6769428f0d8837248394124cb8b1e0cf952e15f8f863d2a52a4218fe281a956e32f954e0a3955635f89de3a792869c0a12647a8dee38ca37e556428f0dc83624cb920e504aab60a387b65f3433f06e87c60cf8b5e4b25a9b1c09cfd6a5c2da0fe86b96a4e02e6115a8f1dc848a65b47ff2c78bba3ce8f8e3f883f295587fe84f93b61dc96aa7d1a0e233d9f2d6a1c7763ff8ed1694cb2e3d2828aac3ab521f89855174c7a20b186b617380ce06c85d1128c4a268d45d31af86b610185d26945a8335ba9a22d5a1128475a6f2c78f42)) (q (ReplayFast.packedGroup 6 0x3dda3e685ea64d128d7165c797020f79d0298fa63a497985a77943cf0159702005971e1b5825641387ca5c594863dd83665c682669479a0668083ce5cd440346082570d282561d5875e0da80560d9974e519974a5c6a09a85980e6005974e1d7974a1d5971a5c3908a5d097362bf971e68387520439702162a64e33292ba4a484023eda242122a4be2ff9541100d7020058afe5d3875e5d2908a5d0971e99392ba4488cca16286d65c583de11642570d282550fccdbe6a38319095c36612887760da8056005810e4e3974e5198ff6095a8a28a697425c08cca1be83f25cda1925c684025c343f38a697021be8ff6a289742332858aa0c8e3e20a42572a883660b1a19601597165c080161be8366043971a4229742332a1925cd82c62c88f9e2f68a4252d93e22ee8cca1eaa85e1b08caa0fc80ce0958e527e2935675b9eda1469d35128c34a1dd836a01583665d3946614284a2168938e5e0970d168c0565c080160d98776128974e0da9466142971e1b5938e04387b23ed908a1688cca2e94bff4e38d727cc8e9e5ca89de26e97229c397312e9c76e9d09e7e34a8d368208c6603186760a08ddd128c776015974e0da9466142971a005971e1b58f7a3fd938e0d987b23ed82665cd8b222ee84a2ad1a11e020970eae0848a1dc80eaa0d44a33d38f2a40f84a230b482b2c88bba0fc9db1142c0565c5882a15f850920ac82a2a8c0e60d9482b015971e5c597021e080161b587f646691a245e923e5f485091ddc82a1dd834a0d98056859974d1ddc34a015974e1dd882a043a72e00580565c786d63de8aea00580565d28bb20d9810e1f8a1a209697364c7a3351ddc82a1dd8aa285983652a8c36a2a8834a01583665198ba65c54aa30d280565c797160d980560da9466652836601580161b587821fd91a2295d23e8da898d20ac36a1dd834a005810e4038a5686c882a01583664e3971a519971e3de82669cb97362b08aea3e482f67c98aa20c29295295c34a29580560d994665c58ba6015a1f600580565c6974a3c086ee4e38f9e2f68366043a862a178bfe3d89dbd2ffc2c62908b221748aee477a8dd295c0560d980160d2971a519974a5c5971e2958ba715b9949295c7823c08ba62c4898f03a97211ddc0569a045a35d3850b42297410f3cb229f840570dc80550e5cbbe36ea3f6a44a9228e090490c6c77236f9f45015c3668b680550c4cfee48e40571428366830805508fc02606f91564f240570f3836a0af83029d080564d297aa522876a83ca9baa848312010a74e5d6a63a0a083be6aa40570f3a7420c082be08fa0f2658aa1200980560c4c0da0104057a6e8186450836a005805639595ae2ff83964668a55015c23e0f3904e043876a4608056428423f0f3a7420da82be005947a4c5949a1b5823e8af80da03ca1a2630949e60f944652b8c2690e94c6331877652f423f005836a52686d60f3947a1da93124c3a74245085de3dd82be0e894720f7a2be061a63a88f875e0c68312531a09a5118afe8cd8ef63c1823ea6f85a252f423f0f78f764ba92ee48fa136451a21a08f8532330916e37f8c01168d47a5318dbe39893124c5930e3dd82beaa592fa37f8e0252b9242630926a0a08d826ee43cf830836a0058f760af882a0f3934a5f8948a099a0f2acc43cf0da83ce16880e651e45a30f3836a460801620a8f760af810e38d857e16882667caa2be03981861dc90020c0904e0af8bde52f944636f8a422c88bba2e1898e7d188be2bb8f2a93c90c63b289ae25e94ae381a2f64be4e370da91820f3801620a8e361d585a3039948d0f3c36a460801620a8f760af8e561dca2be06185a20f3856e4fa97624e49296099978d168d1821dc801620a9142471875652399621684bff47aa0e62ffa2c661a9962531532f09d85ba8a947771dda7420eaa442125956a1c7a1f1142c50a8b68365471e866768450b14283653f0e3ae13a450b0da83720afa1ea8afa0c25f7940a53281ae068850a9d0876a9d380420a080da0ef97a698e9aa9142c37287a836a53282be8afa0c206b940a1424e371dc9da10fcc3f234a482b1bb86d6600450b005983a1b5a40e0afa0f2608826661f8b22033a1b682d43a30e8948a0f3c57a15b94710d9e1fe04383ce0d98e6241390a10d9c0160f3810e0dc94124839566830932e89c830254aa25654b91c6400877236f8e364ba923e84d8366870850a8f28ef220a83aa91084ea05a97ce1c7a6a520ad52e54f951a0f7856e45f9cfa0aaa63a0cd4367005a2563dd95361d58266768836615b8bba5469f463bc8fc22c4882938dcf76aa592fa38d51c70f39183413810e42643cf47180160f394021dc8372504920e830924a85aa25654fa2721ed87d22fc8dee0aa8f7a54ba492166847215f8782061869614b914646054034718e6204390a5471c372504920e559a2724cb95720c0a0c21ed97ce403924a7a28eae034806a4cf9519121d1c61214a571be8a554ffc6fa15ba2368b153fb9939f9aada53e7) (ReplayFast.packedGroup 4 0x43914a5c784020da875e5d2970e6b190a29d08dbea73815e4e3a18d0dac0160c480560d9850a0da946682697362bf93fa5d0938e5c3876e9d0848a36f9a42138450b005805609583665d2a4fe6b18a564ba4403015971e09580165c086fa0c48f76413810e5c682665cd84025d284a32ee970e0fc90a1100c7560058bb23c0a0c90f3c3ce0d943130d983120f3c0560fd4313015825652197165c083ce5d280161be83660c48f76100971a82697362bf84a29fe9741128d74a82697362bf86fa3dd9ac612892ea48f8fc6334898d128d70e5d2a74240082c65c5938e3dd904e4be973203385bd100c05609594865c583ce5d280161be83660c482c64e38f761d582662c093ce5cd919a46897422908b224eda0e648f92fa4ef97325c8898225a43cf005875e4ff4313095904e01587ca0c484021db87dd0c4c256015971e0f3840200586d63dd971a1d582665cd970e2ee90025c797165c698265d0901a1b5904e1f294864e3938a4e1877236f831a36b9ede7708ef23ca857a68d94661268c2e33c9eda0c492ea48fa3ca2c480ee5c843138358312aa543cf01582560d984020f3a09a00594865c5971e5c097362bf850a5d0856e41387ca0da84a2519450b))))) (q (ReplayFast.packedGroup 3 0xa71a7cd16fca7e35445a398b94b5146cfa24e8450b092a4f5128c6061878695120c172a3540330c8803104aca4204a44031c287161ad43cf7de92c90dcd2ea84d917d0dae31206b81010d9c242930436315da9e50d2d1d6905431338189be064a721088c18608840170d88015099cfa2120410f3de82ae04342570ec99ed043c7821a540170dc8015015cf7a1b58fc5005c34a0f38312015938e00582560d997021be836a04382665cd8c265d2a0fe6b14267043836a5498365043c01601597021be83120958f76413810e5c682665cd84a2460436b01597020c482564138366) (ReplayFast.packedGroup 0 0x1d5d45a37d942d1b0d6e6a2096a5181c292)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,10505161318092839),(3,14524141822477),(4,6837815472624772),(5,29),(9,105667),(12,61983),(15,8744173071925),(21,25854790905911),(22,22280832846357),(34,12936052760617),(42,16450709168271),(62,10464723011657),(65,26887663760),(66,8670227179323015),(67,5588724702647967257),(70,20493046666767),(72,11841130012813),(74,2309849961116707397773),(83,4294052933717221423),(85,16246144793137),(94,8949980403936398),(96,27425327757),(101,11759356200902175),(102,16035841395349),(103,1206540810620901982548612),(108,6837813727534724),(115,7296520127323780),(123,14179607584911),(124,8742248285573317),(136,9579986843345420),(142,4403268670215770277),(143,17480965242513),(149,8495194906909353),(151,31183686820),(153,15899748553366),(154,4973807084423358980),(155,10874486308892),(163,2292230787779812905),(165,16246170290316),(166,28501422229),(169,8918235369273498),(173,14663328543377),(179,12599998100115),(185,6838021632895121),(195,4348764152375090314),(196,2291985805800398353),(197,7260026192600708),(198,17418840029357),(201,38072863),(205,21381065870),(206,7613181492802198),(207,6838367379337860),(208,25543126158),(209,13078081645710),(210,2183829045460095505),(216,2787497856710645404174),(217,2254473559150470180501),(218,1116400651341037178004111),(219,41496720),(220,6903986900071895574),(224,39209685029),(226,33887212243),(227,24200636446),(229,2338025220769046174396),(230,20080730591269),(231,34005150367),(232,11979775328305),(233,8601235780072044),(238,12390737668124),(242,3393051811661551748),(243,2236207379970002082458),(245,8916307591383705),(248,16584923755153),(249,13766482534534),(250,10351220965264902),(251,3429009824908079669),(252,4566137399062387368),(253,44383385),(256,16930406479510),(259,586198588888659606420137092),(268,8177090298945577),(276,5334236069669655076),(281,8777701751872665),(285,8319551822711436),(286,40024693803),(287,24199113355),(288,16588953952910),(289,20149045843466),(296,2861375151288637205525),(297,16589218718319),(298,4259152931316128401),(317,8494579525966481),(320,24199113351),(322,14592735259277),(323,8318177033165452),(324,4494255868762229910),(326,15899748556438),(327,3392699689545523247),(329,2165640512876349956),(333,8810758510844570),(334,4259152724754795148),(338,8813030826404499),(339,8776605868591748),(340,595927024403107901471009924),(360,1163698192303228418337833),(361,8917891906114700),(362,4403831274281687125),(363,16930406487702),(364,17419647444658),(367,2264003845087975519381),(372,28636426899),(385,4510297601528113796),(396,28361698446),(397,22962928652814),(398,32275021486),(399,11564229115953),(400,32265789516),(403,32938747541),(404,27420301340),(405,4330715600545134616),(411,8454705553618968),(415,17066901975097),(416,7259960828305030),(417,10351840919839271),(418,22279759104525),(419,10911423485731878),(420,8600951750422569),(424,4006810751191576243),(425,8390129521842232),(426,5851778945550),(427,25549431974),(428,195449),(432,8882981849841692),(434,4263986234944020),(438,10915890115400217),(440,16860340898436),(459,7826077127376555),(462,25550742698),(463,17487022103726),(469,4581789212952246288),(472,4259153482138080389),(495,4548362410733382197),(500,34274895007),(502,4493057671925936785),(503,97468),(504,64828052),(511,17419503759021),(516,2272956331818946997391),(517,11406619797654020),(518,11406619798702596),(521,8600752596816532),(523,32829983),(525,1196994927582138702857349),(526,15696548434117),(527,7438223057164420),(528,15695473642116),(529,15696547383940),(530,31865277069),(539,15833181032070),(542,1118121352194846396996),(543,11546531982512708),(545,5912985871642284561),(564,8812479994764970),(567,16108059989642),(571,2180469701360006502968),(572,2273726899630396938),(575,5984022775561750540),(582,4511953607518925965),(592,207685),(595,1665413207087390405208596),(598,16245767637132),(600,17075106320552),(601,11759150178276422),(603,8948671639255068),(604,17419503757983),(605,11759150042745870),(606,2309813579994122501775),(607,2273262788112292355734),(610,8812686153195181),(612,2310156276534588028047),(614,16383207118022),(615,14321487285390),(616,16383207117966),(617,16383207115918),(618,16383071587470),(655,11970670340647444),(657,8775570506464921),(663,11970670340647492),(664,11969020535539732),(665,40008963597),(666,4493727689787934865),(673,34017225417),(674,15147331848340),(675,17418832654996),(676,16796599290004),(677,16797136160916),(683,31197055017),(684,34279874207),(694,32811368125),(700,26267918590511),(704,11263267742965289),(719,293108655959428646256786961),(720,24335165587),(722,16379843271310),(742,17139791923348),(753,233661715312371593230745868475977),(754,4476534776959535),(755,26267917806654),(756,3970782161138690180),(760,24205521631312),(761,25028950543948),(763,16791486097968),(764,34274890911),(765,8917410466334860),(766,45162593),(772,10317556894713932),(778,28635905689),(780,4439367835580969607),(781,10877170663452),(804,17549014684826),(821,14829473998614584),(824,12674635349135400),(825,213845),(841,2292127782259433527),(844,1173300048544921586585750),(845,17074703667368),(846,217929),(852,8354875116201114),(858,27702433451),(861,603208913501678909810888342),(862,66925200),(865,8915760660437649),(869,4511353541383494276),(870,8531211309390530),(872,1135521170724745883233412),(875,8918858414271164),(876,2328784009775044192423),(881,17136699139225),(886,17143954774724),(888,4602093766156311720),(890,13237654556798517),(899,17556010557156),(900,20080192932365),(903,33081648821),(908,8988677133934274),(912,8141842048179854),(918,8495681052187332),(936,17486887375534),(948,8918858810620077),(949,34272269471),(954,4602237942708659886),(955,17212950832818),(965,187185),(966,17487425035950),(967,4006810747964313238),(982,17548070171281),(983,8883537143519924),(984,17350658468020),(987,6020790444393520654),(1001,8953906156915894),(1003,34273579167),(1004,8985096192613544),(1005,66965167),(1007,25854794059832),(1008,1885177719484096518276),(1010,2039504469950226446),(1023,17419776673986),(1025,17557215627458),(1026,8988608013636778),(1032,2255888630888296496),(1033,13378667734677557),(1034,13378805572876348),(1035,8777570231616681),(1041,17350658477780),(1044,4477021452531759),(1045,4403828994703649317),(1046,4477021452532792),(1047,26267916753982),(1048,6415532269796880),(1049,2355930651352679134358),(1056,17557085609150),(1066,7009925527627107332),(1067,8460704588861608),(1068,6633563740602405424),(1069,203559),(1070,2272956331818542517910),(1071,24199113362),(1072,208749),(1075,3807312189445138980),(1076,28501420683),(1077,207629),(1078,12254117390896),(1079,16592452820685),(1080,22588498059),(1081,217873),(1082,16791480109621),(1083,204565),(1084,215833),(1085,4349789523479975567),(1087,201509),(1088,203557),(1092,199463),(1093,34271477380),(1094,32946115240),(1095,215849),(1096,217897),(1097,199467),(1098,201515),(1100,28501420679),(1101,4439366594592057988),(1103,211759),(1105,217903),(1107,4476745499578927),(1111,8918855859934362),(1112,199475),(1113,17143954770068),(1114,1737062235410834150415),(1116,12943191206448),(1117,17556010027183),(1118,211767),(1119,5588935808879710742),(1121,196407),(1123,204605),(1125,1173410818727240891962500),(1131,222017),(1132,34273574554),(1134,23125344796),(1135,203589),(1138,16662522611887),(1139,17350247147173),(1140,215881),(1142,219977),(1144,213837),(1145,7659925611664938052),(1146,211791),(1147,217935),(1148,8953355324478158),(1150,26267906502191),(1151,196437),(1152,4406441714936340),(1154,219989),(1155,81048),(1156,290681581417453893118873634),(1157,16731107859630),(1158,208745),(1163,220001),(1164,23380213668425),(1166,2237804076113101858),(1167,215929),(1169,17205419928211),(1170,66968735),(1171,7335878509758284834),(1174,7259959070832655),(1177,16792828323893),(1180,17553048047263),(1181,15696548432516),(1183,3501489288103136388),(1184,7711229236749),(1188,217969),(1189,7507623408116362),(1191,8388202029718660),(1192,17411307295898),(1193,13356179985540),(1196,16386972555951),(1197,8670640303844487),(1199,1163827537165161588667027),(1200,12527377609244),(1201,8670640303861383),(1203,17205148857387),(1204,27971654791),(1205,8599498025885717),(1207,1173570163732780195902),(1208,17143959761079),(1214,26267916738095),(1218,17557354536607),(1224,15833180736585),(1225,2198555242800705986090),(1226,3284965267565465116),(1227,12599999410835),(1228,25546276491),(1229,2217325329197302061584),(1230,17350253193396),(1231,31182112809),(1232,2291988140245406734),(1235,3529349403372005657655),(1236,11556497515388489),(1240,2183408072502833207),(1241,8740413413935),(1245,32122162831),(1246,33885893273),(1247,5232362016805),(1248,64087735),(1253,17066633539641),(1254,8493679984059018),(1255,27298446990),(1257,14320815146638),(1258,13484352505929233),(1259,11971292707461705),(1260,22276404709925),(1261,34020895415),(1262,8493546444507281),(1264,2337772031964966103692),(1265,31853726349),(1267,4476539335897135),(1268,23395376781),(1269,41101321749),(1270,41759295),(1271,7984500742729),(1272,8986886527348377),(1273,1163753641891089608422038),(1275,16035841395341),(1276,3429009824908079157),(1277,27955371141),(1284,77968),(1297,28491950096),(1309,8878025998393905),(1311,6021285295763002382),(1312,17547805940383),(1316,4548368741393558032),(1317,8706651596096695),(1324,4584469838841624764),(1325,2272956331814239162006),(1326,4258765695987309220),(1331,17075369240229),(1347,17144351644830),(1348,26759216782),(1349,32927468181),(1351,7226147490568838),(1352,3139339580075857195093),(1356,17066905120825),(1358,17557086395582),(1368,8282440212503180),(1373,22590017566),(1376,4600897772113975977),(1387,45174824),(1404,17139653766809),(1406,4348695986688053393),(1410,66148476),(1435,32260022326),(1448,28507685469),(1450,34021153453),(1460,8317624586164869),(1473,8460291869323921),(1474,17276559788172),(1476,14661179749011),(1486,4548368738433657374),(1487,4566136369345550981),(1492,5768728362706296853),(1493,8812748686321823),(1495,8878441536479793),(1497,1050361397559745684778133),(1499,20493315102218),(1500,2300626340513438048906),(1502,14588955633692),(1503,4185962896372824112),(1505,27296102578),(1509,2180397364566133119620),(1510,8777846451187913),(1511,8599858837792901),(1512,2272847927662304633988),(1515,14252499099295),(1516,1192254240210520422848666),(1517,8811378329098891),(1518,66928270),(1519,2337989014813208828586),(1520,8989090393480382),(1521,23529861774),(1522,26267917541935),(1523,13357121610372),(1525,2292126543291644975),(1526,4475091667938863),(1533,4348802641728185489),(1534,308799390354203517571520083094),(1538,8777914769573037),(1539,1178151542236582077891738),(1543,2300969495694274550417),(1545,4476188623661615),(1547,8774264563774097),(1548,3843904697994128015),(1549,3027142944476187890246),(1552,1144938179531868030207130),(1553,2300987229306080298138),(1559,8988814572872879),(1561,16515248185873),(1563,4493340454054859910),(1568,14321487273631),(1569,7261060746520208),(1570,4584082397619377831),(1571,17556547684527),(1580,8495820102015661),(1582,8988604109504145),(1584,3735817206215810692),(1587,34290114223),(1589,6633704478092597808),(1594,6633282058661960239),(1595,8988952682916527),(1599,8989227292389039),(1600,6020791612624900655),(1602,1192346509959135426065551),(1603,29974153257),(1612,6633282055434428457),(1616,4258729885460361228),(1617,14252498304657),(1622,31989781639),(1623,6633281642983350319),(1624,27824829073),(1625,114364),(1627,4421844090102305960),(1628,4259608950400701608),(1629,4511425017169654925),(1630,14045660913805),(1632,34273578143),(1633,34287992462),(1634,55399466),(1635,32140284627),(1640,114357),(1653,4294053208595128367),(1654,8989089587621535),(1655,33349032637),(1657,8530935485400237),(1658,28667450528276),(1663,4295532332011313832),(1669,1173624136215429412884),(1671,156188888829271911601952233163908),(1672,93848),(1677,4512127327397308586),(1683,2355461359994829081732),(1684,33476143769),(1685,27829026457),(1687,8388202045202079),(1688,1144938034923066742102668),(1689,3500397953556221060),(1692,89752),(1693,8915898636247692),(1694,45956760),(1695,34022483637),(1696,605617366651361624988160170),(1697,2337916746661758593709),(1698,1201699009205055925096090),(1701,16929599869575),(1713,81040),(1719,17073763355304),(1725,2273100658525699920039),(1767,16791486146613),(1771,4185966406041653301),(1772,16793230977077),(1773,16588959996561),(1782,4403832710939861524),(1783,6626916070092853),(1786,7330603511881781),(1787,16792832002101),(1788,3523669570906149),(1801,17349582638796),(1802,17487022115502),(1806,16929599868057),(1842,8386823752571957),(1843,16868136811188),(1844,8317831813843536),(1846,11970670339854916),(1861,4401787484004968998),(1912,4295746325519301680),(1927,17209454072986),(1936,55385741),(1954,2356470166586377715354),(1967,8668436842228871),(1985,28369314986),(1986,4295746327935242320),(1992,20079519484420),(1993,16654588274325),(1994,49888918),(1995,8918308121838765),(1997,32125832847),(1998,4602096853289079942),(1999,25543124622),(2000,12815647716460587),(2001,17418838718652),(2002,8388202044153503),(2003,17411574946458),(2008,28367202957),(2009,8425243860378778),(2010,33350869183),(2011,32936921749),(2012,13357121608836),(2013,11760322838567497),(2014,33749059778),(2015,4151347050875278490),(2017,16248964686392),(2018,8460704180427947),(2019,4439755275991616150),(2020,16524806543015),(2023,8953286329195687),(2024,4511425704489727115),(2026,26486067365),(2027,166669),(2029,8318658068945035),(2031,28506688165),(2032,33349033663),(2033,27432946341),(2034,2310120247737570400922),(2035,16868813666996),(2036,8883537139820723),(2037,16930540704391),(2038,2162383178333674083460),(2039,2021204811648344079),(2041,32130567823),(2043,26488164517),(2044,26267915415087),(2046,7226151114709638),(2047,8847524773337740),(2048,4511953607518947994),(2049,17414668774036),(2052,6489413230045192744),(2053,8460705126259886),(2059,26078940292),(2061,16455825723560),(2062,8670639898856598),(2063,8882779749193841),(2066,7789308166874244),(2067,16797136160921),(2069,12815647311435819),(2070,12389946041485),(2071,12393570708109),(2073,11841128651804),(2076,8670640303840903),(2077,17556950864088),(2078,17556950864025),(2082,4367592538999970475),(2083,8953355323399339),(2084,8142874722520726),(2085,28642218644),(2086,34013014681),(2090,2183901135422660664),(2091,8918790232984770),(2092,29039080084),(2094,13378805574973493),(2096,93855),(2097,213885),(2098,4477020783278135),(2100,26267918560799),(2103,33468279455),(2104,15695473642133),(2105,211839),(2106,1173569882257803485246),(2107,31855302285),(2108,21380014731),(2109,33468265108),(2110,33460399252),(2112,13081981577898),(2113,8777776389260469),(2115,16797136956100),(2118,32805067465),(2119,16797136956052),(2121,34290130079),(2123,34289608370),(2124,17144362944706),(2125,215863),(2126,6903987312525075478),(2127,34022468244),(2128,11548665644621897),(2131,2162420405603339437210),(2132,14252499091089),(2133,24204447889481),(2135,6777679272678298168),(2136,13237654829437496),(2138,66928278),(2139,13237930111316021),(2141,17556679805122),(2143,22588497993),(2144,27017948308),(2145,4477021452532796),(2146,13237654822890037),(2147,13352152146570),(2150,31865280709),(2151,29712021682),(2152,28635902614),(2153,8460291861991589),(2154,3473900873860820013609),(2155,4439367835583877782),(2158,8318657663940236),(2159,8811239547181722),(2160,8918857738975413),(2161,48053902),(2162,7507627165947014),(2163,2183899827063255093),(2164,4476193597595150),(2165,8918858820065980),(2166,196399),(2169,572496741761678349201456),(2170,66928281),(2172,49888921),(2174,11547632702889545),(2176,13766487779984),(2181,13237654147853849),(2185,32935873173),(2186,5844461452025385),(2187,16589229743775),(2188,17418838702235),(2189,26327896846384),(2190,29031214101),(2194,12006615063509052),(2195,33065624735),(2196,4439755276799283862),(2199,11759150178277958),(2200,8670227180917398),(2201,55390868),(2203,45956750),(2204,45956753),(2205,8318658069502604),(2206,7472854977292944),(2207,5911824787767071302),(2208,4439684908055106198),(2209,17144231355081),(2210,25543128217),(2211,13237652943834680),(2213,14041903602308),(2215,16039743163012),(2216,1135576492943257451977882),(2217,23932512403),(2218,11759150178275854),(2219,16383207119558),(2220,14592735267477),(2221,16863704746628),(2223,41757838),(2224,26267918564407),(2225,26267918594622),(2226,13352958760068),(2227,2039291644917866015),(2228,6677217972756),(2230,45956761),(2233,28507738309),(2236,16315023723140),(2239,16592989691590),(2241,7436846110427797),(2242,8319690472528580),(2244,31730014853),(2246,1196884210842746260915354),(2248,17557083483807),(2250,8847524772546700),(2252,15695473642125),(2254,2291809883942841887),(2256,4566244398649936060),(2257,24469122709),(2258,4186388964260782212),(2259,181071),(2260,28507736741),(2261,14252483599943),(2262,8600133716494996),(2265,4566241923537394316),(2266,25854782762537),(2267,6837815472627332),(2270,7296516234747524),(2271,22967089928777),(2273,17213353486002),(2274,8460704180426383),(2276,16383207118025),(2277,34290130110),(2280,8318657663932555),(2281,17350658477748),(2282,27824827531),(2283,16313948932740),(2285,21380013195),(2286,9471478259026436),(2290,13238067549745208),(2292,8318657934755980),(2293,17555867409094),(2296,6837538849098884),(2297,13449173378825263),(2299,13246177254617144),(2300,1985003053085659662),(2301,17418428455620),(2302,2021521471400058890),(2303,4403303646150344340),(2304,8530454177733291),(2308,2183901960056381496),(2310,23376050819604),(2313,20075359522853),(2314,23380216818196),(2315,8213862748890262),(2317,1173497824663765557310),(2319,16866927020693),(2320,8918232810738852),(2321,14592728181387),(2322,8742591614003380),(2323,16448427479207),(2324,8918232810735756),(2325,8881054486424160),(2326,8670640303846023),(2327,2356508169702435035326),(2329,17411578356890),(2330,13081980264109),(2332,27418237578),(2333,8811378326978195),(2334,16243075406476),(2336,5588936221332890646),(2337,49888915),(2338,17075375286452),(2339,14321487258247),(2340,49888910),(2341,8847524773337796),(2342,7259957204163206),(2343,13354299630218),(2344,15147331820165),(2345,16314218419850),(2348,3754291407953403012),(2349,2051487103508289498246),(2350,16243075406500),(2352,4403268670215762066),(2353,4403268670215775896),(2355,8953355317894287),(2356,8460704186473646),(2358,15147331832453),(2360,53550733),(2361,7296517979840132),(2362,24202298038857),(2363,24202298040397),(2365,14592727393421),(2367,51304528439),(2370,6625946055496231),(2371,13766483847814),(2372,8742248285587529),(2373,17416687291012),(2374,12427863439482928),(2376,16248989606456),(2377,61184197),(2380,29583815301),(2381,8495820645179025),(2382,24206058496073),(2383,7329771746778639),(2385,24202299088457),(2386,61188293),(2387,16592185695949),(2388,16592452820682),(2389,34022468292),(2390,26887663253),(2391,8882986581084364),(2393,16860746704530),(2395,2292092596138572814),(2396,13449173906783279),(2397,10492233734966797),(2400,28105083557),(2401,20079519484429),(2402,2021521471400058893),(2403,14321487269511),(2405,17140319063172),(2407,3948284123828237),(2411,8882917590800497),(2413,20218434833935),(2415,32140284639),(2416,8495683069632170),(2418,14037734197265),(2420,14179607584394),(2421,14179610999951),(2422,41434129),(2423,28367202948),(2424,16447352950406),(2426,22590017564),(2428,4367733624648847527),(2429,32946379487),(2430,44121128),(2431,73759),(2432,2273154701721228365991),(2433,114320),(2435,12942795163788),(2436,16520780027977),(2439,16035036089990),(2440,31318429863),(2441,24473325735),(2442,30915776679),(2443,29976250409),(2444,33467740819),(2446,12530342776463),(2450,61172903),(2451,13237654151786025),(2452,8212343653731460),(2453,16448426692230),(2455,23126882329),(2458,33884061353),(2461,16036111405223),(2462,45169692),(2465,11980184308365),(2466,11567326371972),(2469,8390129283606186),(2470,8175715625232944),(2471,47270111824),(2475,17140997254809),(2477,4400728506265266713),(2482,17552106155673),(2483,4477021455687742),(2486,4602447813338041494),(2487,17556937978518),(2489,13352959288465),(2490,17414267180191),(2492,11759152459977801),(2493,4602484373706075823),(2494,2039434103625912880),(2495,26267917808190),(2496,34289608373),(2497,41756302),(2500,24607800974),(2501,17556665624210),(2502,8455809218666012),(2503,45956758),(2505,4477021450435637),(2506,14175569224269),(2507,17557354572975),(2508,26887659149),(2509,12252776573075),(2510,17074032578728),(2511,8388193287958576),(2512,47526547),(2513,16589473763376),(2514,7261737586039324),(2515,6837676288580230),(2516,51199004),(2518,8390129547534956),(2519,25854794584089),(2520,13378666927266364),(2521,2356508170046437431486),(2522,11759356201950734),(2523,13766487777412),(2524,27835835019),(2525,1173624206928308641854),(2526,8531211309384877),(2528,4263986240721461),(2529,14321486214798),(2530,15973968859812),(2531,16380782795430),(2532,16933634019990),(2533,16860475116164),(2534,2309344500497748135044),(2535,14321480180364),(2536,24202298039885),(2540,11565311008388),(2541,21381067406),(2542,29175148210),(2543,2051487103507484191878),(2544,16310719302276),(2545,1192254240210519615179418),(2546,8390126300616760),(2548,29173310630),(2550,8670639898833543),(2551,4294752974602793009),(2552,4006810749039628455),(2553,8918651709779629),(2554,8597930390147732),(2557,17074704208552),(2563,16860475116173),(2564,4566454682265155757),(2565,17557354540719),(2566,4602590134457166511),(2567,4602480794114019495),(2570,25854794051639),(2571,8495682663063215),(2573,3681987733367379076),(2574,8319273853606570),(2576,13237654560993321),(2577,8493755160682126),(2578,3027305320353377849926),(2580,8918513877615797),(2581,17557075357359),(2583,66968759),(2584,33887986359),(2585,12529525112889),(2587,4169151857939541654),(2589,34288803511),(2590,17556547427006),(2591,3970676264559777925),(2593,52769311),(2595,2273262788112289967247),(2596,6133644955769884),(2597,16241330047116),(2599,2787496765994171126798),(2600,17557084270255),(2601,2256065244646371381),(2602,8812479994763951),(2603,2309849960702911515780),(2605,39861784),(2606,77855),(2607,66183289),(2608,24609382061),(2609,20075361880580),(2612,17413864512145),(2615,3753832567200621198),(2616,13483945434861656),(2617,1792726980670341587590),(2620,583743134049082723105579652),(2624,26862435868),(2627,1197068967218923353507004),(2628,31998188233),(2629,529875341137587553456132),(2630,8883328695494835),(2631,8389780305698474),(2632,8495681052187276),(2633,2110363386518712341),(2635,16383207119502),(2637,24602028179),(2638,8742591207155380),(2640,305114664754767349611251709078),(2641,25854794064425),(2642,7224499296082059),(2643,8531210907521730),(2647,17143954774676),(2649,26267918588990),(2650,17551303466641),(2651,28367743155),(2652,8883330581113012),(2655,2039433621913493545),(2656,8883330574543013),(2657,34290130095),(2659,4349224717302192780),(2660,8670227179867286),(2661,16592720464012),(2662,8777842688102597),(2664,8812479994763946),(2666,1173497823424395115534),(2669,17557083487415),(2670,41759374),(2672,17350251357876),(2673,12390349482628),(2675,17417748961932),(2676,5588936221332884502),(2682,25854794590233),(2683,24607800977),(2684,16035841395332),(2685,61171877),(2686,30917876903),(2687,8178604277584548),(2688,14539888233848334),(2690,32931145365),(2695,14388450636433),(2696,14179603914381),(2698,7755433908474004),(2699,11267597338962480),(2701,8672084219759766),(2703,34003049119),(2705,2300987368115119936166),(2707,28600344550989),(2708,1192337413392952388069556),(2710,28501420690),(2711,8775501788295826),(2713,17136699139222),(2715,2309344500497749970052),(2718,4186667133836746769),(2719,30924971207),(2723,8882986311865036),(2724,2292092597885243945),(2725,26267917540414),(2726,33460398227),(2727,4476537193404975),(2728,4602449396973798575),(2731,14045656719501),(2733,17139791915668),(2734,13483184410630726),(2735,8599511865023024),(2736,8389851825363505),(2739,1163753641890543205946500),(2740,34288004767),(2741,34144844876),(2745,31863181509),(2746,65134815),(2749,11971292036370964),(2752,14315974336553),(2753,8390129952855210),(2754,11414827717158),(2755,17139791915673),(2756,16796192172697),(2757,32664809110),(2758,8318658068973723),(2761,8918854247750298),(2762,1206420780084259476823186),(2763,7335878853892539431),(2765,11971289486223892),(2766,16861683075716),(2767,64872631),(2769,17418833472196),(2771,15146924716692),(2772,17139789556377),(2778,11266772706553385),(2780,12047289496209)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32455,get4 s32455 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32455 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf444131058412306802e176479f0ac879e84ea0d11b6c6da1e691868b043730ac8372834403b00e802a007a7995e7c9ce27f94413c5ceb63c5a58e97857971769bed55bcf8e55b86bd02ccfd2328842202b80b21444f333cca7015e3c94683b894929ac81e8468a6a2878f22698578313a84e20f0a0890f9c02e0f9572f27f972d5dccbbea43524704892450d8cdb210641d70d89ff1072c2be2f7a1c63e387a617481d607286be01080da55b576b22e8ae28a156d304896d108fc2be83ca9ee4cb823e86357630afa6de2cb87c20ce574f3f4a2515d2d79613a537385589f2333a5191f6c2be83c8bde4dca6ae1f657473999e015d0cbde98e86329f8573f3e2a28114dca4214d5737621ab295cac1ba1eb85650c3ca160c38ae60b297f50c3c1be83c830d5c7c9f2331a0a93f0dfc63f04a570488ea6a0e91c9160c582295571b2bea8494d0c7924d04803200a4b153dc01653d516f07e9411405c60a45b498b40589895c5c1229fa4a6b2c98a693bdc45e3bd496b08989690f5e09a0f556f7048a1c15b1c1228404ffb0489fcd19cc12219c466b048866919dc12219d46670488665198c122198477b04887792a8c93e2a845b33fe85b1582c122733555f0489f61555e8c2687554f2f597f9550cace60355233029a8120dcc0620d4c370058c3552ac12254853730b197714afca4e4af5137019913536ccf8a36c428f1d6828d4b7c1225cf48f313f88f1414ce1e40b8fe11dbc1de009a36d0d8e1da0d841231db8121295c192a2741230489555253c2be98c9a650cec2be0ce476b0059371196c01659a4123048955d0dacdc21208a220da413700595a9048d60a553812200596c5048d6f641494aa048a0c21d4837e8b68c2a4188a55048e0de2cba7420af876a0058fea2e5837e87ca2be694a0fa4c194361df9446096828219681220248f7e93f8af601098c24e892de4b992f204d94423f889b6339922e3e08f8a50f8d9a25354ab5049053553875255080ea87c99628b6a0c21df802660b8c2a0058fea2e590522c194aa34989c25b0a1865ad54ab00594aa59c4a570058a56514570f00595995c0cb5e86e56ff00596fd5bdd54e427542f50b81de51056c71da960d59ec37a542555b005835e56a554f005955a553960b1da8016580c35e55e5597005837a53f5543005837a550558b0de95013c9cf866238f2663b55738f8927d3ecc7aa3ec556f2908b1e52d556b3d28b1e4b8556715e9449557c016556c76a57f46df1b7a36a33492ba4488459555c76a582554f0de801687a95431da94d954fd6e20d795a154de0c26b1552f2c6979d54ac0ee5a2551306f951265148272c68825549cc06912551b15b95d953dd4f653886c65394a5f2ea8a5d53dc6d21ba963d297c80e2be8f128928a5d532c0165bd54c700596c5530c0165bb54bf00595a552bccce53554ab005967a8619665527c2769cd41b306ca8dd526c01656554230059421523c016562548b00594394accfb61eca98667f8f9267992b26798c2e0eca895521c0161e5878a561547b005858a164942551cc7b2324541f175874d1accfea3dd86b285b541b2eaa0c9503cba2685540b1e5957d414c0164149619501d6325be8e065b05053005969a5a496964149685500c4b67ea53ff30094bd4fec09a9ef427f09fa0054fac0ea48353cb089aa214e9c0165b84da32f6872d201e706483480320088064e9483f22a806e34b883e9568da14efc9ea49053a33468d1603f4e57395999d4e4cd1a11b538f005944937fccae14fa08d364cdfe6754d8b01aa76d2facd8a2fa8d9107cc81e07c538b005942d4e1c01658b52b7005944d147c0964ad44fb13e851d4d5c06a9e5534b10e843679f53372d7ab194c9dfee3d5a3514c7cb1e2c99fbd4c5cb5a7ff53132d6a3294c3c33648352cb3259f8949ac2be0d1525f00595d1490c0165b751df0059629475cd5e39351c71869eed45ac8c696351572f7836d10bd15645a9e7e10b9cc5460d16e72285ea6e8516f17986166f8516b9429155144ca42144515774d9c361129d1d452c37a5414dbb9c6962d20ac82a36e5143a24857a15b9425431cbdeab3503f8b28345409cca639744fb13e9b5e13c9b5513ec4fa45a4f4711b8caea7f4f173598cae6224ef701aa689056d57e062942d054c0760218955001c1520018159395c00e6284e3703f81062cba459002d1260024dff4c984fe13e9b8d377c87221041e307e81e136ed44e15e962d34acbea95d4ba722c8ba52f9ce8608385067f785963c58be50fac4f20fa4cc3449976d226c89a7f14ba73ac8ba5309c06208ca651300d33652a4bff014821a23aa3ba0564bb301488f61a29fae0564ba7325846a8694aa331ba3311acc6b24094a2f21c8a2d295e186511498f261a38918fd86618f94bd063c18e53d49833d1927525ac0629ec410b2c9810920ac57e164942d1d7c75e37c8df6588418f540950a4169505062c18a06396211ddd59e5688cc6562475f5bc963a37e96c9) (ReplayFast.packedGroup 6 0x980b232581223168d4e30ba55e7dea5be6638fd684b8716092a002376aa591fec6e61b195b902cc0b23f590a51a1c35e52640b302c909e4048f9284b870242040b3009877a13284be048983e7c980b26798ffa433909e2f68ed64298fde8d1a42d16fd25e005857e56c40b331680b2121d09e91784373e190a502ccc5a3758d3e048983e7c9877a13284be134870a4278bda1ec85be2fb90ce3548bc229e87fa02c9652179861a1109d5a7949e6e0e0811613f848502cca521a19c9a7119abe7249c9e13f8c4e014847a4e1912e39e90b646f90a602c9c962059c2e21c843696d8a3a08b9b491a1c5ee6b69c5e73c81165db912e42d90a602c868671047fb2fb96027129cbe6b09caa7219cba0458ece1fe8c4e5db913aacb90a602c9c31580cbee5a7984a180960278d9e26045976e44b910242980b20e0842a745584b2fb812275a9ed27aa81165db912e44090a602c982a0e050cf4339922689860267250cf61290ce654584b179861a67c45bf048960a16fa97160fe85e42756ab2cb8fe11efc1221ef56a7921a0c21768ed55a7d6526cb86026c15653179861a6c552d766a92d6636560f2ed8b9a3d78a95581d60275a85e67565603186860275355ff0059689529ca7e2f054a3684861663d53ff64d993a2e14c037259ce617b9cad274d4a230093fe26f89d261453ff4ff94a39ca94a227389d652954a39ca94a227f9849300d86230089ea6134dbf36f849d57dcb962c286b14a8d2a21dcc77212755ef15f879288d8af1460e442127418b0629181506c75a50644db136849d57ad6aa12755e7301a4d1578c01659455af7d9952155ec37a53854db2d6a49550ac0268f853db4cf93563f853af00596110eec0160ee532b4ca96114c6c01659351ff47f93ad4c1c7928b1402700580269d4476b1e4a6fd009c76a00980160df837a4c199624c653b74ed87ee1fc9e814edddd21fa9db54d1ea3e12752c72c1a4e9138c4e212751bb3cf96a91cec4b213187393f0c4c28a544e7139849d3e8c8ca35489452fecf76862496f276a27d127c01625b94da127a65d2f4d6c616d853e1ab449f1278bfa83095ea1e0a06525be67a4f6849f57f849e25b837a2f494d925bcbfa0de835e536996255e449f0de849e58394da87a9601127cbfa4d1904e127835e55e837a536896e60ba6ce581449f3f095e21278f7e57a8bfa0d7a9ee55e449f2fe837a5368fa22c1849d3e8d04e3078fa22fe4fc33f095ea5808bfa4b18f7658187da46e52c72fe92c6307837a2c294da1f696054b1d04e25b8bf93f0d5e64138bfa0de94da0d7957a25b828e03995ad3e8c96e5804c1f2e5a7752fecbfa57f4bd357d89d2270942a127c0ea57b40131278011083c20e5e64b6722388a62bb419f1ea819d2abc0165a94a87005969d067cf9e2f6819e9f682c69e48a869b2812a4228ff660f8bba290a9b64eda02e9bda2a1067cb2260f8a424f8819e2908b224f8812a21b8bda3e792c5174cbbaa04440f05888ce169412b04a82c62c8a09a2ee8a42103a0920ff8ca208e8aae174469f00595b1174c77256b440f04a82c60f5cfa2097c6be1c086b904ac2c62c88a4204a83d610385d290b825d174c2c62908b221038bda64395ae0978cfa33c90a1103cfa210183fe16895ad04acbba3f09f463f08fa23078c1a301983e0b1a09a04a86ba0ff996e174840d04ac12a2d98c1e3058c0660f8bd21a7803a7f64bd33e882c61af812a3f08bde826871e0fd996d04ad83e2908b220b18fa22bb886a3f08c1e04a84ea1368126174804104aca422c882c63e88aee21a8c1e8268bba08e80e66158bd209e9ffa40081292f4c2c62908b223e88aee21aa86e307983e2ee8bd21749ff9615cb220b18a428248fa21ae82663f0871e13857475d19dfa7828e6a78357475d18e7e39c9e155d1d74677f579b7c28e7a3a19f1d083ce763a29f1507fd79a07f820e6c8579b6e0821a6a84fc33748dbe3e8983e0b18b222ee8a423f084c240ea04e5e6a8353f0d03a3748dbe3e882c62c88bba2908a8e8138fc25e6e86e5e6aae960fcbba94c416f2908bb605ba8ad60eca2262c582b74c9dbe10a843a72fa9f67b158230c284964a84a6b05c8bb629a50172eda04d15dc57664c4317989933d064c1c20c5418b6f7901618385e26e6415b056818a0649591606c0165965817005943d08ecb2208e5813936a4a213a580f00594e5601e3ee846580300594515ffc5e276357fb306a9fd1efe45660687be61d57f711b8db2a7f57f33068cfa3e2aa515fbce7e773578f5e1978e1ce57eb7dea02e010874217583cd5f9cf12abd573f19d824a19954b72c9973d16ec27616e86611e6d99a66594b5075c79a37d81d508ed35608e4eff3dd8efea38a2c55f8cb9290446df1b2944515cc3de15c86dd5cbc9ea5cb4b175f895cd2c3cb0e2c596e15f8d6ea5b9966a58a86da53e57df2df8b5e25284ce25157d356183de55f57ab09385d93f0c0823f057a758a8df65b754bb24894b9461c076)) (q (ReplayFast.packedGroup 6 0x608849d174c5d212744ab12a849d604d812127588b622849d60ed83a1274a6b29a849d672e98e12757eb5fa849d095c25612757df5f7849d666e46a1275887621849d5b4d6d212744f713d849d5d2d74a12754bb52e849d00ec03a127587b61e849d0dac36a1274a57295849d4acd2b212741b306c849d262c98a1274483120849d0f3c3ce127431b0c6849d0fcc3f212757175c5849d663d9fe1275983a25849d1d8c762127587761d849d1ffc7fe1275557555849d602d80a127587361c849d607d81e12757bf5ef849d65cd972127596f65b849d520d4821275563558849d4b7d2de1275583560849d57ed5fa127597fa34849d361cd861275867619849d65adbb612759538d9849d612d84a127594ba73849d651e78e12753bb4ee849d64de47a127593392e849d64be60e1274b4b2d2849d648e8361275603580849d56cd5b21275917914849d63ddf4e1274c2f30b849d36acdaa1274da7369849d132c4ca12744cf133849d0ebc3ae12743bf0ef849d134c4d212744c7131849d12cc4b212744bb12e849d130c4c2127417705d849d12fc4be12744b712d849d12bc4ae1274493124849d126c49a127448f123849d059c16612743ab0ea849d367cd9e1274dc3370849d137c4de1274dcf373849d372cdca12743b30ec849d36dcdb612743c70f1849d0f0c3c212744d7135849d122c48a127415f057849d05ac16a1274ed33b4849d05cc17212757835e0849d5bcc78a920566f1e89ebd3e0d2420d7962d34be5661768c0e3068f8234b96a958bc01658b96f287a959d58bd04e005959e0af96de51390a20398b2e1f6925e59b86ce8b6962e36e974288a58ef8ed80415b7c0160df96dd630d02e62dd86a3f856075819c4671785ee712400b4448009140c50294358b33598a79628d2a61af402716d8669004c026004416f009816d622c0269004a6b0098a695fac0265fa57830099781073c02607342e700982e5072c02607258870099ff95dcc0265dc587f009a4e561ec026a9b55730099571253c026253505300990510cec0260ce52b300992b106cc02606c50c700990c540fc02640f43cf00983cd610c02661058770099a850cfc0260cf42b700982b520dc02620d57a300997a160cc02660c55570099555602c026602587300999e561bc02661b55430099541611c026611554f009954d547c0265474d9b0098d99560c026560586b009a131525c0265255867009a779618c026927585b009a379615c026aa85853009a851613c0268b2582f009982d365c026365584b009aa4560fc026a8757cf009a94d5ecc026a065653009a14d583c0267f65603009a7e556cc0269d352a700992a540bc02640b5513009a6e54f8c0268c65387009a02d4a5c0265f3527f0099f7138cc02638c51c700992953ffc0263ff51bf009a10544bc02686350b7009a0ad404c0268725007009a1753fec0264014ecf0099f79379c02649f4dd30099f7d30bc0267cb4a7b0098c2d010c0260104a770098a222ed8a42a3c477b00594ed1c3cc6253646070a4829a020ab4513acdd212744e713a849d04fc5de4999bee092813e0a4449712591c673044971828612739413f49985de6fb9f26092813e13982c20af8ac600980423088c0e0a8ab464058de66b18496a3945bf005958d139c2c200992666fb824a01084e604984d9139c0264999bee09280421398487125849d0b7c87234b413f00985de4999bee09282c20109f2640482de121a04a0098ade2b48b86365813e139448749985de6fb82be7c990120b78ade2b4a0028eb80ea6b142df009872280b82c218140b367780261218c6a0b780b21de84ca3c885be353a55e84c8c2e2e68c9632b909e97d933e11b900e6238a76497869e1c5857e43645bf12182de02c877a1328a7a1c090da427870a1c38f2231a877a13281222f68f86623a85e3f5831629d960e709a9fe16f4a77290a00229da7c529ed09e3e1a395121c2de02c877a1329bb2677a95e2c78a9231b84850b7d09e3fea1ea3fe909e3b381224038a7a1c082de6778f863f890826b18c96316970529ecffa4278ece02c877a13281226e78c6aa5c8c1a00981226e78f621dea0fa0ae82c26b180ce5c18a7a6934ffb48380263b3909e1de84be04887b63b582de6778f863f8a1263168c96353a45e30b94121eda2725448ee93b3d09e2b1937a378e16a4834c935738c330de94d50b7cc6aa4640b304882de0a6937a02c909e3e199dd02cc02604882de44c80b21de84ca12f909e4298fe231aa91a3b58a7a324806680b4a7b04887aa1ec97f60c5a5f90b7c2de2f6909d0b7d9de02c82de28ecf8642742df0098b1e290877a12f8fe23c88a7e4278a7a40399e60b7870a1ed8b862338a420488c3228e827a4834c330a1920d0b7c1224038a424208cae32a8aee0908c327c98ed6324830a28e801a0a182dd30cd9824f8920d1abc6ae0ff8de129ecbda9d9870a5ec4317109831528ec0260a4804221a8c31205c21a96240b342799de) (ReplayFast.packedGroup 6 0xa1792b11f8cd7626e87e238b89ae13494fe27f89f29e7948a3ac81925084eb35eb98153a4ce9227f89f65c94e9351789f251a4d7726e87e226b8aae2318192620970d26ec7e238b89ae26e924227b84d2005a79e51249bb1f88e2e27994fd1f8c50e1b08ea653f479f36f94fd1b0c6c21e6c9e62738a851b0caae00589ba5ae450f37084ea02c44ab14389d612a468f0058d85146d04202cc0b20e3450f064973112ac192519446706485bd0dce2da5044193005835e06493e25b841930d7a8ba06482c6005838e2cb8f8e097837257386e612a8bda40387aa423ab16490858a06592e211998fe633999635d44ab005835e0dc8192a2e83225ba87966b180160e395ce1b982c63e3825e16b812212a91de1e8851a59b8dc6ac59d5e173877256c909e6c68e626199e9666092827fb9e8d12ac38e00595ce1b98b2e13b856e1e643730d7a8ba00583560399449065cf8e0b187aaa1786be32ba62a1eaa85e61595f1064c1920d78659064c35e065838e1b182b21e180161d496ea1dc96e60d4a0d21e7882e00f94fa4ba92f6166a5fe5b896ce84d91aea7487f612a924203995ce0dc91de0f680e62cb812202d80ce4e1850e9cd87e206481b24f68eb24eb450f09e819206c8eb64eb44ab005858a143445709e8041065c196a21a8b9065c0160d7a8ba97f93e25b887725b98f86403838e1b187861d4968a4238f8212a8436a61870a477857ea8b919a46791a245e91ea339911e06596ba03995ce33383de115868e17f8602abd90225b385361b044ab4238f820058dee12a850f03995cd12ac0165a2838e1d4858aada8cce46791a633992926358e9a3a48aae26b8d8635c88c605c84aa143895a2e296ce2028f1273653e30d7801620b87725b9443710da3954ebc5621c185694cacc76a66a9c22d9531b30197f10e3c1220e3931947dc4bea4798650e3c38e0c891f50e3c35e0e351f70e3801604891f61dc963e59593e2606837a1e2a4fe53892ee0af837e451a2be8b6943206181be4eb80e659295b64ca8e0615b85314f8c016048934f1eda1f255e51f7830838f048838d1d9c0161d94e97588857e5af4e4b7869e0639f9e1137cc78a4f8440f2189871098cc46815422b0c087ae9194163103836a4278162021954201d9a760088bbe54482621d481224108016256895626b88be53f981e37c96ea5ae968a08a94fa59388521ba896647d91ae1fd878a830865937cc01639299e637c99ed392e69e5de4df3005921e47aa6f237c9679098c01652d836a4278162021807669d954210394fe3928022544981e61b82620de94ae53a43b75908cce56d4263021807669d836a53f80e60ed977a361934e9a79222339921e47a8bbe3a58d72255931222f904a3bca42a63094ea0989641630e6f2679586f0da816253f94b6103968a33398c152dc36a4278162021807669d954210394fe3928d86008986e52d58c30eb95cd61bc36a53f981f01d857e16284ea0eb994a1a754b742794fe69d8e9a08a95124d3d67a37c99e5392cd864a191ea8398e4a5ba96ba5a28852a80934e06193e38718659392d29a48b928647aa69e5b696b65a18df28558b369bc4d8736196ba2719689361c9f22739681103c36a42781620218d8508ad6ea37c96b9058c36a42781624288a1e2ef836a2f784ea361997e12a840e31f94fe2db88ca613986a52d9f8e392820d058d3e20da8bbe42884ea05c8162255895a4c488ce1dc904a9e5986208ba705058cbbe0488f3e412a232536931208a81625e6d84e0cd5747005865a1b494f95bdcab629298c1550e55642853e30da8bde7ef8a422ed909e4f888ce0bf8b8640d954210353e30da9fbe428909e4f895424c78f3a2ed84ea05c97464c596f67fb574700b83aa039a4c1550ca42241a6e94f8dfbe0da909e4288f3aa57931e2ed8a4231f8bde61b80420f482fa09285b212098c1083d7460838e825e6448330588ca4f8436b0da8481507d86a1444e1b3b28d1a4264d633198ec90dacdc20da44f7613a1690dac36a2ed996a7ef80ee06881ae65a8086010836a2ed9fbe31f81722ef8b5a7fb812267784e213d909a1ed9245357cd6639744f78a1981e35998690dacbde3578d6229382fa0b28dc213d996a2de9fee31f8122491a7422d087b60da865e4128b665509099358c1ae068806a0104d5f3708a22357846a3b24d5f37b81a206b83ae0108d5e386a48613d88be35881be061877e03980ee005941e67cd67a5ba541f50796e25a296ba3dda9a9507d9e650799ef0de94e9679c37a53c541f95b9589357c4f62df83b20eb8b7a2888d5e29e81ba06f8e5e06881ae010907a5fa84ae5074d6337081be06e81a22888d1a3b2908e3578e5e32a8f8a13d8b6e65a83ae4c790c5357c1a206b8d62357951d677c65e473a2a5547cbde91d8042547808625259d730e8876322a91529dc5be0d78aad05bcbb69538a16231a48e9548bd63b38a7605ba87d53fd2421cec0160de8f8253f449f1ce849d46ed1ba1275823))) (q (q (ReplayFast.packedGroup 6 0x1468dbe2b6909a824a12e61943a304884d21328466146831600280020e38bee5a784be581811630f844696190fa449976e185910e4868dc236f8e620e88ec23a9909a84b98663218cde18b9f1a79685ee7ad462f08689da51b461732f980a3f896aa8a18b1e89e40030028cbe0c5851a3708e6212f84d20e39f6e1a480023b08ea61f88faa3f6861633081fa32d8ce218b833a6b14cb71468dc27db846698a8cbe32d88ba880462f0e384d212f851a39883163709f6e1a48ea61f8800a3b08faa1858cc207e8fda42380025828cbe1198ce20bb862e0ffa0922f787c918bc4ca048851a18b8466a7fa24e6b14ce313280661468dc27db81228d288ba2168d29330ccc21799ea66c79d629629da9330dd8a7939b0a9629d51185cc3e0e0910e4868ce2336887632286151f8c51a3a980020488dbe119a3a64268007a17a9f9000c69214683163709f6e0028c3e39884be13480021f88faa3368cc28048c8e3b08ea67519ae60019d3d1f8c4ca0028cbe11b851a36f869212f909a3b5a5f90fae85e426400330f9252495911243f83829619f221f89ae26ba800232383e934ad8663c88299330ce623368ce23228c8e7449d063aa887674247e30e0a5866bf4693048851a0c5800a32f8466132933e1098cbe330400b0c5851a11984ca048800a26887e21098692330e62e0268c533709f6e36d8d9e36f806698a8c1a8e98cb6a5ca596507a55a3b088b91a4c38e33086921809e2d1f8c9a20e387e23308c521809ec5314c7e2268851a12f84d27999b127649d56314804e0459f2243e91265db8ea67984cc3179861a79947e326883161468dc212f84d20e39f6e34a85e66c49e4a7649d561f881160e08eaa43e8cc27984d2b76c9e9e6c99d660e0811600190fa7ab91263aa976e7b047e37959b127928006764462f36f980a18b401b00b801a29c8f622cb829d002c51a3ae838e0029d921799db1002c38e0029d1a1799d29002cd2a0c5851a36d8dc239884be0e3842a002821a0018d7613c8596456915244091261f84d777558602469400708688ea0e0910a00590d6001400b10a83161468dc212f84d20e39b126bb86026d09f6e6cca42643e800a3a99b3d34ac51a13489a234a8ec26cd4d2b1468d7234aa74677e4d2b14684be35d842a34a4d771468ec27504d2b3988ec23a99d7a9679f0d2ffc8762ff43171468d7642383152ffcc3a2ff4cb34cfa6260b585a10c5ccb2048851a36f8e12a5c8ede35d8d2a370846612f84ca0c0874e1e98ef20e381223ae8fda00597f60c58ee757695c2577941a56e4e1335d8d2a8a98bde32c960a1468466132838e3c88b1e6198e120af9512824939200591424364e1335d851a32c8d2a384908e3bc80161468dc236f86520e399f23b9966a50696e53b9d9f20e3914a0de941a5394e130b587a6a994d7734a851a36f84be3b5909934ac51a3b0920e32c960a14684d20488d2aa4d9ac60b18dc236f823603aa0f602d80ce616a3a63d78f6221b8eda2c8aa2a2d38aed34ac3f61468466132a62697e8eba4cf4cb31329b9e0e3497f0de897e55189c2554497f27689b655247e334aa58518bceda3d7442345a8421143cbd625f44671438465185deb61799e5911fc92a7f2446714681221f8847e3b08dbe36d9fd26028ee24729866a468466132838e1c0994647d8cb67c985da0938512528993911fc7e21468466132838e0488ec23a9861611f9f261c091f511fc4be1468ea6656838e13284663b0861601981221f8824a01089a236d8d9e36f8ee635d847e5aa9099185c6166ea9ce61879cad185c616704861a6fe4617185862e7ae49a33ae85191f8c51a3b087e111eca6611e8d4a6b547e31f889a213484ca11983721468dbe5298db636781220e380664839ac606c823600d830609e81c2a5c88de3068ede4ff965267885e668449a313284666fa838d1f8c51a3ae838e132846614684ee12f84d22688e621f89ace7149c7204582128fe8ea673849a3132846610c851a2688db636f8cb26198ece8e1909932cc51a2688dbe0dc8cb242696aa48349a336d8d9e84b900662347e338489a21f89e05384db3a1809b0d268c04e084859645691027c88e1226851a775da43e75f50432c78b2e0a64e9308b8431268cc527c4437389b81ba0dc47e31809d8d12acb72a5b874d119d0422688aae3a489a206484661f889ae370924227e89d646984aaa449721469c01669796b93a4c9a2005846651249a30df904211998162688016119979e1198dc24ad49a31f889ae3a481de268939e2694e93410819211987e24698e92a44972e51851a741081921198dc20df9461410c19211987e226b904246989ea4a09f4a508528346989b627a80161199441469c016119944a410819200589ee26f92425aea22e5665043005846641091a62789689469c4664e3904327a89da522446706484661f884be5ca970d119c51a12f87e25ca89ae134846626da79e408c0163acc1925644467370846535dd006a6149bb) (ReplayFast.packedGroup 6 0x84ea3218a1a2b4a306429a0fa3144cb72938c8b62180c63144c872db8b5225184ce2524c532dd8b722db8ad22d494124838a1e83c833606b951d30fc07e9774c3b27989fe50f4bff00596f92ebcbd25cf824a6fb816127ac9ea59f89f650f49eb27a89da50e4bab2eb8baa5b94bd319d92660584b1f1c987222464adb09280412a5e48661f927d268c9a25e789d65ae4a7f8ff8a95273df2a4cc984d076c866076899d268d79e512498b14780f50edcebe139434735aa4a61364163005964e0ee8016593957a0c08016830963e262965a3df8346578964e0ed838eadc9962584964aaa78162591498b005934e59343b700589a10d1c0160d18016593801626294320ed89e627c89ce591964285496490edc0160af898a50ca0f20ed964a06fa70644b43b7005898a50ca2da584857e03a8dfa59083b6299d2864a691ea48b99022cda1550edce9a03983b5262c01626249a350c898b0df964d0d1d4e20de964d0bfc1be0d19f3e0bf939923cc0d24a547430b587a687187461d08092173957120fcb0660d448330284811abce3e1ab48371ed96a5056c1fa05643cb0f284d511ec6ee11e42db0b6966d205c7a22f447e32718f6d08fcf5a08f478f30388351d7c05ea3146b736789891acc77260846933b88a79168c426168464f1d794fd18bc01653286fa576461b1228561185c0165a0451b05d851917bc0165a4416305893b9080c75a57641ff07f9af26d8820276b45eb0249429165d1fe8b144ff00584fe5029639149c0165469635146c3ae13944ff1e3879204d44f300592c1134cc7235844cb13a895912fd3861d2447b00586c659c4467005961d106cc9662c418f53e818e4229505063c18e83094e5063d08e540841a42395020058466538882e534847a063830e53c418f2e58b0a1b58faa40680165428fea1e2a4fe349818e4ba89c226d923e53a980653b447b1ed924a4a58ea605a83be1394467005882e5348b962c286b254287b61f7441b005882e5348b962c28f7a1b5838e1aca8a654289c21ed94ea0359295104cf8e5aa440700586ee1ba9501100cc6220f43ef1fc8bed0e8c3a218685e667d43a365585ee647419768a860264941030fb93f1001c1220458b2e0b193563e3825e83d810201986b697787a200141031c687021738ee23e382c6100825e16b81160658b2e048a0f64d5aa5e026806629f864e3d080420e884121018101104c09a3b88116000841a29ea5c209943a32e1a0922368a790c5e566a82aa99099c7724274053014826676d9d9617a9bd1099c2660bc85ea6f58e666f342f376c8e6676e42677668e6676440530148e6e3a09c1a79885ea7b040531a9805217a9c1639d9c21014de5e39d9e69000c05200081170fd920d040c2c61af8266001c5a297e40031198002048800601489a2132a0c292197fa176405300189a2000851a36d8d9e36f8466132812201481020058116104a1f22c5933e30c411783081031468d9e36d8006014846697e838e00581921b9957e04d856e1e49da5014d006a1e401b2c8a04e838a11d002c87204040071c080031468eba00684661468dbe0028122014908e000a3a6001400313484ca12f851a00083a2006805242382f24138e620e3960684b811632198650bcc2f272c41170c584fe3528e0a49e912a5db81166af85ee6b6431772685ee73c40533a98519006c51a0068ea6014401b13484ca12f84661468dbe000800a0e885960c58db63678122109801a019809a9898c52426a5964b8401b109812297ca61e99d8a4a02b94964e0801a168405300083161468dc236f84be13284d20e3847a6ad96067169f6e71380523b08eba4269c527158faa23a852511ec4ca134800211e9ad60c5851a3709c9a0e39cba17b9cf27db83a239884be3b08eba7389cea00584f111ec3a200083161468dc236f8e6213284d20e384fe1859ac26af8eba42685ee6b48faa6b68c8a7db9aca30e8cda494912611e46170e8851a398a59d165ce622f68bd6625a62e6449f9e65388163b0993913ccbfe0869c4e9629cd50e8c0020c5851a3708e6213284d20e39aba3b08eba3a99c7271d9c7e7198bee7db9c6e01488ea67586f2149400b00280021468e6212f84ca13489a271d9c3e6b49c5613c82122999126454933e165400b0e8800a146980a70e9a210f5cffa42043a30028cbe000851a12f84ca134812211b82f20e882c64e543a314686ba0f58f96619400b32f800214684be13284d20e3800a11b82f200587f90bccdbe7129c666b08ea6426811672e904e23c400b048831632f82f241080090bcc4ca4cf8ef21468dc236f84ca0e3908e11b80163b9400b1468cbe36d8d9e62d4003000800a30f84be13284d20e38bee5a79606111804e961811644290d60bc81fa052c01605242f3000800a0c5851a36f812218582f2321986684b90990bcc316132800a32f83a2019846e04884d214680020e38bee5a78c3e111a586185910e4868e6233788728d282ee0bc84ca0e390ce)) (q (ReplayFast.packedGroup 6 0x3198c5e048838e6e7a96e176868a316824e3188fde3f4916683e838e6e787121378122a5b8772008803605c920e4278bc249c90c51a2c0221dc909e4298bda3f48d123438e35199dd16198e5fa00581925f4462f6ec838d18ac01658d857e5bb45ffa6d9e8916ac01626842db010a5663e382d914ec70210d413b010813a7e8412b3d38f2a04a8a79131c37e6004477064838e5c3949a56886ca56143a700595cd0c7d7363b5403f0df803d073c1ce4a7429f0628662058428304a8f6509ccbae5e5816100fd45600f945909acb56ac142631998161095c6e61bb86c65dd41db0de8119062c18a6f7415705581da637862264641db17d85f263441833598d4e1364157674992a17f98e5046c016505405b024804100fc35e2e58016504942298182be830943693f92e6831815605895f682e8ef23be8f0e8b6801650d803e5118a425148b2e93f92f646b878aa8b86c61d692fe046805a4e2914220a828e57b825603080da4e898b692d9e7e34f9d1e3239211055c15630a9445055c01650da4fe4bc922e4b98ce61e28b9605594521b59059055e69e26b8af60af80164138b2e83ea6320ce825a0a08a3e2988ef220281560cd894e05e8b7e03181da50ea546510415726b801661f809251089a295194fe52293a25da411b4e38016046837a505411b4e380160d79422046a0c250d411b005811a510938e0e387725158b960d794221d4a4fe1e286c64bc92f648b91ae8b6a5461fd948a03c9141046c0164e3838e1dc945657d94522e5835e5088752695938a0469436832828e6098ef250994fe34682561ad814361a96a9046d38e0d7a0c2508405b0059301012c016a40948d003c04a0469fee05081222dd94022dc874a2b38a42012a352046814222a8dc27fb800e4068ab61928059050c04a0508a4232da351050c04a290a3522db8b5214e411b290804a8d4811a0008141046c11a0128a428d481432db8a4e2d4889e0329886254411b003901a0128086290a35231f8a4a2938ab60ea98723da97f203c829e18a400f290800e012a3521318b6e2d4800214e400f003804a0218a428d48b762dc8b6e293814204684ea16984b262180ca1b88749046c04a290a3522938c8a003804a2908b768d481424738b722db8b520468951050c89e012400f050800e0558b52290804a8d48b6e293889e254988603285b67fb4157290804a8d48dc22dc8ed22ad81562b38059003c00e055ca429528049003cace2ad8fe2050a96e290804a8d48b723b483aa18b8a42012a3522dc8ed22b38ab63f88142a5b864653285de67e876646490c266588e2290800e627884a249a5222fa83a5050cb762dc811a2dc8b524128a42012a3522db8ace2ad826211d99ca016cfe2429404b2dd8b723148142048804a1978646055805a06099aaaaf827223d826a626427300596ad09ac4b21d2418321c8c520508122012865e19183aa055805a1fc8181098c4b27c1418367e99966829a26407826266284b262788f65e280161618bb1055cb722dd81420128646048865e2d4811a412405b050804a19181222dd8b721d2814204884b668f815666f404b050805a19281222dd8b72012811b12d8749012c11a050805a19281221778c5221c83aa6678272662818266598da66a999266f989a0c7804a23d868a57091c21bd90ee09a42730508122016864a098cb762dc92cd046c142003811a060989e1f98cdd046cb722dd8142016864a0488749016c05a67181420489a461f99a25016c272050805a4b581226678b722908b52133904a66f901e1b4405b09c818266281420488b722d4805a68c84ce0ea904a69a8c424078c8651d9f4249891260469e42631405b09c8142048887209898e601691b64498182662814204884ce68f811a79098bd098cc4e09c818266284ce2b285aa296901e3519e4262b811a44e90c20988d822398e8263c88b263e4c872938ce1060cc520604acb09c81422908a4e13384b20ea83c233894463218d2a22c8aca8998ef52b2caca2b38eb632ea69534acb722db8a4a2b28ab622e97ce3ab8d6d338c0be56c4c8716185925e446d300596d509cc14221c801609c92d6321800e62a4273337827200387e6627427329085de62699c663699aa016804a46d91c245890ee4f5827266485b666586d25994cdf0488e55321d2d6003989229698a5050cc8601a8aca2ada9f622e8cde12b814230fa26650441432dd8b6e29380be08b81420104cdf337935603c80ee5044cdf30fa9f601a8ace2ad8cde9f080f23f8862b058840618a99f9337cc8601a8a4e1388cde03184860104cdfa7d8b762b28ab622e806a2b48cde483833608ba7b1337cc861388b7601a8a4e2b480ca50a930d18ac62a641860e689462b184862a6384cdb2dd8b722928a4e1d1874a1e985d9330c58a36e4c877d88aca2ada9f622e823232180f25044c872b28ab6a7d88ba08c8c5201d817e89990e1314cb6e2d48cb62558c8631480de03ca7c1321cb6e2d48cb625584b6) (ReplayFast.packedGroup 6 0xaf83f602aa2da47787725b9838e1d480a619686c61e0a1f21ed96ea93f828e4bd83a646b80e655987f5029cb2e8b682be1dc800204880361048f8e1f687a68718dc617385ae09780a607291ce0d883ee036987d02ac2be00081221078b2e83082e60ad80aa5f181c669598320c781d200885d6115a09605f998203c81220f4ab3a209445769587ae5f18a422cb82be2f7845642e85127f99945115d7c660c81c60ad8b2e0c08bde0008f8a3f398462a4a4727f19981074c1d22f7876e95985da54b8c0e3068c2221b941d0c7c48a1eb97c60c097121d3876e2d6876102ac2e6830841e1dc82be00f8bde048900e4238f861ed97ba420851202a89960c742e70af82e6039877285a803d0b9e2da8308772048838e1d4845687a996287c909e1df870257e82e609684aa572962659996d60a396d912ac7fa2bd84aa1fd8526acd8f125038ce65acaa4e5b244ab466919e8398ce6acd967658d96fe47e94c5115e1ea00f43ef02983ed072c7a63e38b2e0af8bde2908a4655b81ca4f9441f0af87720fde16a4264007001841109ac26a603416f0e38016064958605b95a10fac19252343e7005957d0d3ce767c042ff0d383aa0bf434f1f181ba92442ff048818283787d23d185c640b416f3de8faa1b1801605b908a30d8b0a0d7959e03a948e1dd89f2857971e4aa92ba2cd8b9247a8d3a56382fe55fa96a87e95910bfc016640997e564416f005816e0c995a505bcf7a1b180163c0882e0bf959e5c3a8a637a92ae33980ea52389da270958e564816e8f586862af8ae688e97e50bfcfaa0a1ce62429426b0de8659099ca42a4e42570a1845502cc0e691c403702c80360fa82fe0488772429909a1c687121c080023ab8bda137a85e420a96e2b08aea401a71640288ca236802205f825634c93ea03a896a661425703988f248340b31dc80b1065c24693d40b300d82fe429909a3ab900e02c849a1c1810b401908102cc03642690a63ab900e00083ea0bf8ed6137810a8e5870a02c920e0488f625c49ac602d95b102cced6a17838e6e790ea09680b24838b220d340b30e390ce9cb8ed6a178bda02c8d1e095a602199410b41d90061d38b7e40240b30e39b9e84b8ed6a1781224038bda000a72e02c8cf2328825619940b309a8a7900dc3ea0bf81220e38fd63f78fd200d8eae3ae8d1633a8ece02c9b9e065a38629e988a09a807213740b300d8d163468eba0fa87121c084de02c810a7ca920d042c7121378702042a7320d0410b6b180b683e824a56c40b309380b20af82c256c9ac502cc24e48394120b495b100dc772099810a093803634883ea02c87120f984de6b180ba56c43e71c4824e0af82d213795b2621aaad042c26600d8d2233e8fd23f783ea0bf8122042a66a02c909e1c487020f981160d09fe62bb8a4aa5b988e38c9fd614083ef92684dd042c26600d8fde3f587027ca810a048824a0fd8605099c0363f582fe1dc8cfa427853a3b58115042e0fa48340370998fd23f583ea0e380360f9a126a17a98699d86620fb9d1500dd0863f48fd60fa82fe41e841e3eb90ae0c08122325853a12a810a02c8ed604884de00d9886938a49100dc0361759f3e6238a7a1409f3914ed88a1c4a12d140c1be7e2921620d441f0bf841d12ed70e27985bd107dac64fa90ad0fac122a7d43e71dc853909ac26a0f9952223492be0a843e7977a9c656b82990e8e48648341970e881950bfc2fe3188c5e3168c660fa8fde3f48d123408d0e12e8016107a5ea0e383e62fb8cc21e88dc648343e704883e61c087121c682c61af84de142955e955a04e168909e2d3a85642e441f0e381223eb909e955829a10787da2fb8dc61ee882912ee0c211de0f648343e704883e5107c50a1c484dd0fac2fe0fa841e42843eb0bf8eae1dc83e9107e85e3ab86b50f9c71281784dd0d3c01611d42ff0d3838e3178c660488c0e0bf9f262fb8c623168c060f98fde3f48d1234383ee140841e415855e4978e8612e9e2a180829a005947a60fa5e9180c38244289424978a529558dda4ec909e28a8d7e633975d12ec3a60e3860212e9eb9065c196673455f2fb842a9929d15140c38e2fb83ee43381226499cb66bd855e956851e14091363e0886e39b8e8672e850eac0455f0e383a64978e8630084bb005947a97a983e30c441f7aa860278943e71ad834f3198c5e0488c0e0bf9f263188c5a3028c0634097ce34283e600b841e0e38256090824609681221dc909a378971287a84ba60a87be5ce834e11d44bb06495750f9c3e60e382560488c0e7c98c06157a05a93d84ba2c89512813ab462d7909a51c8416199455f04884de121912e42f43e70488c0e7c983e60e38bee660801645043e7048a05a93d901665e42ff3188c5e3168c663038c0a30181220e39b9e18b85da1c4802e1a28ec63ab8d025f38d0a107855e0e39b9e1c484de0938036048a96e1c5871a1dc909a2f6a3960f98ac22a48ae265a8bc22e188de0bf93d2269468b1a286b71dc90a51a2cc0e)))) (q (q (q (ReplayFast.packedGroup 6 0x58c325778f760e9837e5098d8a1a787925f292fa41795d212995c5362c37297e4c3397e80160e9a1ea30c47f31fc87b921ad18e1d9430f018806a139410721c8bde36288ea21a81060b58f8e2cb876e0c3844a01a8825362c87210e844611388f236287bd21acbde23a81062cb82be1db843e4fe8835102c86a1028cb936cce12424848a1c5866636d8ea6367995a93880624e18b4a15885661eb9ac63878bae3f68e3636c920e0c5971138dc6922b44e1f3b08ea64fd82363f0995a56c4e133708c29080c0160804e0b11b8deb14f8665176c2c60ae85d9378c35e5b84ddb92290924ce468f1a380165a396be27092410e3de9a7ac88f6650414340b8141000c0020e3414f000814d0d8c0020d841cb00081c9336c002336415700081552ebc0022eb429f000829d09cc00209c418300081811d0c0021d043b700083b5146c0021464347000834512fc00212f4dd3000991508ac00208a4dc7000995136ec0023b44daf00093b9364c002460413f000813d125c00212545d300085d1361c0026044d83000a1d535ec0025fa4d77000978135bc0025e34d630009999353c0025dc4d4b0009749351c00252e403b000803934fc00261e4d33000934934bc0023644397000839534ac00288c43cf00083cd343c00268d4ce30009555337c0025e14cb7000997132cc00265b4c930009561323c00245c43cb00083c9322c0026fb408b00080891f4c0021f44c8700094b113ec00213e4c53000aabd313c0027d14c4300093c130dc00264d42a700082a530ac00264c4c03000992d062c0020624bf300099212fbc00236b47df00087dd2fac0027324bd3000a6992ecc0026594b73000a3412d3c0025d54b17000a19d2b9c0026eb4ad30008dd12b2c00270d4ac70009a392afc00274d4a930009cc529fc00279d4a6b0009dc5298c0027b84a5b0009049291c0026e14a3f0009ee928ac00277549a30009ef125fc0026e3494f0009d3923cc00272848ef0009e3d23ac00266748e70009ed5237c00268b47470008745236c0027b948d30009dcd21bc0027bd484b0009e7d20dc00273f48270009c69204c00277247fb0009cc11f9c0026d547bf0009d1d1eec00279e479b0009b891ddc0026d3474b00087491dcc0026df476f0009da11d4c00279c474f0009b651c6c0020c087ae1d144db00092666fb824a0a6aa5e34b44d700084d624c84d91c5c00213547130008bf11c2c002499470705c94110a0cc0630682811c0cd4230446d37ad9ec239f9ec902bc86a2bb80ae32e46cba688a791b1c4ea199468322aa54a949aab634d44e300080924f28682138442f000842d1afc7b640f46b7000849a18187d11a2c87228d46870ae82f5199c002136466321ca22518bc24e0908669181cc5e1a4460300093b5171c7824e245af71c85f276345a30008bd1098c0026fb8261139c002139455f00084e114ecb229288d95149cd7a504450327b93bd12be0028bc44ab8df84578d392c5107d84e8af43f70a490160a8405b018811e01643ef00595b90fac1d2194438f3068c0e3ff8ed10d8ddca5df9dd50d3cd12320433317684860ef80410cac0169d2431f3878a790c3e1ae38d42e79d6aac266d8e66670425f3ca8f4e29e41cb0728e865fb41cb7b98e8277241939f4a0b105bc6468ac41230308255029dde20298e8239b9efd029c34e7be40372f58811001d94223a88ee7a840030008006483400302980061dc812200d816e005800269e81ca504a0c20c381d21948a22064a31257e9295074c37a67c94de53c97da60341cb69e80165b991de5baa0c21968b1693f94124bb830e47b96ba0648e06194a37e54a419360e836a3d1416f05b8a42029800604880360e387b685aa0c249280029218ac62ba8e2638a8eb6504929603480d601b90be01aa31229f8cb295983a625f9be905bc7b64038302029908e2f780061dc812285aa0c2924924a2b482d254c8e263a98e2a3ad816e4a5a312642416f0e3812207aa44645b8f6204694929ad9445029c77242797ba005877242790a63e1800600d81920b582ca029a1265049f3604881ba06881be485883612b8e926188c91029c192005877242790a600183320ca8ad23e1900e8498002029924207281be05b8d85072c9ae51289a227b8a968c48aad029d5960008bde029990a50489ae8c49295029c1ca06f80a5072c9a214d8c39064c77205fe16a427416f06880d661340ab41ca88d001c01600140a71a38a6a1e640070e380a606480361dc816e001958656694be0009ac605f909e56a948693f92f24bd922e46b80e6a8ba5ea15b83e602a9022071ce2e94d40ab6b18b9695180a905fc0a66b180361dc816e001819256694be2e5908e3e1959e045a5ea162817ea618dee4dc80a905fc58a0e3819256186c6566875255f87821fd91aa48ba15602a416f1dc80a6426817e05b9ac505fc38e064877202995a21bb909a429959aa05a862a1d957e3ac9ac6039a5ea15b9dae27080ab03a83e9029c772) (ReplayFast.packedGroup 6 0x248c2611188d1112c20629144433ae844a1108201112d3c620988d20808447112876d110ceba1108eba4f18a9211388f1110c2021108446212475729f87ba21d88491b7c812234887629a452728980490c5e70663b40cb0328049046ca4e431403f2158049006c526005944a00f801a04681d742494fd046dac60068526005945a51281d60588972511811a13b87ae9248186874942d046c526005945a00681d6058a0de50d878a3df944a25c94462bd8b8e3cf9a7e0c090021d5a43630e85aa27cab26353804a0de8ace33d96aa04641d750485de0c0801a1498016516944a830a2da9ed94364e290620618f7e8f9934207592f211c820248b92a203c831601295ea4b1943d006c01a14990a1006c3ee0069412149801651686de4e2944a82694462e3953650d835e1b59422253830251082a60afa742005a2be61f80da037820201289eaaa446df00586de512401b5048016512801a1b7c35e0dc9421006d53614980160fb81621bb938a25394425168f76400944a0d794220c082a61b7943e01289ea87397e25118ef22ee8019253c526005945a3dd944a2c290024d992fa50f92ea3358d811b7c01651283ee50d835e50882be058a1828ea80c609682561b7469f26b89de1a748e7126848658348df005959120ad1be414446300596c90e3cc761684007001838d0ccc56211883311f6c27a2ed82566219fb5153cb26153478f40c9099003ca420039fbd1ddc266424a9c1187ccbe220401b2fb801917bcc36a038c290ffc0ea01242d30ea846e0ff988a0b444f303c8049131e41a48c861e5d443ef0fb84c600593a60df835e0de94525689962540419f06790a10fbc4f20fb4507270a3f10fbc50600583ee568895e17b94050fbc01656887760fb93a51ddd3a6141801658c804a00d89c22c18bfe1e487769bc8b462cda0e91ddd1ea47b921e4bba5462cea5711d4ca3e1fa9eb5131c0165b043ef0fb84c514ace2a403a8a23ed87b2122852a0b48d0d1cec8c61a7e39201246174cf8201141c01614145c740387b212287460c18d62420a716560852b3ed87b2a17998d141c37254f44f30058de10d0c50625343339ce89623288c6629e42d30ea9866199418f1dd852a2b2410f261834100dc18e42287b687c803600582d2830966a1b5804a4908f7a85892aa45e818e1f4859a53e810e0bfd346477418f0b4801606396e50b4c2d2005818e87a9149043c6fe04342d3422833287a87b600d8016012a27292481be1ce837a53794f2331857e299995d063c332063901a00d8faa4c280363ea801640687b640391de429a16a2ba82d20b582ca849966a3a982fe1d695b234f8162129c3be139418f063901aa2f8035063c18e0ccc3021eda28a504418f005a1ea0cc837a063433387a80161ed98ba67942ff87a84f21ed87821d441db157871602acc7237540371eda49283085ee423803606f868e1ed8f868e5908e1c481ba06f9f8a32587d23ba9f3606b900e9218b4e0cc82fe3a4820100dc5ee00d9762504403750484a617b80361d681620af8b2e3e180162f6908e1ed97ba8e5948202a882a66987ce665403717b8f86005804a185944a50d81da423944e27c87b61c497ba8e5803615185c5076c0160769449185c5ee3e18016012837e59a908e1ed87125eea396490854627e962a1e0837653e80370af8b2e3e188de2398a36143803654e8b8249a45ef00596e287a9589129c01612996e200590865b944a7005837a129908687a9505129c01687a95010aacdfa27085764dc92862cd91ea640423f1ed8302403ab2623197ba2b38a4e29297c261f8e32261878d08accc2080404b01280165a695fe0d782aa523404b012823e005822a5a395fe83083028b6a7b6597961a061837e075943a0adc0e6080423f08f95fd08ac2b608a95fe17b908e129822a17b908e0ad8162005969a5a595fe0d7837a00f948e53aa0c20dc80e6597961a0a38201129c0160d7837a00f948e60b94e90adc22a42485ed08ad5fe0d795fe523822a0aac0160dea1ea53a422b3ea801657f822a0df943908ad5fe17b822a0ad996208fc01667b422b57f85ee2c2801618582b60c8823e1298f765a5869e59f93669e8961a487a2daa7b822a45ea71e13c965e16682aa1e286951a7d0020058d823bc869e830965d1a7cf7657f8b0a005a82a4aaa0e60dc92fa58644a700596990adc032523423f005968a52399ee005968a87a82b659780165a695f6058901a08f803d0adc01687a969a5a2901a1b5878a416803e0ad96850fbc0165b8837a03a95010e9ccce27e8881080e5fa362869e0058c3257783a62f7837e0de942653584a61f6982e0fb95b636b925e7fc98264bb820247b8302400a9ba6588186571947e87488be45795c9129c01657584a636b95d1129c4a64bb92920e980160de94d60df9426362869e30c95de37d857e42c80ea56f4daf00583a60df942630c95de362869e38495c64d995c20dac36a36b4e1300583a60df94260de996253544a7)) (q (ReplayFast.packedGroup 6 0x2f8049031c0c601240df03780491ebcb1a01247ab21780491e6c85a01247572c980491abc01653c46a700596611a3c016542467f0059359190c0164d745e318ea2a1174cf1637f43872c58d6d052c86239041131228749023c08e0e1811242a90ca052453b72b85e2725419f1ff819d11bd716080444f4068d8d0dbcd22012436b14080350d9c0320fb40e703980190cfc18666142f32ef84ea0cf42ef3ff8c2e29641cb072860108ece8639a9db9083ceca083422742294fd04ec6a60bc8e6e3a09ec103ccbda3e68aed03aeaea45740ab01b80aa03a8c7e8d49fc6945a09a03c823903ac0aa01b80ea7db8c768ada51649d88a6400903a03182f62908ade14e82ba04e84dd03ac0aa94980ea3698dca36fa19aab98a422a38b220bb86aeaba868e42840eb02a806e08980ea352422701b88428b9900217440ab0d9806e0da80aa05782260dba2b602f846d0dbc06e11340ab02a8366139436b0d980aa01b8d49074c0160744367866aae60d999a2223889e949836a580a03a0b5920d0dacb1a3728da61ab83ee8018dbe50480ee02f94fe080867e4048cca9dc86c27ab4367ab9806e372a51686680aa40e836504fcc8a04f97650d9cb1a9318c8a058427f0d9a11d02ae52601b8c7e003a3527f1a5829458b1a223827e3698dbe19080aa0da91561ab9532580a03a0b5836d1abcf3a62d436b36f836a2f589d2684436b00684ce07f8dbe53f836a7ab9dae40d903a39da35a7ada9c6264436b36f836902ac01a13399a20ea898a9ec80aa07f464309f84b61339fc68d4806e31fa51696080ee02f93260f2a35a4048236068920d09fdfc68d48c7e01b864250480ee02f83d209f95b1190dfc68d4806e31fa582157941203b83d209f85ea08d462b40d931516dcb6e003894512bc0864e184ad140d0920fb436b00685020058aae30e86410adc9f62788aad0aac7aa0aa403700580350aacf9ea1785b65b190a635988161aba7ba20a8fb100dd6e60d794be0de95068b6835e52f837a541837e006803665894c500dc03618a9636530837e006837a541875601282aa0ad40370df801a0d794be0da835e52f837a541837e006996253196ae1d580365bf93668b696351d5c37a541837e03a8019145c2be98ca0fa019987d124c492145474facf98a11b7d0f6157468f4018b65193d7c2428463f0c8863307e9ac5185cb2a01245cb0f08db619945ab3198cea0c7456712f85d6010431f46f986a0c74517199871614585aa06087b215945ab1998c223058c2e4278d9e199451736aa4e113ec49219944e30059585136c016534446f20195b1113cd2a112d79a483444711b8615083c20e53f432b21c832a26c8429110cb0a2bf96cd10fc016588443b005864d10ac0165ae43e33ff8bbe29643bb0d785bd0d6ca1a012434341a909d0cfcff629643333b0909d06cd53a42740ab61a80aa580867d053c14e3a18e6a28a414f0538811063d006426414f39b8a3d041c10611383ba0d6820211181b2089823202d8326087814e0638eae978842e9a184f9063ceca28a897e9878341053cdee3b28d2e98784b2053818e10a85161f943270af8315087d1de0d783e506cc35a06c8c29071e63236c41b304184460d6844e0ee84b20718ec63ab8cb606ca63208980ea0cc41c70ee81060d681c612c815e05c8202111844e08c80ea02d912e0f88eca0128bf2087a80e0cf83ee0c98cd2237970e27088d90cfc41299584d9087ce2a3858e22295a63209d85ca426a7366148d29041c44e6b182be2f78062080801a0ee835a16aa472041805a790a7329218b2a286843a0878eae345a42e22588aa8ab90c613890760cf909a3e98b71087c8da08788d110ee7322868cbe3b2937610f8439041c2be080801a0c580c6012844a3b184420418cd20fb444b18c844a2044633087820a1d345ab00a811e0c5444f1139411136c6de34c875610f8abd113c44625a815e107920d111c35a0c3444323482061e6443f113843e20d443b212876e10e87bd0eec4420ee835a5049ac60af8062111a7b60c58b5e2e080c600d8c85111c0622f7811e0169e429cca48622588b65d39f6a43144430ee94120ee9ac60ee801a981835a18096de01882be080801a163837207284462348cca3338e660fb804a28a8b2e03188922bb83163e1a4cd0eed4fe0ee835a1108601111cac63a088e9110c23207243bb110844616a84423f5920e02d80ea05795b2471a632a7d84da00583ba59345ab110809648382ba56c44474fa8d35110c44234d822602fa70656c44433f48fde089a7060188bde05795b26138632147435b111941211094fe08084460d6858a08c8812483a706057823201895b261380be02783369e1868d111c2020d684424f194fe111823203a804a2a885aa316970680d8c9e328ab02269868d16ac58a1b744470d6a9ba6b1435b11093c6089820225aa7329388b2a36a8dce13a9ac60d694fe42982be23a844661aa26216a435b006863e163835a58b44472048826) (ReplayFast.packedGroup 6 0x5c855d054c2f2428412b22986c60268bbe13a95ea1ac92a22df830605480422b0a79502bc2420a8409b04a809a185916e229409b57a903204a835a02b86c6093816e2ec9976a5b817612185ce621871e026874d093c0ae086c4ea13940eb09392a695940af03a825203a821a57a8c7a04a835a22b88a63b88bbe13a8b6224188ca2338a7a1e6855e0b590863f38fd62cd8aee32e80ae176806a11780f50b5d0a253380f29368a8a4a9aa09094c12a2ef84ea2278955086cbbe13a8b6e003895503ad5ea40c812a0d694fe22b84ea0598176243816e03a94ce4218fd62ec997629382e60b6873d05bc1760598b762da82529599886acf82d504ad5ea2ef84ea05b8b7e094a5660c287321c886c6054a7964e183fa1d3816e57a87321b18b8208684ea4248eb6533855e249812905bd00213a816e2498906195915e2f784e60459fed195d5ea31d88460218d4503acf3a03a416f1dd821a57a8ee226b8bbe05b8a423ce8f4e2a28536abaaa0a457819e61088be195416f1dd821a57a8ee22ef84ea239829a092aa0a1428b1a05b85daacf89561b18b6e2d888c61c7a942420aa5e42848e71dd95ea2ef84ea2ae8f362cc8b6ea5b895605d88e61b18cda045a80d2ccd5ea1dd84eaac9868a05c8ae62cc855d2cdc48a1cf4b332cc920e03993552cccee22cac71e2d34ae713a8ac705c84e52aec16253f95eaaba83ee92295265338cc61818ae663e8ac6188993d1ddc21a57a897e3b18aba2938b6e1dd8bf66218ac2080850216199b52b0c0c245b4abb3ad909225f95ea13a83ee04a94ce13999762f78ab700ca5d904acee22ef84ea3d38a8a361824aa8282920a0812a622a9a1086d5ea3b889ae2ef8ab62ae8fda40c8b2a3d98b2208682527878482ac988be29e865645b897d195c16210183ee3bc94fe4288cc63ef92aa47a8ac23ed86552b0c42a259c37a1ab465700594fe21489661958dfa0de91dd086c01657a8fda3b88b2a3d98a6e0588b2210183ee40c8aba2ad8ef226b8bbe9598ac265dab2645b897e08694fe4288cc6a178fbe37b92aa4ae91ea4a48e9a2f18e952b0d5ea9598fda3b88b2a3d98a6e2b08bbe13a8b7e1cc872225586c605d98867f5a7952cad5ea40c8aba2ad8c7a1b187322b9c4ea65d84e5140ccce334850253f486f2b9886e707862273b4b271ec8d612c6d8f604487a2a824aeb0378ae9053c14e18044a705a84a52c5cc063038dce35d4aff06e80192bdd87e2994aeb03180412b7c0c60c949ef98c80ce01049a705c80191a1c61603780c61a18041148cb562de8a59086c4ea05c9949085c1ba89b420b08294fe27589ae27e89a6164821627b821a6de8e7a39a9b7683b9b5a2b7a6226d4852210f4adf2059b6a109846a4df9b45086d4fe0868e7a39c9b71086d4fe6e48e8a6de421708282166a9821a6de421753f8e7a0859a9d27dc9f610a4ad72ee8a5a3ca98892b2c92237741cf38b81cd2afcc960b74aa347783de196493f1d681611a0c66624f8715100c4021a04a9321d94fd2a3c126972468709d8685258c96253f43b713983b631682dd29fe84653f49d321794fd20dc83627443a7398858e33383a61a2a3563a6499b37093151f0c0aa01247ab38c89990b5d2a61ea410f0b587c2043aad10daea96a598369299c8c607e4a5705c84c9291c1ba9c4449312483aa9fd4a371e68aed28cc09a03f4a2f4ea91f9278d4fe21789e1131c9ae9a7922248d8ce646b896222894fe15f84c5289dc72288ddae1828811287c52653f4a1b38b94fd285c1721694a1306f8315283cdc253f4a0bac4ab523bca1aa0fb4a03068831527acc7621147ab1ea8aed278c8aa00f8049274c79a01249a700f89a526cc7ae2078a8907ec03e26740fb07e80f903fc1fa03f499307e8a2d1a2c1fa1a240f707e80f5262c1fa28c41e707e81e507ac1fa07a423707ea17d07bc1fa07b401b08d8019229c8a600648a32288019035c0d60064527149801903bc0ee00640bf02f80190ffc3fe006417305c801925fca2200649732828019258ca16006422f08b801908cc23200640d30348019070c1c200641bb06e801902ec0ba00641af06b801906dc1b600641bf06f8019068c1a2006415f057801905ac16a00640b702d8019033c0ce00641ab06a8019069c1a600648e71c788e5257cad66a245af16b88111afc3021af46b71ad8711253c01667c45d314f85d10f8c4ea0f842830a0a3a51d0c3021d048f32bf8bf9004c0121c648eb2bf8efd22ec4ea31045b72d485b521ccb922ea45a713a85a503fc87203f48b721c8b3120ec87220e484721c884522cc87234d404b22e804922bca0201248ab2838049227c89e012481f2078049229ca1e01248a32848049225c8a201240d70358049224c892012488f2238049222c88a01248773478049217cd1601240ef03b8049038c0e2012485b33f8049215ccee01248232088049210cd06012483733d804920ac896012481722a8049201c8b201247ff22b80491f9c8a601240bf))) (q (q (ReplayFast.packedGroup 6 0x58805213a821a1b780ee13c840607f40af02684ea01480ea0838bbe4228e5e02ba92103ac09a0148bbe13a81f237640af13a805208380aea03809a0a9830204540af026908a05884ea1b184e60608d5e09782a61cc872a065830213f8101026c05213a94fe02683ee04e819216480ae083aa7a054822203a86c61399f8a8238a6608f93d1088c4ea01480ae0838caa53f809a0fb813a164aa7a2ef952620789b229c804903ac4ea01480ae083819203a80032ef80020bc9c2a0bb40eb01494fe02683ee04e80ae164aa7a2ef84ea03a825e07cc81e8c240eb13a805202b820e064809a2efa48a5338e52393a27641e849d02bc22253f813a164816201484ea03a80ae2168c9627e814e5ff815502bc16208880ae53f813a064859203a8c8e0ec805213a85b6146809a2ef83e23ff81f292282a24348246465a1be11e8e5205540eb08880ae0ec813a02694fe01480ea27e885a0f881f253340eb02b94fe04e8592058809a014881276b840611e861278194ce0a081f102bc4ea088851a53f813a164816202680522ef84e602b816627e8c4e66b85ae66c881271c8c5e3b880ea188a5123d9a42e29c9bc902bc09a0648bbe13a8c4e31782663bc86c611c82221468cbe04e8162014885aaba81f29228f661a48eda08e888a15480ae062423b0fb94fe25193360e188c6178877e0b9847aa17824d07ccbbe13a825e07ca309088c09a0fb816253f80522ef84ea08086f2313911a055421b01484ea13282077fb84e5064c09a05484ea17b809a0fb81621bb84ea04e809a0fb94fe0148bbe064894623188ca08181563178c9647c86922c9420753f8212164aa79064c4ea53f805294884ea146809a31d826604e816253f805213a8156325a51207caaea225888a9228f661a48eda2bb80ae1648c8d055e7ca08ea7de76b413b01484ea285852205c809a53f81621399356a7d80e6101a521026c05204e815684f95ea3cd809a064916e03b419345b84ea295851a211409b04e815657a8f3601490862ef84ea0308b2e0648b6e2d88b7a2df88c623288ce321986a0268bbe13a83ae01082ba081419384f8bbe13a85a6251817621184f1055cbbe13a8c4e0558176977813a01490862ef84ea3ce90323f68fce3f5829a06580ae86f81922518b62081caee257820d064c66213c415701484ea22e84ca16990d20a691320208b6e2d888ca1488b2e01090b63f386620ae8a3504ec16201490862ef84ea04e815622e84ca89d90d244c9fee02080421b1824a08641572ef84ea313813a05da5de05890862ef8f3a40ca80e14281961b1a1be086413b0808162014908653f8bbe13a813a132862a89d9fee32186c62cd86e6122843a1b4413b01484ea026a80e7fb94da36e409b058805242184ea1b1870a3f5820e37f8445014d5ea3bc816204e8202081935613a84e657a813a08082d62b980520fb94fe05886f23bca8424ae8d3a4399292064aaea40c809a2ef816605d890e0558b86091a9c61a28ae9064d4fe16389ae22b81922c4814608883a5014cae604e820205895ea014809a42194fe1638fd608688ae1408bd1086c48a09342070d6897e28190920fb834a081413b2ef813a086897e351829e112ab4e45b444b0a7813a086897e45b84ea13983a305981210a7c09a04e84ea146815657a9032139829e0658bb265d4157058a5de05542e73ef92aa44f837e10a858247742d7058809a062421b08695ea04e809a2ef84ea139851a059890eaba9032058818a9778b860658122a71421b42495ea3ce813a058809a2ef9032062829a086817205d8196977a1be094c68a13c424f10e873e2fa41932ef84ea1a286628f4413b064897e53f88a60eb95ea31e805212c816202684eaa7d80e608b82520fb8406331813a0939fc20e88291094d5ea2ef84ea3ce8846255a3a22df8449064c05212c8bbe13a819225588c60b5909209442d757a84ea01484b22ef819225588c62df8b628e883ae31e809a45b80c2010a73609e95263d9aa7e3b69135094c68a084c4f245b42070df8429064c3ae01495ea31e81620268252227884684f8a6e45b8c8e11783ae12c81920bd847a0ae85ea08482066a8425357a8662227419b1858b22211416f4c88aed04ac12a322819a323405301495e904ac8d278485fa764405313a8cb20b5816e45b850e05886c631e82525498ffe3d98eda09982e605b83ae3bc812a02689ae243805228185ce6a584bd173c3ee2c4837e10a865a2148b3e9ba970d014c6c60eb8bbe3ff8d96058816e094812a02684ea53faaea944868a0149975143c2e61b18c7a094812a0eb884605b809a2ef84ea40c8fd64248fce1a294fe2318956058916e0308d966218a4e86f8053143819601442e705b82e62cb916d0b9c6c60948c7a5498ffe094812a02688b61b183ae0b6c0c212f42530b68b2209442db13a82daad1892615742db1b1825213a8bbe1d8a7960b5816624981222a242d713a855d094d16e05b424f6ff9e2e17d884905bc4ea) (ReplayFast.packedGroup 6 0x53f90a642789f22719f861538f863f8842a2448f2210387a901dc1722388162370a92201d855e083895223380421d686021ef876e2f9877215181f6921907a35740af02b89522328a790e1e07a42742ef01480a90aac8aa53f419b0a29fee039863231f80860a29fee13c8dde2118bb6030846a066800e2f782be0ce83260bd832e2a0827a048988650a88ce1578b863708daa40398b6428428b0a282ee0a482aa31f808637780aa0fb8036093837e0ff428b0aa82be0a4a3520a28c7e0218dde1eb82f50bbc2928d49a520aac2920ea82ee08082aa45b83850aac0aa31f8086377a3521bd86ce603956a21782aa4274387483829202a83aa0bb8c7e021a35237783920e183a6226909e0a4a3523d28c7e0218dde1eba0750e9c3aa08f83920e194fe080858a0e9904e42743a753f83a62799dad0e9d9a207c8f8676b86c200f81be20085110e1c85e55a908e2538202483852600d826a93f92ea44783860e9837a1b691dd0e9c26a081856e11443872bf81ba0d2c15e9c180be01042ef0a4a35231f80aa0bb42f30f78aa20de82050bbd0a64268f32383924a48342e700a8a010b6d516192a2a50b0de0a0a7c8d24079e110a6d852360418f61a818d0a4c29a9d0800e66882920b0829d0b2c9fa3339df90b0c30a0598486800855d0a7cc7e02180420b08aea86888450a6d16e0a483aa021800e05c829e0a68dc225f855e122849a12182da0b9809217a888e20587e64918eca48387b60b28a1240990c50b9c3aa05c829e0a68dc215783fe0b6c0860b6a74217a42db02480090b5d86a40190950a6c1720a499a2021800e0a6829e0249386800855e17a85c29d082a31f4920d0a7d9a20a481720068086003891e241822e5ed82a10a6c2926688086003829e2ed97b60a6890608b82a32e1841e4e180b6483429b021829a4e18092269429b0ea8172668840200380860a4829e2ed82a280082990a8c97286f88c64b493850a7c1720a499a20218c7e003884695288a602f83fe12b829a29981be483429b1578b360834293400900e0a4829e427429331f8ece0a6900240383aa668808600382a20a48dc2215899a083909a329854e14780f698c98850a9c9fe27584290a8c29a400900e0d6909d0a6cc7e021884640390020a483aa0a6829f05c897e266429b08dab0e4264293400900e42742831bb8161005c016110427f00583e909cc016496422b005822909bc016a4942670058b0d097c0165e9424f005826d091c01619b423f005865108ec016585422300596b5086c0165b3420700594dd07fc01653e41f300596e9072c0164db41b30059369064c3622368e7628f409b262809a0148a39056cd6a929855d045c1b24294113429909e1d59065026d0a6026898903cc3b213940af014807653f803605880f28e980ae33e875a07240f301d94fe03c94da4cd895a044816205d81ca04584b21d2a522184860e6f6814309283f503cc0f2044cc9604440f308380760148c0605680ae0eb81f232a85b63068c16429909e050819203c88462ed827d07cd31e429411b0468041045c05200d816213981ca05c85920458e49056c1621c280ae0588082322824a0a482a203087d902bc0ae30181760f482020448c9632b933d045d01e1899c79044c05200d816201d94fe1d6814d01dcc1a3018052044820e3838e223298caa426807625684e602b931e02185b606488462ed89522d888ce2bb90c64a987ca5ea8cdd01dc0523068c06044820e383909a32b816205693923018162044820e32b815a0148c1a383909a32a8ca616d807605c816645b8b2e04541930148756012881e4c6415b014918600d82021d6842d044cc1a0148cea33c8eae8e9909a02b93eea17827102bc206256405302680ae044805233c8219014c05213a820e026805202b811242484ea169852254984ca29b88322338b6e3298caa08681174318115044c05202680ae43790922ef84ea044815a251881e5498c4d056c0ae014809a43781121e6885642484ea148891654987ae0124113026805202b84ea05d817230190922ef908a04095ea54982661e3916e3658b22044820e33c8ca290b93ee6438201044ce223298caa0568aed02bd5ea01484ea02b811213285a6232825e27a8086139411302690922ef805213a8112083819230288ca06082662519fee9ba8115056c0162f781ee05698c9064c4ea0148112083817605c80ae2ef809a422825e27a81928fd8e5d064d032424848a0fc97be0b6916d044c17602b809a01484ea3178ffe3ab819207c860609788464cd811107cc4eaa2a4193064809a42483ee2ad8171064cc5e3ff809a424826605d816605c80ae2ef816201484ea2f7984e0c09f2a107848286f8e361c781ea2b584b244c9bea040c9ca27d40eb10a8a2e19640af02690922ef805213a80ae21088760998ffe03a8a7a0868eda05c817645b86163659ade20aa99225140af01484ea02b820e0408192a038cb2065c53e1114193040821205c41030269092)) (q (ReplayFast.packedGroup 6 0x3cf8f2e61483ee4288cc602e84e60ea822a02f40bb3e6917612984e610280420ea82d901ac17200288a625f94fe02e8202333806a00d802e16288d21d68162429909e2c58f2502ec06a02e80e6034911648340bb002897e427406b002897e427806a002812a1358bda05c84e6403848600280ba03493860108a4e11f412b00b800a25f94fe229822a0808cce234800a229897e53f8202333817208a806a2f6802e66d84e613587d624a890a1cb9ddd01ac02e002897e53f88a601a822a0808cce02fc8d21fa9db101ac00a25f90a60ea80e6002897e25c900e01a817215780be485920e1ed8b4d02fd00e045871e0a8406b4038bda0028c7201a80ba36a80be4e1847d02fe9c25bd402f04a802e05c8c92002897225f88a600d80be325813213984d60ed8c5a123a5123f585a2034840104cc00a04a80362e980bd04ac00a008817225f88a6371813a13a8f3e13983aa22c40bf00b817202f8c35042c0b627b40bf406800a0cc802e05c89b900bc00a25f802e13a90a6002897225f802e35c94fe32f89ae22984ea00d840602f842e94e922a4a48e8e10e8bda08a8daa316986a33e902e292827e3fe8fd611f87223bb40bf00d8e9e4a1929a47aa0e648ba53a477842a8b38af21f8970e0cf81f101fc66a058402f00b800a00881724c4897225f88a6139855e4b2807e0ea88b23f58dba19a871e045407f002897e25c817215792ca1398c6600b80224c48cbe229813a05890a62e6807e08a82de306a982045871e04a407f139855e4b28c6633e909e0458fd61c7a12e622402f002897e02f8ac604290a601fa9f230f800a00889722298cfa3f58fde3f4a66a0fd802e090816d042c00a25f897205c80be2b1855e4b2807e31988a60ea82de326800a05c855e25f909e121a126483a74202d804102fc00a008817225f8dc604e807b19784e5002c4221038172106817204c800a00681a201b84f5002c17225680be07d8716373970a356844a04294fe04c800a117830211d81be03380d20659f9246c822a0808cce01e9d0d11dc716356810a87180d2a078abe111445f112817207d87162738131112c7b604c41f705c895a12d871204cc17210881f604c871600397de11d413305c822e3738daa401842207d800a006809204ca3969748e3a35e8443033920d108c172106cdc208b41f705c841a41e90a641d906e53f8bda00d8422110871600397de07d80761d681621d2864a0e1920d07dc1721c5800e117822e35c94fe02f800a32f8fd63f7851e11281f6233894a2e2849e11a8229127e6fa477842a8b3970d112c1721c5800e117851e5f7822ea52806a11a8449110c172002a5d6006442305c822e106907a429906e002a2ae218987211084b61c7a85e8e184223f58445110c17208ba2ae2189872a4b81aa06d871601a8565106c4ea08b40bf106900e02f442f15f91dd106c17208b8dc210340bf0ff80be05c822e37084ea483840e1ed811502fc17208b8dc202f8a6606f83f30ff920d02fc0ee002817208080be00384ca256a0160fc90a502fc00a05c81961cf80d6139871613a9f9200d842e02f83fe1d6920e058900e12187b6110440f42790a2285813a13a8f3e1484407325a015065d5e64858c96106a0161018959002c40e13a8172370800a26e909d002c172002849e0658715127c17210384b600397de5c28746155801911dd70a1d14453039920d002c40e37084ea4298172300806a05c840e12d800e5f7847611a8dc231684521d58b2e2af995a0024477069a949114c1723168daa61a84b60f299a2003845e147970a5f7804211482db19282da527920d117cb522db8949114c1720f299a2147844b0f28042152987218ba42d110d246010440f05c822f08b8959101c00e137440347c8c960b78fd602e8ada61743f31d588350fad9ae66d8e7267043d721981b626743a702480fd0e4caae0e3c73a10a40f702582be03d4363003933d0bcc102ac0428b003828a94942ef21594fd0a2c48a1a0427f40183d5066c542199418b1c7866504fc5de04f870901ec2f209a4023227800e3518022003818a01e8ec2139419309f823e10a91de2f281f1062c192003838e377402300883ee064800e53f8cc601b828a377a29e31d886e19d8161008c00e008818a0668665062c022003807a1c54023064800e0a282ee31d8dde20e80223d28f2206287369598b2a11d42ef064800e168418b06281623d286710a2c00e3514193020819a0a2800e35181910a2c232020819a08bc00e139419b31b8ac9064c4e6199807a2a340af04c808702481e901dc1920d88e8a39e89a1003c28a06682ee021800e01da58224889262478906157920e45b897e08b909e368927d01dc28a0bb8036058819a01d920e83094f61d687b901dcc7e0a29fee11a8162066808601d94f61018f8e1538fe20e480ee377884605c8bb63c880ae37094fe27c86ea07f4393066916d01dc19a45b8c7e0a29fee117846a0bb8036109808603b80ba37788462ed8076) (ReplayFast.packedGroup 6 0x1ac02a13a805201a809602684fa03a829a1c38ffd03ac02a002819632882ee11f80bf0bc8201026c02a13a822e01496d22ef82920ea84b25f7894653685221b88749025c06a00a84ea08b822601496d26688bbe00280960a483aa5f7916e16d894653682c23658fa214898521b88c9a32882ee1ae8099025c06a13a82262ef80520028c4e08d8f5640c839602598520bb86320e78099025c49a1b1406b00a84ea0148bbe083806a0ea80963138f2e05b82d23d140970ea8e0901ac02a13a820e0898052002820201a842207a81de614829a3ff852253683c21038822174810210c406b002802a13a822e45b820e014863201a86c6111839e913406b01484ea2ef802a0a497de0b093ca9ed402b002802a05d8096080806a02f829e18c93ca03da2bd02fc00a02f80e903ec0ba05d816618c93ca1af40bf00a80fa00d800a0258202161835a24c81762f588ae33382760ae828666d8b2e3e180bd0aec45e2cb8f8603f851e66f838a314427702e80fb025805203e88ae09d91ba117427700a809608080fa22b8cce002858624399b69ba863103ec00a03ac02a025820201a835a05d848e18c93ca2b7409702580ea0a1800a45b827603e83a200a427700286322f780fa096802a025803605d8166002916e0df82be2cb821a030833a13c80420c5832e293827665d81623f9920103ec00a18c80ea00a892e05d8166002984e45b84f2030848e01083162a58a4e8a9872625e40eb0fe802a059817603080420ae829e00286320c5802e4f2409703a800a025857a0df91dd03ac02a01489320ea892e3138f3e05b8f2e177901a109802200288e203a809e03e848e38c84a612b9c7e2099c7a3508c46113886a49b44af3158382441910e46390c21808d8e350876628a44a777c9c6e77d839a31287010fec70600a435b45b800903ec21200240eb00a805205983aa0258176002829e0d68226094809a11183fa01085ba03e409b0df81f203a91dd025c09609484ad025c02a24c80520ea84fa025809a12944af00a893201483aa13e80229e298523209875129c02a24c80520ea84fa9e28095026c09a21640973988095034ce62034441b10694fd0d0ce620d0438739883850a6c29a53f449f398864d0dac36a53f40033988001124ce6212442df39882dd123ce621a24483398a611067ce6206741cf07394fd11fd0de53f41173988115082ce62082443b398843911dce62944445f39888b1112c84253f435b0d694fd10dc5aa53f41c707194fd108e82e53f41db39881d9103c5ca53f440b39891d50b4c2d253f440714a94fd100c4d253f431b0c694fd0fdce1a53f43c737494fd0edcd9253f425f398825d0e5c39653f43b339899d90e9cd9a53f424739882450d3ce6270a433f3988f190ccce6218e430739893790bee99653f42db398aa8d0b5e2fe53f42cf3989c250b0ce5a53f42a33989f890a7ca0653f4297398873d09fd08e53f42533b194fd090cec253f42373ab94fd08ace2a53f41f738994fd07ace1653f41e734694fd077ce2253f419733c94fd054ccea53f414b3988e5104cce62393412b34294fd044cd0253f40f33ae94fd02ece62427409f39890a1026c06a3b18202002868a0268d12002916e00a806a080817624b81660308b2e0108a4e0ae8306553409b00a8ec6002868a243809a9448c6602e409b04c8149025c0520ea802a24c802261481520d383e101ac06a00d800a4d1863101ac0ba109901a01a802a24c817600284b2026823628c80fe158855a025809e2e98eb640694fe1638cce66d9e0a66e829e41e937a2bb8fce425409b00a901a059800a0d687fe224916e2ba8a4e0ae90a64278bda9b6406b00a8176243892e059800a016896a79080920ae80fe0d688ae22481e60be811100ac00a00a8dce01a809a0d680f213983c60e9409b00a800a53f809a1648dce13983b231983c231e82020148cce0b08035026c06a00a8dce301809a263855d026c02204a88ae01a802a00285c607b87b684984360268f52371406b008802a373970201a800905bcf52014406b45ba7b618c402b002916e00a820205b825205b800a45b863201a8022370970215780ae9ed416f00a8202002916e036806a05b800a18c916e0658a0653fa9ba261803661f916e18ca74249281620df875a47781f26098659065c00a830863105fc2ce036804100ac00a45b86320af816e00a835a05f41730df8aa100ac16e00a8a06427800a021d16e87a863100ac00a45b863201a80221a28dc25c0a7b6109808600a801e03f416f01a802200284ea0148bbe4c497020a5a3a2ac9816e04a92de157863202b841d05bc0520088dc63cb84ea5c099a20a5848229e9312ac98bbe8e8800a42290061a2879a45b96d218590c618c40a385a97ba02881e904ec6320024133077863104ad09e42880523cf8dc5034c2d614740bf14780fd02ec48a135406b002802f0dc8631002c02e002897e53f88a601a813a13a8bbe05c80225c089568e88dc62328f52))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8f868494013002806a164820245b8012031a5e20124013004802a0b28009012c06a080802a016822e36a804a32a803e052404b0048362012406b016802a08b800202e90720a183420cc800a02682a627e8a6600f80ca0388756012807201a409b002859200080ba41c805e0cc802a18c916e66b80c20c182be03687123798aee26580ad01ccdce04b8e32292a00101ac11a078405b026801201680720598176002863261387a601a8f4611193768af406b01c802a002863201a8a0e05d87a60c0800e12c94da1d280be191aa0a05040bf01c800a18c916e0598176613805a41e800283e9099026c02a002806a283805a01c816605d86326138556066800e5f7833501ac06a01cc16605d813a6139f2901ac05a000805f41e80b9016c002059801200a800a0838dce2838daa013805a16483ea0d6830601780d202e906e246806aa4b832e078406b00a80120838a0e002805a00080f9017c02a004820e283800202e900e045405b004802a0838a0e000828602e8f86a61404b004800200a804a1d58285014c37607f404f2f680b9004c00a18c804e2838052013802a004847e3198ece0c0809a8ab807221982fa62184b201785d61d240530138236004804e28384e6000802a8ab8ae2219a1264268fd62eb9885004c04e026801201c800200a8a0e10694da01484b21c4a9a20fd909a10d93ed014c05a013800a02680120408a0e0008666014849a058806a054831d01cc3022f7800200a800e1068682245893a12696520548069004c09a0168302013802a31981123178c5a04a8c620988bae16894da2568072004800200a800a062909a17f80bd026c04e08d405b013805a08d8b5a013844a0bb809a0e9805d026c04e11289d20008c2201ad09a063a125016c04e08d804e11289d20bb80020169099017d88a1b2405b0c08bde8498ace3e49841013c05e016804e01a800202e406b0028e460a9405b002804e27e802a0168a660a9405b017805a002806a0a5871207b406b002805e016804e27e89fe00a806a0268ea24cd800e1a0409b0c2800a0c081e22dd805e0cc804e27e87de41fa072185920d01ac03e06183323258dee00a806a0d381323a8833e1028ad20f385360269f6616d8665026c77e0028592000803632f8b52477821a07c8af223a92ee0fb91460db875614c82021a88aa101ac00a1c48631017c06a013405b002804e27e89d627f802a2388392016805e025c02a00384b6256405f0138c9612282a2126813212180961ad805e01985a1025c00a27e802a2998092078405f002804e27e802a0178af501ac00a27e89d627f802a0e3405b122800a01389fa00a805a1ce93ca082405b12c848a126800a01389fa00a8c9604c82a2299805a4f4805f1f486b609285a1014c00200a85de01487ba1fe84961798c5e3f59fd223b4053177800200a805e72b862617c9eba0149e29017c5de000802a182849614e80533178051013c02a002804e0178592289405f01385dea7d40533f59fd1013c002013803605d802a002816201484ce00384b25f783aa536874a08086e21639e06204901e77f40530138cbe002805201a86661648d7205899a2000803600a88e266b881271c9dae77a8e9e315875e0179bf24a2910a339894220687ce2e88afa7768b1e52a406b000803600a800a23884c273485922049c7277f9dea407875e0179bf2781910a3f58c5e25084762068a5241140530138162668802a002893a245868216499ae204814e76b404f32f800200a800a0148d7200d806a05899a20268716025859266b9b022049dae3a7804e4a28ce603a9dea24d8912053c72e1f39dd903ac02a76b88122388c561d79bf2442894220687ce2e88afa776871e52a409b058802a00288e212d800e5f783be0ea970a1d282021b886461639bca77a9e060dd826d01ac5de01aa9f6025c02a002859271c406b00a800a1648a21014c02a08b400313a8bbe014802a0008096083806a29694da0a48dea111406b13a802a025820e000806a0148f3e5ec809d025c00201a80520258c960268f3e1249851026c4ea2ef802a296870e0f84097000806a00a84ea0148bbe002828a25185222318f3e0fb80ea0258202117858e0a9805217784ea00a88e27349c726fc9de9025c02a01484ea01a8bbe000828a25188ca14898523cf83ee03a800a109885a27e859200a84ea7348052177901a23884a677f9e0271c8d423048381000c06a00a84ea01485de406800a16480020258c9605395ea3cf83ee03a87664629102026842621689fa77f839a71c409b57a805200a84ea01a80020258c963cf809a0fb40eb0ea809b08086fa055409713a8bbe31384ea01a802a00080522ef8f3e05b985211d88ca2058945000c06a13a8bbe014802a0838096000985223281820a48945025c4ea00a820e01a800a164809a0a58096421aa7a0fb409b01a84ea2ef805238e8c4e3cf809d025ccaa329802a13a822e01a800a164816601496d20a9863266b916e18590c5) (ReplayFast.packedGroup 6 0x52582021058aa274240cb028806a10a803e003875600a806e084803a13b800e15e80a202d863266b8bde08080f62bb8f1e3e3865a2a886ce749406b000803a028800a07c87922ab806a00340b7000803a028800a07c87922ab800e26b80b60aa842a01ace060c48aa601a40b7003916e00080b6003899226b80c700083ee07580360288aae00281f200386320afa3aa031875a02f8a5e1b9821a83e812208040c700386320af83ee2cb803a13b800a058a0fa98c85160ce806605e8f8e5e840bf0008b2e028800a07c81d600d8fea2ab887200e8792003857a1d687f6466919e468a0e683191d293f8bce82e865a2a78aa63bc861e4b840b7000800e264803a028800a07c87922c480b60868a4202fa2c61da80363f98bba0d5970e45b82be87c897a8af40bf000803a028800a07c87922ab800e4ba923e008809a2c886320af80be8f28ef2ad1ab1200da72605840bf1bba1a205840b702d8002028800a07c8aae00e8792165880e2e789ae07281b2003857a1da836a2d18ff23fb8e0202f923221e920648e91e502fc0223c18f0a49391921d98a6902dc002028800a07c8aae00392e64ba8ce648f91d248ca41a23c88863bc825a025c46e058408b025881100ec03a02891dd00ec02e003400b002803a02240a30df800d026d16e003403b003924a07d87b6403803a028408b18c800f000800e022827e08983ee00d824e20b8b9616f920e2c283fe03992c6276820248986fa33491d2850a0a9022c00e01ec7b61f7404b77a87ee29840130008aae10a832a2148e0601a400f00080b6026801201e970e2ab804a061809202f80e600c83ee022821e07081a610a804227b86aa071821a003935609e9165022c00200481f201e970e02f80e608080320fb81d600d8fea012809202687962ab97d615b842a06a89ee022816102fc07a48340b701e8441026c01201e970e0ffa8b901ec002012801207c81ba477879206f842a381836a4ba90f24bb91460618aae47b863623089762aa8a9a93881be10a81f206e91de381879206b81a206183fe03b80d607f8202010856e1bd852e0ba84720968b420f2404b00481f2004804a89b800202d842a37c8aae477807a00d8fea5f5809902dc962018c01a018880201c833602bcb7e0f5407b0008aae1e781d60fb8f760268bca01e8429026ca1e00680620d2407b258801a0c3815e107404b004970e01280360758365012d20e00080125c38fea01e91de1e58aae0ff97d610a896200680e608080b601880125c3882e0fb8b2e47787de01287ca5438ce2058407b004970ea2e80e600080122ab970e1e5a8ba00c83ee026842a0ff88520ca806a37b8b2e08080ae08c80be1b386e61968162090825283d807a4b840bf00080125c3a8ba00c83ee026842a2ab83fe0ca8796214806a37b81d600d8b4a5c3865a0aca0d24baa136a7483da18640af00681061fb87ea9cf409b2588a1a29f801a235806203980b607389ee07184020f4406baae8369004c0020048a76000801208fa9ba000801201a8a86ab5818602681ba1198792381836a4bb91ee08f83fe270a2a9026c00200483b901ac002004806a06f8a7501ac962004801a018806901cc8020c5406b000823e02b8a75004c06a004896201c801a48383fe03989da04187ee025c7ea76b407301a955a01a801207084fe06d81aa258835e483821e0ff92c6487a0e60da8dee489923648f91ae01c83ee07589ee00d80e605882021d68b0101ccb0a3dd930600d879e0838cbe3ee8fc60158ef21be82821388d2a05f8201004c06a004835e237406b085806a01c896206fa70601880964b1921e0dea0e602680af02d8325026c94e081929e1e48dee0da409706f896207e8b7e235979901cc01201c83fe2594073004846210f806a01ca1c6004806a10f846201ca2be0af81d101cc0024b1921e8398792047837a1aba0c21a9807293f8b562df8d6a0d180360c692a200381d6a82ab4e533406b8308002004806a06f846210f8792068815a1a980720ff81d101ccf7e19f86422f78b922768b064b18d2690d8c1e48892262d18fe63fb830200d91e248f915e07582220fb880e015923a23e406b00080120068962287846287186a68af8f7e0af8191004c0120de920e0dc8059004c012061806a0ff401326d88c22e483fe4b1921e488922683991e248f91d201c809623f8902202880e35c82322c184e603980ce02da1fa080832632f8cd2140835e0fb803604d949a93f8a0a00484e1025c3fe4b19226474923e488a0c62148b0626d8b9203980ce02da1fa21f896e080832620288f6140835e00d8136526902a282893d01ccb0600681464b192264749222478921e47a89da2e488c28df890237b8d724d4820d001c002058879e07580aa11e800501ac45618d405b08193661a3404b15b808900ac75627840134d58411002c22a1018f92a61400304e805a0028096000802a003970a1c6400b000805a3004003000802a0168419000c00a18c80020048286)) (q (ReplayFast.packedGroup 6 0x1f7409f0d9842a00b807607c809e0ff407b00ca8b600b80aa0c8835e001801613b802e09c842a00e807a14083fd00cc032a2e40ab039820101ac06a04f92864a6a0e6476905e2a980a900cc006004802200b88a200c83ee955835e086803e030820202f8a6a1fa9da9030c02e03940b742183ed01dd086001405b47a818601d400b016800900dc4c60024007001803502cc83e00240af4b1800902ac12600240a30478009027c116002409b0418009024c4aa002408b4f78009021e782002407b038800901dc0de00240638978009013e4ee002404b0338009010e2d2002403f2038009006cb92002401300b8006002801a026803600f80aa012880e010949a955920e0398011010c04e018401b01381fa2df83f2006a7b6010407302f806f03b8201013c03e06f81c20fc800600283e600580361148202004970e2e4813242180ba04d404305a815e483a70601080ae5e6403f002804e08080be18f8322483803e0ff404f18f804e057832202c920d013c63e0c8801a07083f20d78182002803f0268089004c202056800a02680be01a9df9001c00a02d804e180901a01d80fa3558c5a034800601b8071001c06e013901a001801201b804e00f87f2002801602f809a024836e5d64077406806e013800701d80061f740732048156051406f00b806d004d01a1f787b2004406f002807202d8602406806e0288d5a03a8232201871611a817501cc0720fc800a40680b6013860201b80a2356803e01c920e05f8ef204492da48b920a4b192320869a5208c80e64d5871501bc00a02d860200f80724068c6a316817e483404f1fa901a01e875a058802e013803e01c920e1fb810a6949996121830a057806e354814d01ec00a02d860101cd01a01e8011007c06a220400b00b814a021809e0af801e03081ae0028b2209582f5002c14a03081ba05481be01c803a021809e061800a04e85060ff40c30528086a6e809d021c37a002401f00782be0b9403f406803d00bc37e00b407f1488ef23f580f60fb402f00b8632477807e002916e2cb82be021833a0bd84f209687a619687b607c801203580aa95592e667a8219021d16e01f8b2e0ce87a6080916e0af807e2cb80c2196974205cab0901fc086003405f166807d001c05e001404f0138005060c42e001417f0e1800505ec49e00141770b78005000c006000848105bc19e001407701d8005059c43a001415b117800502ac00202a41571a78005054c002119414f00081da001414b0008a75051c00600086c1050c00600084b902cc00202c413f15d800504ec0025a841334dc800504bc25e001412ba5f8005049d71a00141234f38005047d8ea001411b0ec8005045e33a00141139d88005041c2460014103885800503fd14e00140fb00082da00140a7029800503de94600140f3993800503ac00600082cd038cfca00140df9da8005036e1e600140d77fc8005034c006000a5ad033df7600140cb0a58005031ccca00140c3164800502fc58a00140bb37d800502dcd7e00140a3000a03e001409f0008779026c9de0014093279800501cc0022a1406f0008bc101accce0014053331800500fc286001403b37e800500ace9a001401715f8005004c0ba001400f0278005002c0022ab4007003916e000800e00582b602d803a15e800a001801208081e60fb909a00a83b60f1812602c402b0ea81621bb9dad004c00200380160ad80b600e857a003842613b80f208d9e02988830e94f80fe0249b6d001c00200380160ad863200e80a200281f21e4857a004816200182021b980be0fb8cd215c9dde1e98659001c00200380160ad80b600e857a2048002004816203680b600380160ad86320af803a028800a07c87922ab857a13b875a00d90027768742001a4e205e4013000800e00582b602d803a15e80a200a803e19680121b59dad004c00200380160ad803a028800a07c8792031801100fc0da03080b6003801618c803a028800a07c8792004932e61f807100ac00200380160ad803a028800a07c8792004820200a86fa031402b00080b600380160ad863200e80a200281f21e4802a19687a67a4402b000820200380160ad80b600e84ee19e83de9899d25005c00202d803a028800a07c8aae003806a26f842a00f8052026802a19680161f0803613c82020d5828e5c381620afa3aa1a1401700080a200a865a02680522ab800e01a89be10a803e02d82d62f5803a15e84ee00289d22a4844a0bb83ee080a86629e83562a88a4a5c382be2bb8fa60378016058a9f604f401708083ee32f9ade116ab1244880164ae805500ac00202680520288aae003806a26f842a00f80b60b58bd60b1802a11282ee525aa3629e402b00080b60288aae003806a26f842a014809a00a803e00287c2426402b00082c600f8bd607589d200a8f8e4b8806e14489824ca4053028800e185805101ac00203280a201a842a00f80b60b5800e18c8bde00e857a13b800a66b909a45b86160af87c22bb8a9211282ee) (ReplayFast.packedGroup 5 0x830802d004c0020dd800a004801600981821f1920d005c0020de80060008076005817a3e48f9a3dc801200783ee1bf865a0608c2e0ab80220298cbe9d792aa45e869a0f6856a0d481ba5c340170048016007803201d83ee00a805200d80020148dee1bf801a4d8809208e8e461a94037000801200780760fb86fe099865a06082ae3de802201592aa45e86961668b2500ac07200440231e180365c34013000837a000801e01d83ee1bf865a0ab8f7a00b8036004a9ea4aa917a1a5859a1f44013007865a00b803600c804200a80220208012776911610a907a477803a780402b00180020108076007865a0fb82663bc8f7a00c86fe3fd803e086802a76a403f00080061bf8bba8438a5a1eb8d7201480d900ac00201d82660fb802e00c803e01e842a00a91de019911500ac03a00a80c601b40430008076007865a0fb802e00d80421bf9bc1010c002099865a0fb804245e92aa03c810201b4043000825a3bc83ee3de82ae1bf8696128805d00dc0061e082fd007c00a483801e0098a46060401f000837a007810e004401f00080063fda32237b803201d82660fb842a00a8052007806d00ac0021bf802a4a1928e47a923e8a38061007c006002800200c80760fb86fe0998ff602f920e031801e8c8403326b8012051401f37b802a4a1929a4a391ea48b91da48f804e3f18aa6007806201e842900bc00a48340270de8001002c2e2000c00200b802601e803607f86ae0028206006809a00c84da01083ee2f897ba016921d010c00600081fe00b802601e86ae00d90860024037001800200c93461364027001800200c84da009800200c84da00b81fe02b921e47a80361a3804a1ab81be83980d6871980d00dc00602d800207f80ae48a9292489923e2c180321368faa014805660380361a3811a37b809202886ae2ac820500dc006000809a00c84da03f80274d18205000c03200180025c3809e02b8b06489923e00d83ee0148056138816e526804202280860968ef2009816100dc0064218006000970e02780ae48791ea050802e04d804a2378012008a5565268042022825a3bc807e0f984fe00d80ba01a809501fc00602780025c380ae48791ea04d804a2378012008a556526802e070807e02a400300b82be8afa71e87a81be02781460328166000875101fc006004802200f80ae48991d248f801a02f850204c812a02c9dee37b8d72213807e26a409f00b83fd01ec8a2004403300c807aa2e835e477809e19687a2))) (q (ReplayFast.packedGroup 2 0x20dd800a00080060de800e0058012483894e09a81ca5d19a720c0812e0ab8f7e1e28182477905e04892ea4bba13645196f21a6917e16683da08085b21ac92a211c849a14b984a06181625e685f2167804605a83ae0239ab9003c0120034017) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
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
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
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
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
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
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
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
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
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
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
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
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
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
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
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
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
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
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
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
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  intro h16 h22 h32 h68 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u4 := (R u68 (m.sepC 3 (by decide)) 68)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z979,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z979,Z979⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u49 Z2505 49),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u68 Z191 68),(zb 17 2 (by decide)),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1153,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1967,(zp false [9,54] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2665,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z357,(zb 41 2 (by decide)),Z357,Z357⟩,⟨Z1316,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u78 78),Z1316,Z1316⟩,⟨Z2076,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2076,Z2076⟩,⟨Z2805,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2959,(zp false [30,53,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u128 (zu 61 1 [63,53,29] (by decide)) 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1000,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1780,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk49.1.2.2.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 22 2 (by decide)),Z244,Z244⟩,⟨Z1189,(zp true [11,26,59] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1989,(zp false [17,51] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 48 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1340,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2832,(zp false [24,29,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,19] [32] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1515 93),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [7,21,59] [] 0 0 (by decide)) u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R Z1862 u4 4),(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨Z2574,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z298 u78 78),(zb 26 3 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1211,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨Z2029,(zp false [18,54] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2756 u22 22),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z499,(zb 54 5 (by decide)),Z499,Z499⟩,⟨Z1362,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨Z2201,(zp false [39,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2853,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 Z1577 32),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨(R u68 Z175 68),(m.conC 5 (by decide)),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1131,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨bk45.1.1.2.2.1,(zp false [6,30] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2637,(zp false [17,29,39] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨Z336,(zb 33 3 (by decide)),Z336,Z336⟩,⟨(R u93 Z1286 93),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2054,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z2054,Z2054⟩,⟨Z2776,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2776,Z2776⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 59 5 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1412,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u128 Z2880 128),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z927,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z927,Z927⟩,⟨Z1617,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z1617,Z1617⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z983 u81 81),(zp true [61,62] [32] 0 1 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 18 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1157,(zp true [11,19,25] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1975,(zp false [17,20] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2669,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z367 16),(zb 42 2 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1320,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨Z2082,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z2816,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1497 93),(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,24,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2965,(zp false [39,51,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1010 u4 4),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z271 u22 22),(zb 23 0 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1193,(zp true [11,37,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1993,(zp false [17,57] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,24,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 51 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1350,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨Z2155,(zp false [30,51] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2836,(zp false [24,33,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1519,(zp true [14,59,61] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 57 1 [61,49,25] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.2.1.2.1.2.2 68),(R u128 (zu 63 1 [61,59,55] (by decide)) 128),(R u68 bk65.2.1.2.1.2.2 68),(R u68 bk65.2.1.2.1.2.2 68)⟩,⟨Z1072,(zp true [7,25,59] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R u68 Z1870 68),(zp false [5,9] [40] 1 0 (by decide)),(R u68 Z1870 68),(R u68 Z1870 68)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 29 5 (by decide)),Z310,Z310⟩,⟨(R u32 Z1221 32),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2038,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z2038,Z2038⟩,⟨(R Z2760 u22 22),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z506 u78 78),(zb 55 3 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1382,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨Z2205,(zp false [53,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R Z2862 u64 64),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z883,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z883,Z883⟩,⟨(R u32 Z1581 32),(zp true [19,41,55] [] 0 0 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk45.2.2.1.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk107.2.2.2.1.1⟩⟩,⟨⟨⟨(R u68 Z179 68),(zb 5 2 (by decide)),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1141,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2648,(zp false [17,33,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z343,(zb 35 2 (by decide)),Z343,Z343⟩,⟨(R u93 Z1293 93),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2058,(zp false [24,29] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2780,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2780,Z2780⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 7 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1419 32),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨bk107.1.2.2.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk49.2.2.2.2.1,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨(R Z933 u81 81),(zp true [35,38] [32] 0 1 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1627 32),(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u128 (zu 59 1 [58,63,51] (by decide)) 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z988 u81 81),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1769,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk113.1.2.1.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 19 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1161,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1161,Z1161⟩,⟨Z1981,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1981,Z1981⟩,⟨Z2674,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R Z376 u4 4),(zb 47 1 (by decide)),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1324,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2091,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z2091,Z2091⟩,⟨Z2820,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z724,(zp true [11,26] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u93 Z1504 93),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.1.2.1.2.1.2 68),(zl 62 0 [60,58,54,46,30] (by decide)),(R u68 bk65.1.2.1.2.1.2 68),(R u68 bk65.1.2.1.2.1.2 68)⟩,⟨Z1019,(zp true [7,14,37] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z277,(zb 24 0 (by decide)),Z277,Z277⟩,⟨(R Z1197 u88 88),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2006,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z475,(zb 53 0 (by decide)),Z475,Z475⟩,⟨(R Z1354 u92 92),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2177,(zp false [33,39] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2840,(zp false [24,51,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1538,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1538,Z1538⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R u128 (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) 128),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1083 93),(zp true [7,37,38] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1877,(zp false [5,29] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z328,(zb 31 2 (by decide)),Z328,Z328⟩,⟨Z1258,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1258,Z1258⟩,⟨Z2046,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2046,Z2046⟩,⟨Z2768,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z510 u78 78),(zb 57 3 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2867,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z907,(zp true [22,26] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R u93 Z1609 93),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨(R u68 Z183 68),(zb 6 4 (by decide)),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1145 u88 88),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1943,Z1943⟩,⟨Z2653,(zp false [17,39,54] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z347,(zb 37 1 (by decide)),Z347,Z347⟩,⟨Z1308,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1308,Z1308⟩,⟨Z2062,(zp false [24,39] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2784,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z565,(m.conC 6 (by decide)),Z565,Z565⟩,⟨Z1423,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z954,(zp true [37,38] [32] 0 1 (by decide)),Z954,Z954⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2456 u64 64),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u128 (zu 61 1 [60,63,57] (by decide)) 128),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z993,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1775,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1173,(zp true [11,25,26] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1985,(zp false [17,33] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2678,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z392 68),(m.conC 10 (by decide)),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1330,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨(R Z2099 u112 112),(zp false [29,33] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2827,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z767,(zp true [11,55] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R u93 Z1509 93),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2294 u112 112),(zp false [5,33,51] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zu 57 1 [56,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u128 (zu 62 1 [63,58,54] (by decide)) 128),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1042,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1837,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z289,(zb 24 4 (by decide)),Z289,Z289⟩,⟨Z1207,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1207,Z1207⟩,⟨Z2021,(zp false [18,33] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2734,(zp false [20,29,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z485,(zb 53 4 (by decide)),Z485,Z485⟩,⟨Z1358,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1358,Z1358⟩,⟨Z2197,(zp false [33,57] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z2846,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u93 Z1554 93),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 0 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1127,(zp true [7,38,55] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u68 Z1882 68),(zp false [6,17] [40] 1 0 (by decide)),(R u68 Z1882 68),(R u68 Z1882 68)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z332,(m.conC 11 (by decide)),Z332,Z332⟩,⟨(R Z1279 u29 29),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2050,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2772,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z2772,Z2772⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z922,(zp true [22,55] [32] 0 1 (by decide)),Z922,Z922⟩,⟨(R u93 Z1613 93),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk45.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨(R u68 Z187 68),(zb 11 2 (by decide)),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1149,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1961,(zp false [9,39] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨Z2661,(zp false [17,54,57] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z351,(zb 38 4 (by decide)),Z351,Z351⟩,⟨Z1312,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1312,Z1312⟩,⟨Z2066,(zp false [24,57] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2795,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u68 Z606 68),(zb 62 4 (by decide)),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1428,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨Z2242,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2242,Z2242⟩,⟨Z2946,(zp false [29,51,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z967,(zp true [37,62] [32] 0 1 (by decide)),Z967,Z967⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,bk45.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk109.2.2.2.2.2.2,bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z980,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z980,Z980⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,26,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u68 Z192 68),(zb 17 3 (by decide)),(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1154,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1970,(zp false [9,57] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2666,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u16 Z361 16),(zb 41 3 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1317,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1317,Z1317⟩,⟨Z2078,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2078,Z2078⟩,⟨Z2807,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2960,(zp false [33,39,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z35,(zu 61 1 [57,53,29] (by decide)),Z35,Z35⟩,⟨Z1002,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1781,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zb 22 3 (by decide)),Z247,Z247⟩,⟨Z1190,(zp true [11,35,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1990,(zp false [17,53] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,39,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 48 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1341,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2833,(zp false [24,29,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z776,(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),Z776,Z776⟩,⟨(R u93 Z1516 93),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u128 (zu 63 1 [62,61,59] (by decide)) 128),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1068 u29 29),(zp true [7,22,26] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1863 u4 4),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2575,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z300,(zb 26 5 (by decide)),Z300,Z300⟩,⟨(R u32 Z1218 32),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2032,(zp false [18,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R Z2757 u22 22),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z500,(zb 55 0 (by decide)),Z500,Z500⟩,⟨Z1365,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨Z2202,(zp false [51,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2856,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u32 Z1578 32),(zp true [19,37,55] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2328 109),(zp false [6,29,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk107.2.2.2.2.1.2⟩⟩,⟨⟨⟨(R u68 Z176 68),(m.conC 10 (by decide)),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1138,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1138,Z1138⟩,⟨bk109.1.1.2.1.1,(zp false [6,33] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2645,(zp false [17,29,51] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z340,(zb 33 4 (by decide)),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2055,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2055,Z2055⟩,⟨Z2777,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(m.conC 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u32 Z1414 32),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u128 Z2883 128),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z928,(zp true [26,61] [32] 0 1 (by decide)),Z928,Z928⟩,⟨Z1618,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u81 81),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 18 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1158,(zp true [11,19,26] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1976,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1976,Z1976⟩,⟨Z2671,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u16 Z368 16),(zb 42 4 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1321,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2085,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2085,Z2085⟩,⟨Z2817,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1498 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk43.2.2.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2970,(zp false [39,53,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1011,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1011,Z1011⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u22 22),(zb 23 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1194,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1194,Z1194⟩,⟨Z1994,(zp false [17,57] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z455,(zb 51 1 (by decide)),Z455,Z455⟩,⟨Z1351,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨Z2173,(zp false [30,53] [40] 1 0 (by decide)),Z2173,Z2173⟩,⟨Z2837,(zp false [24,39,51] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1531 32),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 57 1 [61,41,25] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.2.1.1.2.2.2 68),(R u128 (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) 128),(R u68 bk65.2.1.1.2.2.2 68),(R u68 bk65.2.1.1.2.2.2 68)⟩,⟨(R u93 Z1076 93),(zp true [7,25,61] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1873 68),(zp false [5,17] [46] 0 1 (by decide)),(R u68 Z1873 68),(R u68 Z1873 68)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z320,(m.conC 5 (by decide)),Z320,Z320⟩,⟨(R Z1224 u22 22),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2041,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z2041,Z2041⟩,⟨Z2762,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z507 u78 78),(m.conC 9 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨Z2206,(zp false [53,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z904 u22 22),(zp true [19,62] [32] 0 1 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u32 Z1582 32),(zp true [19,41,59] [] 0 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨(R u68 Z180 68),(zb 5 4 (by decide)),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1142 u88 88),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2649,(zp false [17,33,54] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z344,(zb 35 3 (by decide)),Z344,Z344⟩,⟨(R u93 Z1299 93),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2059,(zp false [24,30] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2781,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2781,Z2781⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 61 2 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1420 32),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk49.2.2.2.2.2.2,(zp false [29,30,39] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨(R Z934 u81 81),(zp true [35,41] [32] 0 1 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u128 (zu 59 1 [57,63,51] (by decide)) 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z989,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1771,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 20 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1164,(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),Z1164,Z1164⟩,⟨Z1982,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1982,Z1982⟩,⟨Z2675,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z380 68),(zb 47 2 (by decide)),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1325,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2094,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2094,Z2094⟩,⟨Z2821,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z2821,Z2821⟩⟩,⟨⟨Z750,(zp true [11,35] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u93 Z1505 93),(zp true [14,35,55] [] 0 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.1.2.1.2.2.1 68),(R u128 (zu 62 1 [63,60,58] (by decide)) 128),(R u68 bk65.1.2.1.2.2.1 68),(R u68 bk65.1.2.1.2.2.1 68)⟩,⟨(R u68 Z1025 68),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z283,(zb 24 1 (by decide)),Z283,Z283⟩,⟨(R Z1198 u88 88),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2017,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2017,Z2017⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(zb 53 1 (by decide)),Z478,Z478⟩,⟨(R Z1355 u92 92),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2178,(zp false [33,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2841,(zp false [24,51,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1544 u22 22) u29 29),(zp true [19,25,59] [] 0 0 (by decide)),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R u128 (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) 128),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u93 Z1088 93),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u68 Z1878 68),(zp false [5,33] [40] 1 0 (by decide)),(R u68 Z1878 68),(R u68 Z1878 68)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z329,(zb 31 3 (by decide)),Z329,Z329⟩,⟨(R Z1275 u29 29),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2047,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),Z2047,Z2047⟩,⟨Z2769,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z511 u78 78),(m.conC 2 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1399,Z1399⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u128 Z2868 128),(R (zp false [27,33,54] [] 0 0 (by decide)) u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z908 u22 22),(zp true [22,35] [32] 0 1 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u93 Z1610 93),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩⟩,⟨⟨⟨(R u68 Z184 68),(zb 7 3 (by decide)),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1146,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z1955,(zp false [9,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2654,(zp false [17,39,57] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z348,(zb 37 3 (by decide)),Z348,Z348⟩,⟨Z1309,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1309,Z1309⟩,⟨Z2063,(zp false [24,51] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2785,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z577 16),(zb 62 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u32 Z1424 32),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z958,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z958,Z958⟩,⟨(R u32 Z1636 32),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u128 (zu 61 1 [60,63,53] (by decide)) 128),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z994,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1776,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1776,Z1776⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1185,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z1986,(zp false [17,39] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2679,(zp false [18,29,51] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 47 5 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1333,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1333,Z1333⟩,⟨(R Z2100 u112 112),(zp false [29,39] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2828,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,61] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1510 93),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.1.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 57 1 [59,61,49] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u128 (zu 62 1 [63,58,30] (by decide)) 128),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z1063 u22 22) u29 29),(zp true [7,19,61] [] 0 0 (by decide)),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1849,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z292,(zb 25 1 (by decide)),Z292,Z292⟩,⟨Z1208,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨Z2022,(zp false [18,39] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2736,(zp false [20,33,51] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z488,(zb 53 5 (by decide)),Z488,Z488⟩,⟨(R Z1359 u92 92),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2198,(zp false [39,51] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨Z2847,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1563,(zp true [19,26,59] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk43.2.2.2.2.1.2⟩⟩,⟨⟨⟨(R u68 Z172 68),(m.conC 2 (by decide)),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨(R u68 Z1883 68),(zp false [6,17] [46] 0 1 (by decide)),(R u68 Z1883 68),(R u68 Z1883 68)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z333,(zb 33 0 (by decide)),Z333,Z333⟩,⟨(R u93 Z1281 93),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2051,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2773,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z2773,Z2773⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(m.conC 8 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1409 u92 92),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u128 Z2874 128),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z923,(zp true [22,61] [32] 0 1 (by decide)),Z923,Z923⟩,⟨(R u93 Z1614 93),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk109.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 59 0 [51,43,27] (by decide))⟩⟩,⟨⟨⟨(R u68 Z188 68),(zb 14 0 (by decide)),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1150,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1962,(zp false [9,39] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨Z2662,(zp false [18,20,29] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z352,(zb 38 5 (by decide)),Z352,Z352⟩,⟨Z1313,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1313,Z1313⟩,⟨Z2067,(zp false [24,57] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2796,(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zb 62 5 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 Z1430 32),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2949,(zp false [29,51,57] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z969,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z969,Z969⟩,⟨(R (R u32 Z1647 32) u64 64),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,bk109.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.2.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z981,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z981,Z981⟩,⟨Z1731,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u68 Z193 68),(zb 17 4 (by decide)),(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1155,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1972,(zp false [17,18] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2667,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u16 Z362 16),(zb 41 4 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1318,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1318,Z1318⟩,⟨Z2079,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2079,Z2079⟩,⟨Z2809,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [7,14] [32] 0 1 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,24,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2962,(zp false [39,51,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zl 61 1 [60,57,53,45,29] (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1004,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1004,Z1004⟩,⟨Z1782,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z268 u22 22),(zb 22 4 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1191,(zp true [11,35,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1991,(zp false [17,54] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1342,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [30,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2834,(zp false [24,33,51] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1517 93),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,17,24] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z88,(R u128 (zu 63 1 [62,61,55] (by decide)) 128),Z88,Z88⟩,⟨(R u93 Z1070 93),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z308,(zb 29 2 (by decide)),Z308,Z308⟩,⟨(R u32 Z1219 32),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2034,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2034,Z2034⟩,⟨(R Z2758 u22 22),(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z501,(zb 55 1 (by decide)),Z501,Z501⟩,⟨Z1371,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1371,Z1371⟩,⟨Z2203,(zp false [51,54] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2859,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u32 Z1579 32),(zp true [19,37,61] [] 0 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,(zp false [6,29,51] [] 0 0 (by decide)),Z2329,Z2329⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨(R u68 Z177 68),(zb 5 0 (by decide)),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1139,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1139,Z1139⟩,⟨bk109.1.1.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2646,(zp false [17,29,54] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z341,(zb 33 5 (by decide)),Z341,Z341⟩,⟨Z1290,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨Z2056,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2056,Z2056⟩,⟨Z2778,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2778,Z2778⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1417,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2889 u88 88),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z930 u81 81),(zp true [26,62] [32] 0 1 (by decide)),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1623 u96 96),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.sepC 61 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z985 u81 81),(zp true [7,11,14] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.1.2.2.1,(zp false [9,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 18 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1159,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1159,Z1159⟩,⟨Z1979,(zp false [17,24] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2672,(zp false [18,24,51] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z369,(m.conC 4 (by decide)),Z369,Z369⟩,⟨Z1322,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨Z2087,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2087,Z2087⟩,⟨Z2818,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z687 16),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u93 Z1499 93),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2972,(zp false [39,54,57] [] 0 0 (by decide)),Z2972,Z2972⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1014 u4 4),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 23 2 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1195 u88 88),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1995,Z1995⟩,⟨bk113.2.2.1.1.1,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z459,(zb 51 2 (by decide)),Z459,Z459⟩,⟨Z1352,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨Z2175,(zp false [30,54] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2838,(zp false [24,39,54] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u32 Z1532 32),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.2.1.2.1.1 68),(R u128 (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) 128),(R u68 bk65.2.1.2.1.1 68),(R u68 bk65.2.1.2.1.1 68)⟩,⟨(R u93 Z1077 93),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1875,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1875,Z1875⟩,⟨bk113.2.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z321,(zb 31 0 (by decide)),Z321,Z321⟩,⟨Z1254,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2043,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2043,Z2043⟩,⟨Z2763,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z508 u78 78),(zb 55 4 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.2,(zp false [54,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2865 u64 64),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z905 u22 22),(R (zp true [21,26] [32] 0 0 (by decide)) u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1590,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1590,Z1590⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,bk107.2.2.2.2.2.2⟩⟩,⟨⟨⟨(R u68 Z181 68),(zb 5 5 (by decide)),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1143 u88 88),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk109.1.2.1.1.1,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2650,(zp false [17,39,51] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z345,(zb 35 4 (by decide)),Z345,Z345⟩,⟨(R Z1304 u81 81),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2060,(zp false [24,33] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2782,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z2782,Z2782⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 4 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1421,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z936,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z936,Z936⟩,⟨(R u32 Z1630 32),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R u128 (zu 59 1 [57,63,43] (by decide)) 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z990,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z990,Z990⟩,⟨Z1772,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 20 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1167,(zp true [11,22,26] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1983,(zp false [17,29] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2676,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩⟩,⟨⟨Z383,(zb 47 3 (by decide)),Z383,Z383⟩,⟨Z1326,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1326,Z1326⟩,⟨(R Z2096 u112 112),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2822,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2822,Z2822⟩⟩,⟨⟨Z761,(zp true [11,37] [32] 0 1 (by decide)),Z761,Z761⟩,⟨(R u93 Z1506 93),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 57 1 [56,61,41] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.1.2.1.1.2.2 68),(R u128 (zu 62 1 [63,60,54] (by decide)) 128),(R u68 bk65.1.2.1.1.2.2 68),(R u68 bk65.1.2.1.1.2.2 68)⟩,⟨(R u68 Z1031 68),(zp true [7,14,55] [] 0 0 (by decide)),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨bk107.1.2.1.1.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z285,(zb 24 2 (by decide)),Z285,Z285⟩,⟨(R Z1199 u88 88),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2018,(zp false [18,29] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z480,(zb 53 2 (by decide)),Z480,Z480⟩,⟨(R Z1356 u92 92),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2180,(zp false [33,53] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2843,(zp false [24,53,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u93 Z1550 93),(zp true [19,26,37] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,23,33] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1091 u81 81),(zp true [7,37,55] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u68 Z1879 68),(zp false [5,57] [40] 1 0 (by decide)),(R u68 Z1879 68),(R u68 Z1879 68)⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z330,(zb 31 4 (by decide)),Z330,Z330⟩,⟨(R Z1276 u29 29),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2048,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2770,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z512,(zb 59 0 (by decide)),Z512,Z512⟩,⟨Z1404,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2869,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z920,(zp true [22,37] [32] 0 1 (by decide)),Z920,Z920⟩,⟨(R u93 Z1611 93),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨(R u68 Z185 68),(zb 9 2 (by decide)),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1147 u88 88),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(zp false [9,30] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2659,(zp false [17,51,54] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z349,(zb 38 0 (by decide)),Z349,Z349⟩,⟨Z1310,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1310,Z1310⟩,⟨Z2064,(zp false [24,53] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨Z2786,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z589 u4 4),(zb 62 2 (by decide)),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u32 Z1425 32),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,20,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z959,(zp true [37,55] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk49.1.1.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R u128 (zu 61 1 [63,57,53] (by decide)) 128),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z996,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1778,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1186,(zp true [11,25,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1987,(zp false [17,39] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨Z2680,(zp false [18,29,54] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 48 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1338,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨(R Z2101 u112 112),(zp false [29,51] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2830,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1513 93),(zp true [14,41,59] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.2.1.1.1.1,(zp false [5,39,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 57 1 [59,61,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u128 (zu 62 1 [63,54,30] (by decide)) 128),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1064 u22 22) u29 29),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1858,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 26 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u32 Z1209 32),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,(zp false [18,51] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2745,(zp false [20,39,51] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨Z489,(zb 54 1 (by decide)),Z489,Z489⟩,⟨Z1360,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨Z2199,(zp false [39,53] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2850,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp true [19,35,37] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨(R u68 Z173 68),(m.conC 3 (by decide)),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(zp true [7,41,59] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1884,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1884,Z1884⟩,⟨Z2626,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z334,(zb 33 1 (by decide)),Z334,Z334⟩,⟨Z1283,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z2052,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2052,Z2052⟩,⟨Z2774,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z2774,Z2774⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u128 Z2877 128),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z924,(zp true [22,62] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1615,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),Z1615,Z1615⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R u68 Z189 68),(zb 17 0 (by decide)),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1151,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1151,Z1151⟩,⟨Z1964,(zp false [9,51] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2663,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z353,(zb 41 0 (by decide)),Z353,Z353⟩,⟨Z1314,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1314,Z1314⟩,⟨Z2068,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2068,Z2068⟩,⟨Z2797,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1431 32),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2953,(zp false [30,51,53] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z970,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z970,Z970⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,bk109.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z982,(zp true [55,62] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1742,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 17 5 (by decide)),Z194,Z194⟩,⟨Z1156,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1156,Z1156⟩,⟨Z1973,(zp false [17,18] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨Z2668,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z363,(zb 42 0 (by decide)),Z363,Z363⟩,⟨Z1319,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1319,Z1319⟩,⟨Z2081,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z2081,Z2081⟩,⟨Z2815,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2964,(zp false [39,51,54] [] 0 0 (by decide)),Z2964,Z2964⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.sepC 62 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1007,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1784,(zp true [37,38,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z270 u22 22),(zb 22 5 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1192,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1192,Z1192⟩,⟨Z1992,(zp false [17,54] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 48 5 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1343,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [30,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2835,(zp false [24,33,54] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1518 93),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u128 (zu 63 1 [62,59,55] (by decide)) 128),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1071,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1071,Z1071⟩,⟨(R u68 Z1867 68),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u68 Z1867 68),(R u68 Z1867 68)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 29 3 (by decide)),Z309,Z309⟩,⟨Z1220,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1220,Z1220⟩,⟨Z2035,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2035,Z2035⟩,⟨(R Z2759 u22 22),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z505,(zb 55 2 (by decide)),Z505,Z505⟩,⟨Z1381,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨Z2204,(zp false [51,57] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u32 Z1580 32),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨(R u68 Z178 68),(zb 5 1 (by decide)),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1140,(zp true [7,59,61] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨bk109.1.1.2.1.2,(zp false [6,54] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2647,(zp false [17,29,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z342,(zb 35 0 (by decide)),Z342,Z342⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2057,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2057,Z2057⟩,⟨Z2779,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1418 32),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z932 u81 81),(zp true [35,37] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1626 32),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R u128 (zu 59 1 [58,57,63] (by decide)) 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 61 0 [57,53,29] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z986 u81 81),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 19 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1160,(zp true [11,19,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1980,(zp false [17,24] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2673,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z373 16),(zb 47 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1323,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨Z2088,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2088,Z2088⟩,⟨Z2819,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z688,(zp true [11,22] [32] 0 1 (by decide)),Z688,Z688⟩,⟨(R u93 Z1503 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2973,(zp false [51,53,54] [] 0 0 (by decide)),Z2973,Z2973⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u68 Z1018 68),(zp true [7,14,35] [] 0 0 (by decide)),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z276,(zb 23 5 (by decide)),Z276,Z276⟩,⟨(R Z1196 u88 88),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(zp false [18,24] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.1.1,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z472,(zb 51 5 (by decide)),Z472,Z472⟩,⟨Z1353,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨Z2176,(zp false [30,57] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2839,(zp false [24,51,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1535 32),(zp true [19,22,61] [] 0 0 (by decide)),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk109.1.2.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.2.1.2.1.2.1 68),(R u128 (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112) 128),(R u68 bk65.2.1.2.1.2.1 68),(R u68 bk65.2.1.2.1.2.1 68)⟩,⟨(R u93 Z1082 93),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1876 68),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u68 Z1876 68),(R u68 Z1876 68)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z323,(zb 31 1 (by decide)),Z323,Z323⟩,⟨Z1257,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1257,Z1257⟩,⟨Z2044,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2044,Z2044⟩,⟨Z2764,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z509,(zb 57 2 (by decide)),Z509,Z509⟩,⟨Z1397,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2866 u64 64),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [21,59] [32] 0 0 (by decide)) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1591,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,bk107.2.2.2.2.2.1⟩⟩,⟨⟨⟨(R u68 Z182 68),(zb 6 0 (by decide)),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1144 u88 88),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1939,(zp false [9,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2651,(zp false [17,39,53] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z346,(zb 37 0 (by decide)),Z346,Z346⟩,⟨Z1307,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2061,(zp false [24,39] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2783,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z559,(zb 62 0 (by decide)),Z559,Z559⟩,⟨Z1422,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z941,(zp true [35,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R u128 (zu 59 1 [63,51,43] (by decide)) 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z991,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1774,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [17,18,24] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 20 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1172,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1172,Z1172⟩,⟨Z1984,(zp false [17,30] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨Z2677,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z386 68),(zb 47 4 (by decide)),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1327,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨(R Z2097 u112 112),(zp false [29,30] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2823,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z2823,Z2823⟩⟩,⟨⟨Z764,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z764,Z764⟩,⟨(R u93 Z1507 93),(zp true [14,37,55] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 57 1 [56,61,25] (by decide))⟩⟩,⟨⟨⟨(R u68 bk65.1.2.1.2.1.1 68),(R u128 (zu 62 1 [63,60,30] (by decide)) 128),(R u68 bk65.1.2.1.2.1.1 68),(R u68 bk65.1.2.1.2.1.1 68)⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [7,19,37] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1833,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z286,(zb 24 3 (by decide)),Z286,Z286⟩,⟨(R u32 Z1206 32),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,(zp false [18,30] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2731,(zp false [20,29,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z483,(zb 53 3 (by decide)),Z483,Z483⟩,⟨(R Z1357 u92 92),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2195,(zp false [33,54] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2844,(zp false [24,54,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1552 93),(zp true [19,26,41] [] 0 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1126,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨(R u68 Z1881 68),(zp false [6,9] [40] 1 0 (by decide)),(R u68 Z1881 68),(R u68 Z1881 68)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z331,(zb 31 5 (by decide)),Z331,Z331⟩,⟨Z1278,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1278,Z1278⟩,⟨Z2049,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z2049,Z2049⟩,⟨Z2771,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 59 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,9,18] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u128 Z2871 128),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z921,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z921,Z921⟩,⟨(R u93 Z1612 93),(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk45.2.1.2.1.1,(zp false [9,17,51] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zu 59 0 [58,51,27] (by decide))⟩⟩,⟨⟨⟨(R u68 Z186 68),(zb 9 3 (by decide)),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1148,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1959,(zp false [9,33] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2660,(zp false [17,51,57] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z350,(zb 38 3 (by decide)),Z350,Z350⟩,⟨Z1311,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1311,Z1311⟩,⟨Z2065,(zp false [24,54] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2787,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u68 Z593 68),(zb 62 3 (by decide)),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u32 Z1426 32),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2241 107),(zp false [5,20,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(zp false [29,39,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z960,(zp true [37,61] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R u128 (zu 61 1 [63,57,29] (by decide)) 128),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z998,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1779,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 22 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1187,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z1988,(zp false [17,51] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2681,(zp false [18,33,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 48 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1339,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2831,(zp false [24,29,39] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1514 93),(zp true [14,41,61] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.1.2.2.1.1,(zp false [5,51,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 57 1 [59,61,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 62 1 [58,54,30] (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1065 u22 22),(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1859 u4 4),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 26 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u32 Z1210 32),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,(zp false [18,53] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2748,(zp false [20,51,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z495,(m.conC 3 (by decide)),Z495,Z495⟩,⟨Z1361,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨Z2200,(zp false [39,54] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z2852,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1572,(zp true [19,37,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨(R u68 Z174 68),(zb 0 4 (by decide)),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z1890,(zp false [6,29] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2628,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z335,(zb 33 2 (by decide)),Z335,Z335⟩,⟨Z1284,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2053,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨Z2775,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z2775,Z2775⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 59 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1411 u92 92),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2878,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z926,(zp true [26,37] [32] 0 1 (by decide)),Z926,Z926⟩,⟨Z1616,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1616,Z1616⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R u68 Z190 68),(zb 17 1 (by decide)),(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1152,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1965,(zp false [9,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2664,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z356,(zb 41 1 (by decide)),Z356,Z356⟩,⟨Z1315,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2069,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2069,Z2069⟩,⟨Z2802,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2802,Z2802⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13] [16] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1432 32),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2958,(zp false [30,51,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z971,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z971,Z971⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,bk109.2.2.2.1.1⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
