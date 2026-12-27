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
private def s33624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641074869) (lf 846774590507515954) (lf 57349)) (node (lf 1026919682362613892) (lf 107212047613968) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 69823216672799) (lf 94568603975710) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 936826793187459080) (lf 1728715) (lf 1728715))) (node (node (lf 10403045515) (lf 16980549869) (lf 8781713156148537688168) (lf 10403045515)) (node (lf 11611234443) (lf 138551552344160) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 1116991671688233012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 7231889365801174908940) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 3457321) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 6641584554839210524696) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1062965520066510862) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 7010609506107596963860) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825410057) (lf 3359063) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407757334) (lf 136350985551900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 950363986925699122) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 801731996895559718) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597587) (lf 16712130791) (lf 8781695112063214223410) (lf 1597587)) (node (lf 100617059360903) (lf 86865915133980) (lf 100617059360903) (lf 100617059360903)) (node (lf 516153) (lf 1134993975838244894) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 846767993437601800) (lf 8389369885) (lf 8389369885))) (node (node (lf 112709673787525) (lf 17114783935) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884109) (lf 927820693310242832) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 954875277631717452) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 738668407435853838) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3162419) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 7822239225953552613400) (lf 16308920467) (lf 16308920467)) (node (lf 44535523155985) (lf 1004393987374891044) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 8781397866791225835556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4093878285) (lf 3260771) (lf 4093878285) (lf 4093878285)) (node (lf 66524279136297) (lf 927840484519739420) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 129756532932664) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992464) (lf 801734195918815274) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 13221798021) (lf 13872496542763149099064) (lf 936856480001851448) (lf 13221798021)) (node (lf 57727649128487) (lf 136352529055772) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 9150539916047970631720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1098976173398310920) (lf 942183) (lf 942183))) (node (node (lf 113809185431691) (lf 3252619) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123601455) (lf 810727104206766096) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724082885) (lf 116008409006088) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 738671705970737172) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371656237060) (lf 3375425) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 810734797835190300) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 1071979317867429924) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 1071946878650023972) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6509813789) (lf 3342703) (lf 6509813789) (lf 6509813789)) (node (lf 12819259547) (lf 954873077803057180) (lf 12819259547) (lf 12819259547)) (node (lf 5973385289) (lf 1071972722542493758) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 103358120001584) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 40134926016521) (lf 2072827) (lf 7674728343549600366652) (lf 40134926016521)) (node (lf 128104447402149) (lf 918841538581725238) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181895) (lf 136350985551968) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 6124985642184786214924) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842263877932630150) (lf 3457297) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 94568200765464) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 134154579509256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 1044916484390125588) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691241495) (lf 3457353) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460757) (lf 927833887449874460) (lf 134702859460757) (lf 134702859460757)) (node (lf 696403) (lf 116010422517808) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 9002857874867945439268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352291) (lf 3539321) (lf 352291) (lf 352291)) (node (lf 68723570810909) (lf 1144027563506122780) (lf 68723570810909) (lf 68723570810909)) (node (lf 761931) (lf 1099008065611399276) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 1044939574134423600) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 155655) (lf 9298276040563618513108) (lf 1062947375842525234) (lf 155655)) (node (lf 30239724199943) (lf 107212048171024) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 810734800788160542) (lf 12819226783) (lf 12819226783)) (node (lf 1663131) (lf 81367618715656) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 139104664527037) (lf 13624500363) (lf 13624500363)) (node (lf 15772016811) (lf 5829855753602429288464) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 1116992771199860790) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3260715) (lf 3288473609) (lf 3288473609)) (node (lf 63225610018867) (lf 9150341748868272947224) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 116008409235476) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 9002947938064399990804) (lf 16846250155) (lf 16846250155))) (node (node (lf 118757524684948) (lf 3440987) (lf 118757524684948) (lf 118757524684948)) (node (lf 135802505322663) (lf 819750793317302300) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 1062965522482430002) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372022478413690945710) (lf 882796790993584166) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 2483101701) (lf 17114783975) (lf 9003083062545895768114) (lf 2483101701)) (node (lf 819750800968704134) (lf 107214061027356) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 499761) (lf 783718700582027304) (lf 499761) (lf 499761)) (node (lf 138553297895628) (lf 846770192460890120) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 918813498284261508) (lf 17114833145) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877763674252) (lf 1134986279256293392) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13893197963) (lf 1144026463994642508) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 855761998687109134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3309875) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579237) (lf 7822338305145354944536) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192783) (lf 1004400584444756004) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 7231889378995314442276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 4228112399) (lf 3211625) (lf 4228112399) (lf 4228112399)) (node (lf 8120639541) (lf 1116991671687872540) (lf 8120639541) (lf 8120639541)) (node (lf 1728711) (lf 950363987596787772) (lf 1728711) (lf 1728711)) (node (lf 13577312604388730732592) (lf 936842186350592042) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 2617319431) (lf 16712114393) (lf 1044949469739221048) (lf 2617319431)) (node (lf 31339370061861) (lf 86867861594142) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 95669055127598) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 130849266139144) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810447) (lf 918813495263854608) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 122606686879752) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 7674584206371291693076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516071190661) (lf 3506497) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299813) (lf 927828389891653660) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595529) (lf 122606686961702) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 7674647265562168016932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (node (lf 12013887643) (lf 1135017065582231580) (lf 12013887643) (lf 12013887643)) (node (lf 8120967257) (lf 1044951125180874820) (lf 8120967257) (lf 8120967257)) (node (lf 16846332147) (lf 127550328602672) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 79791760605864921497911300) (lf 2056435) (lf 8781587031169715273788) (lf 79791760605864921497911300)) (node (lf 127554691580068) (lf 927851487487967304) (lf 127554691580068) (lf 127554691580068)) (node (lf 13490512007) (lf 819750796135940142) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 6272631652368769122316) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 1071952929991475342) (lf 900803493189877784) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 116007872430092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 801722101290909716) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893319) (lf 3457357) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319574676) (lf 1116985074618007580) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728659) (lf 122608163455024) (lf 1728659) (lf 1728659)) (node (lf 132507192058031) (lf 8781587017975575740452) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10773348927599102173218) (lf 3391869) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16980091053) (lf 1144030862041055260) (lf 16980091053) (lf 16980091053)) (node (lf 679963) (lf 76969035268104) (lf 679963) (lf 679963)) (node (lf 112434528969722038816768052) (lf 1044942872669356080) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 1138821) (lf 9298262528114529304756) (lf 8781496953679609561138) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 878301993096364056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 900806793335734302) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 90163174998024) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797105876965343236) (lf 14093884496544902398014) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 711647907975233552) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 8855355999663247949896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 801717703244398604) (lf 7449927751) (lf 7449927751))) (node (node (lf 82209907429028706310520840) (lf 3440943) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11289920812058490978322) (lf 954857689203769368) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8191291231262545068174) (lf 950363984912433172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 8781713109969049321492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080595979) (lf 3440993) (lf 2080595979) (lf 2080595979)) (node (lf 1107986125593821334) (lf 95663954444316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729159) (lf 116011093688376) (lf 729159) (lf 729159)) (node (lf 62129856946225) (lf 1098969576328593446) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630618117) (lf 2039929) (lf 1044938474622779448) (lf 4630618117)) (node (lf 1035927981531652230) (lf 113254932439068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 581699) (lf 9150404808059149271080) (lf 581699) (lf 581699)) (node (lf 778271) (lf 104457765781512) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 139654890193136) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349415) (lf 7527028265980833103888) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 1080980466318442580) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500754985) (lf 855761998687174670) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013756563) (lf 3424567) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 9150539907251877609496) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418185) (lf 950363985986175012) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 9002776810074652622884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 999886538786652302) (lf 3178861) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8120639513) (lf 918834384642424860) (lf 8120639513) (lf 8120639513)) (node (lf 2023647) (lf 1062965523153518652) (lf 2023647) (lf 2023647)) (node (lf 16175194345) (lf 8781496949281563050026) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11208351879) (lf 8523849851) (lf 1062977062656868408) (lf 11208351879)) (node (lf 57728185999397) (lf 136350985551939) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 1144014372453990454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 936852081955274760) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955787) (lf 3178765) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904807) (lf 954842292282884112) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 14160429064) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 8707610881700160389140) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810731505810817156) (lf 3195205) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 1116979577059786780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 950367284655325222) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574767) (lf 882795691481956388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 237585) (lf 3277173) (lf 237585) (lf 237585)) (node (lf 1126004373065187482) (lf 112156629106716) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 14564368585) (lf 1044951125986181200) (lf 14564368585) (lf 14564368585)) (node (lf 16846315699) (lf 855787287454646320) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1138699) (lf 68727329366077) (lf 8707908142365311565886) (lf 1138699)) (node (lf 1342097980609806346) (lf 927853686511222860) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8486430125394151096454) (lf 1116988373153349678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7231862344203410636812) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3309861) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189333009) (lf 83569326391320) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806735) (lf 950340894765252622) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052578913616040) (lf 9002812830075578630164) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671546503) (lf 3490127) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 98967589650460) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 127557509644336) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485263) (lf 9003083054849314373668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 139646433230876) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 882782497342062600) (lf 1827037) (lf 1827037)) (node (lf 139104664576213) (lf 1062963868517138480) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1204359) (lf 8121147447) (lf 8560226096787239862322) (lf 1204359)) (node (lf 127005338443943) (lf 1080971123154092056) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228358201) (lf 9150539910550412492830) (lf 4228358201) (lf 4228358201)) (node (lf 6241820749) (lf 1044925280483049480) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743115) (lf 17114816759) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 810727101253779472) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874766045382) (lf 1080973869248675912) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577798375) (lf 1098955282677432332) (lf 16577798375) (lf 16577798375))) (node (node (lf 114358941237388) (lf 3178801) (lf 114358941237388) (lf 114358941237388)) (node (lf 12148170899) (lf 783709904489005080) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1062965520469164052) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 747687701855387684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 3539297) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 1144009971319816220) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 116011630624824) (lf 581655) (lf 581655)) (node (lf 62129722695761) (lf 8781496947082539794470) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074117765) (lf 13872496543863466164312) (lf 1044939574134423608) (lf 11074117765)) (node (lf 22542605918217) (lf 6442737692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 8855355982071061905448) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 129749620228104) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81604190059559036492267526) (lf 16913465584) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 94567664451600) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 1117024657037197408) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 7674692289463813898254) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 3244349) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 1143997876692320280) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 1044951123033391140) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 882795691481890852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8191210140077751713934) (lf 3309933) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685041835) (lf 1116992771199516700) (lf 12685041835) (lf 12685041835)) (node (lf 2023575) (lf 1004410481794383934) (lf 2023575) (lf 2023575)) (node (lf 132507057856721) (lf 1044932977064558640) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 891803995751956615) (lf 8523833451) (lf 1099008059235991608) (lf 891803995751956615)) (node (lf 57727649128457) (lf 107214061436974) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 113261241172046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1071964470836232200) (lf 1925315) (lf 1925315))) (node (node (lf 113811198697607) (lf 3326221) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458746027) (lf 1143993478645809168) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629957) (lf 116011630624776) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899593) (lf 801722100888240148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087049461892) (lf 3342661) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 783718697226534940) (lf 134702322573477) (lf 134702322573477)) (node (lf 941365585509941392) (lf 1071972720931880998) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438094895) (lf 1098968476816965668) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 794649) (lf 3424633) (lf 794649) (lf 794649)) (node (lf 1548349) (lf 113256140750876) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1062977069569114216) (lf 14564270233) (lf 14564270233)) (node (lf 66528306159669) (lf 1062952873400696880) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 9597722763) (lf 14020088513050138345532) (lf 8707908152260916215888) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 1144026468625399884) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729259970569) (lf 918833286473154612) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 747674507715854348) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473615) (lf 3227943) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688721) (lf 1143997876691763224) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465358) (lf 950362884998135822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 936830091722686484) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 113261241024540) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 134154579509296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 882796790993518630) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 1144052852273938460) (lf 8523341871) (lf 8523341871)) (node (lf 1810587) (lf 738668406630367240) (lf 1810587) (lf 1810587)) (node (lf 139104933028053) (lf 1071984262045827120) (lf 139104933028053) (lf 139104933028053)))))) (node (node (node (node (node (lf 90117) (lf 139104664461525) (lf 882803388063350834) (lf 90117)) (node (lf 1026919682631049348) (lf 878288798419763216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 1116987276192055326) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 1098956382188716040) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 16980549821) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 139651063988320) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1135006070466150452) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 76969572433932) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473613) (lf 3162411) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 6715371531134182948888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131405666967751) (lf 1071972719321268238) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 8560136008302017871892) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268885140) (lf 3424599) (lf 10268885140) (lf 10268885140)) (node (lf 105015642841255) (lf 138550008840220) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206549) (lf 950367285460631602) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855513644349823500462) (lf 9002812839971183280166) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 873778601320824964) (lf 16712130743) (lf 9003056040948131495986) (lf 873778601320824964)) (node (lf 127005875364007) (lf 107212987154460) (lf 127005875364007) (lf 127005875364007)) (node (lf 516145) (lf 1144001175227203614) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 1044926379994693640) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 17114718399) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 954842291477118992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 9298113888429124780108) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 747675607227482126) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 3195187) (lf 3422740499) (lf 3422740499)) (node (lf 1089971177462849682) (lf 819738701508034584) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750412361) (lf 1004396186398179364) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 9002758795676143108132) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136281) (lf 954862082686615580) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 130856044576824) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510992432) (lf 8560090984400371990570) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 882795696851353733) (lf 16712130805) (lf 1044942872669356088) (lf 882795696851353733)) (node (lf 31338833174537) (lf 138551552344092) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 1080956277062631464) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 103358120001544) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060943) (lf 819734303461523472) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 116009482878984) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487591464) (lf 6567779561946705330196) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 819741997224149020) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 1098994318561935396) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167084) (lf 1098968476816900132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579601) (lf 3375473) (lf 2080579601) (lf 2080579601)) (node (lf 16845889715) (lf 109957605818396) (lf 16845889715) (lf 16845889715)) (node (lf 8120901717) (lf 1071979319612260414) (lf 8120901717) (lf 8120901717)) (node (lf 7986896947) (lf 104457765847088) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 40134926082057) (lf 17114816755) (lf 8560172059089269456956) (lf 40134926082057)) (node (lf 11342758052) (lf 107214598307894) (lf 11342758052) (lf 11342758052)) (node (lf 98531217785703672605851654) (lf 138550008840288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 6567707499954620760076) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581174410) (lf 3178773) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 783709901133414424) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 950340894631034892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 1062930883168043028) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691175943) (lf 3490121) (lf 3691175943) (lf 3691175943)) (node (lf 134702322458773) (lf 954855485616750620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 14160429104) (lf 1745107) (lf 1745107)) (node (lf 132507192090799) (lf 7674728330355460833316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 417827) (lf 3187075) (lf 417827) (lf 417827)) (node (lf 1423205656064065564) (lf 116554675683356) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1007709) (lf 1099009165123027054) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 1062953972912341040) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 548883) (lf 9298276040563618513076) (lf 1071954575231483954) (lf 548883)) (node (lf 56628540203047) (lf 107212584484888) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 819742000042917918) (lf 17114325167) (lf 17114325167)) (node (lf 2056347) (lf 846758097832804360) (lf 2056347) (lf 2056347))) (node (node (lf 7453250302387237781643) (lf 9335178535360133824700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 774702708455309328) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 1144014369366736950) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 936825693676109836) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 3309867) (lf 5435957257) (lf 5435957257)) (node (lf 11289650596080848748562) (lf 783720903363379224) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 131405532717199) (lf 950357387842568212) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 8707908119275567382548) (lf 15772246187) (lf 15772246187))) (node (node (lf 14496768150) (lf 3318163) (lf 14496768150) (lf 14496768150)) (node (lf 855784546461073558) (lf 900815587817930780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406036) (lf 1071972721737187378) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 936839987327336486) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630585349) (lf 17114783927) (lf 855787287454646328) (lf 4630585349)) (node (lf 1035927981531660455) (lf 107214597963804) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 466993) (lf 810740298346299432) (lf 466993) (lf 466993)) (node (lf 794719) (lf 882798990016725000) (lf 794719) (lf 794719))) (node (node (lf 7527046280383705464964) (lf 17114833137) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 1143993478645252112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 954876377143345230) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 936826793187737614) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3391797) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 918817893310365720) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412305) (lf 116009483042852) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 7674611236765148987428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86441664369572064459407374) (lf 3228009) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119913) (lf 1135006070465789980) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023635) (lf 950367286131720252) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 1044928579018096682) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617368583) (lf 16712016089) (lf 1062963868517138488) (lf 2617368583)) (node (lf 26940786647049) (lf 107212987695134) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 1116988376643207214) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 134148203675656) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 3227913) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 8855355968876922372112) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 14160363528) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 8560027921910960783380) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108257235077) (lf 3522881) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524299797) (lf 954849988058529820) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858284177) (lf 116009617260582) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007367613317292) (lf 8781451909986754379812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 794655) (lf 3482023) (lf 794655) (lf 794655)) (node (lf 16845791403) (lf 1144024264971190300) (lf 16845791403) (lf 16845791403)) (node (lf 6510288921) (lf 1062965523690389572) (lf 6510288921) (lf 6510288921)) (node (lf 16443662515) (lf 129749620293680) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 79791760605869319544422404) (lf 2056427) (lf 9002947960054632546364) (lf 79791760605869319544422404)) (node (lf 15570641062) (lf 954873085252239432) (lf 15570641062) (lf 15570641062)) (node (lf 15503843527) (lf 927837187193028654) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 738667307924226060) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3195173) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 918817891967795224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 950362884863918092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 6936777493816350752788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282175639) (lf 3359055) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 1134999473395925020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 116011630624816) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 9002947946860493013028) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10773348921001831055364) (lf 3416479) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 139100905971885) (lf 131948912312348) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007691) (lf 76969572139016) (lf 1007691) (lf 1007691)) (node (lf 139104933028083) (lf 1062957271447273520) (lf 139104933028083) (lf 139104933028083))))) (node (node (node (node (lf 1204357) (lf 9298276040562678857908) (lf 9002857882564526833714) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 900827138058944536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 918821191845249054) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 801730896981164040) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797112474236461066) (lf 14093884496544365527102) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 130303739125925) (lf 756683904920027152) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211819716) (lf 927851480844189768) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927719) (lf 8560090967907697573900) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 3457327) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 94568201322520) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297806) (lf 950367283447365652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722712141) (lf 9003074038853966594068) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671579283) (lf 3473761) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220062870) (lf 1080959575597105180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 122608163455032) (lf 974937) (lf 974937)) (node (lf 62129856913489) (lf 7231970444888118886438) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 66528440295481) (lf 1062952873400696888) (lf 4630683653)) (node (lf 1384489) (lf 113254932701212) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 107756703318024) (lf 1827023) (lf 1827023))) (node (node (lf 43432789811215) (lf 17047716088) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994347) (lf 756683908678221840) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 1117009263874277460) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642341) (lf 882783596854050830) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 1080947480969609240) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 950367284521107492) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091597) (lf 801730896981262372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 999903581552459926) (lf 3195245) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819341491) (lf 927841584031383580) (lf 12819341491) (lf 12819341491)) (node (lf 1826967) (lf 1071972722408276028) (lf 1826967) (lf 1826967)) (node (lf 132507192074449) (lf 97860293378096) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13355835527) (lf 8389615731) (lf 1071984262045827128) (lf 13355835527)) (node (lf 57727112224777) (lf 878301994572759086) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 954875282731991116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1044938474622779400) (lf 1990887) (lf 1990887))) (node (node (lf 113811198697611) (lf 3195149) (lf 113811198697611) (lf 113811198697611)) (node (lf 96218744414351) (lf 1080943082923098128) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 14965735432) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 6567806583544469602324) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 954846693886673028) (lf 3227973) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 1134993975837704220) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178579089) (lf 950373881725190182) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856700463) (lf 936838887815708708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6509797393) (lf 3252619) (lf 6509797393) (lf 6509797393)) (node (lf 1126004373065121946) (lf 1135019264605519900) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16711885013) (lf 1062965524495695952) (lf 16711885013) (lf 16711885013)) (node (lf 9224480056519836713138) (lf 882808885621522480) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006739467) (lf 68727329235005) (lf 8781695118660283990078) (lf 1006739467)) (node (lf 1342130966160039970) (lf 112163273048140) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1646665) (lf 819754094670823476) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973577) (lf 3326245) (lf 1140973577) (lf 1140973577)) (node (lf 62125695688745) (lf 1080947480969052184) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197523471) (lf 950349690858405902) (lf 61028197523471) (lf 61028197523471)) (node (lf 1925227) (lf 846758097833099284) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3539279) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 100067101294620) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 127558314950704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485231) (lf 91263223595046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95119098552453) (lf 3383707) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 1135039055815114780) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 936825693675814920) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 1071971067906097200) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1597575) (lf 8523800631) (lf 8781587025672157134898) (lf 1597575)) (node (lf 100616656707719) (lf 1135014318682636312) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228358193) (lf 9298113863140357341214) (lf 4228358193) (lf 4228358193)) (node (lf 8389369941) (lf 1071946878649925640) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787531) (lf 17114816751) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 819734300642738192) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874766045380) (lf 1117002666804510792) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638257863) (lf 7674692288364302270476) (lf 15638257863) (lf 15638257863))) (node (node (lf 114358941237388) (lf 3211569) (lf 114358941237388) (lf 114358941237388)) (node (lf 16308936883) (lf 6715425574329711493144) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 1071972719723921428) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408036) (lf 6936723459416915230756) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269899) (lf 3162467) (lf 1269899) (lf 1269899)) (node (lf 3825655833) (lf 819754091852234780) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 116012436029496) (lf 974871) (lf 974871)) (node (lf 62129722695729) (lf 8781532975879558823974) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221601413) (lf 13872496543863466164280) (lf 1062953972912341048) (lf 13221601413)) (node (lf 57727112241189) (lf 6442999836) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 9298077839840896450600) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 130849266073608) (lf 843877) (lf 843877))) (node (node (lf 81605370723237347941498886) (lf 3162371) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 1080958478233501712) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 1135043453861691488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 8781496933888400261134) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 756691601501437980) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 1044957720103157796) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 936838887815643172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080612377) (lf 3342701) (lf 2080612377) (lf 2080612377)) (node (lf 12685041819) (lf 1144014369366392860) (lf 12685041819) (lf 12685041819)) (node (lf 9076798002143725928598) (lf 950373883335802942) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16175177937) (lf 1062947375842476080) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 22541666164743) (lf 17114833147) (lf 1099009158747635768) (lf 22541666164743)) (node (lf 57728185999369) (lf 1080971124630487086) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 116559776055380) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 639588116121894924) (lf 1990851) (lf 1990851))) (node (node (lf 113811198828687) (lf 3162383) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971407) (lf 9298239956233342550032) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 116012436029448) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 81367618945044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087250813060) (lf 3342663) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573461) (lf 819747494782369820) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080978823360118928) (lf 1098994318696153126) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110621361578709332567834670) (lf 7674692301558441803812) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 794641) (lf 3449251) (lf 794641) (lf 794641)) (node (lf 4094074909) (lf 1080977167783411740) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 1071984268823871592) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867093) (lf 1071960072789655600) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10403029131) (lf 14020088509751603462204) (lf 8781695128555888640080) (lf 10403029131)) (node (lf 11745468587) (lf 113262784675918) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 927840485727911988) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 7231871351402665394188) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 3309863) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 774706007527112728) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 950363984509779982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 1044916484390191124) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893641) (lf 3473749) (lf 1677893641) (lf 1677893641)) (node (lf 93694038668630720082395158) (lf 116559775957020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 116010422566962) (lf 134704738771141) (lf 134704738771141)) (node (lf 131407143362735) (lf 936839987327270950) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 99517413499013) (lf 3506559) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 756691605259616286) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 78068546912264) (lf 1827019) (lf 1827019)) (node (lf 139104933028021) (lf 1099005860212703280) (lf 139104933028021) (lf 139104933028021)))))) (node (node (node (node (node (lf 155653) (lf 139104664461493) (lf 936846584397103154) (lf 155653)) (node (lf 1368103) (lf 79171279937552) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 1144008873956327454) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 765693303332175880) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 16980484285) (lf 13624270987) (lf 13624270987)) (node (lf 129204227498123) (lf 1144052856904466556) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 1144013269855109172) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 846753699786522636) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957261) (lf 3195179) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 7822176175558769311768) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 950349691261059092) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 9002857866071852417044) (lf 16040943819) (lf 16040943819))) (node (node (lf 118757524684948) (lf 3473751) (lf 118757524684948) (lf 118757524684948)) (node (lf 105015642841239) (lf 139649520484380) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 950373882530496562) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762365821102) (lf 846767993437749286) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1089541) (lf 17114783987) (lf 8781713126461723738162) (lf 1089541)) (node (lf 127005338427527) (lf 92363473354780) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094107697) (lf 9298275992726942973982) (lf 4094107697) (lf 4094107697)) (node (lf 16980353237) (lf 1071947978161569800) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835717) (lf 140204310388927) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 79171279880208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1080976068271931468) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 6936741461720796839950) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422773267) (lf 3227955) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 122606552743972) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 6567806592340562624548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 33537050976269) (lf 3342691) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639465) (lf 98962489376796) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 134154579509304) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510795824) (lf 9002812842170206535722) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1105927) (lf 16712130793) (lf 1062957271447273528) (lf 1105927)) (node (lf 57728185999399) (lf 139651063988252) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1116985074618466344) (lf 112713432342661) (lf 112713432342661)) (node (lf 942147) (lf 114354578456584) (lf 942147) (lf 942147))) (node (node (lf 96216999387271) (lf 3293443) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 900799096754339856) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 122606552645640) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205353373736) (lf 738671706507608084) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 900806791724777500) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595533) (lf 1099000915631702052) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 801730897383931940) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253977) (lf 3408241) (lf 253977) (lf 253977)) (node (lf 12819194011) (lf 1080973869248479260) (lf 12819194011) (lf 12819194011)) (node (lf 5973385241) (lf 1098994320306765886) (lf 5973385241) (lf 5973385241)) (node (lf 8255332403) (lf 107756703383600) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 79790579942186610048679940) (lf 17114816747) (lf 8781532987974186729532) (lf 79790579942186610048679940)) (node (lf 127554691580068) (lf 1135014320695902262) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893181639) (lf 139649520484448) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 666609714423037964) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581174406) (lf 3277077) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855780147877691534) (lf 810731499300290584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 1004392886252634124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 1071938082557001748) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3375437) (lf 10268893331) (lf 10268893331)) (node (lf 846776247694688404) (lf 92365419511836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 14965735472) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 8781532974780047196196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 1080980466318344220) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 639588113840177160) (lf 680011) (lf 680011)) (node (lf 68727329169461) (lf 1071961172301299760) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276040563618382004) (lf 1098976173398360114) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 878294296514854936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325151) (lf 9150404802561591132190) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 1098959680723648520) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1155085) (lf 2089087) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438154) (lf 684626314640162832) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 7600977402648716738632) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1044912086343614476) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3326251) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920813158069854242) (lf 819749700382408728) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405532684431) (lf 116008409301012) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 8781695095570539806740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14496768148) (lf 3375457) (lf 14496768148) (lf 14496768148)) (node (lf 1107989974220161190) (lf 918829986595848220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9002984002601856041108) (lf 1098994319501459506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 1044926379994841126) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1409392645) (lf 16577781943) (lf 882808885621522488) (lf 1409392645)) (node (lf 1035923583082487942) (lf 109964249595932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1441185969646010416) (lf 9150395800859894513704) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 778319) (lf 3758489608) (lf 778319) (lf 778319))) (node (node (lf 918828891447050372) (lf 17114800369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 711647912404434960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8634004080183119200394) (lf 1080977167783559246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 1098956382188994574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 64325255864371) (lf 927825092565123096) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434513) (lf 122606552809508) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 8560054952304818077732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 105014032031887) (lf 3309929) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825541145) (lf 1144013269854748700) (lf 3825541145) (lf 3825541145)) (node (lf 1728663) (lf 950373883201585212) (lf 1728663) (lf 1728663)) (node (lf 16175194349) (lf 1098971775351849002) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4765048839) (lf 1121531563521933528) (lf 1071971067906097208) (lf 4765048839)) (node (lf 57727649128485) (lf 100067101401142) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 98967590010932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 855787287454646280) (lf 1990885) (lf 1990885))) (node (node (lf 113811198713999) (lf 3293449) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 927820694518611984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 14965669896) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 9002749779680795328532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 86867861291036) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595473) (lf 950362886608748582) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 9002812838871671652388) (lf 1957999) (lf 1957999))) (node (node (lf 237593) (lf 3506545) (lf 237593) (lf 237593)) (node (lf 855787295240175770) (lf 927853678659469340) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120901705) (lf 1071972722945146948) (lf 8120901705) (lf 8120901705)) (node (lf 16846348531) (lf 130849266139184) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 79791760605869320014209030) (lf 2072701) (lf 8781695117560772362300) (lf 79791760605869320014209030)) (node (lf 15570641060) (lf 109964249792584) (lf 15570641060) (lf 15570641060)) (node (lf 13893165191) (lf 954858784957300782) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 6567779557548658819084) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973581) (lf 3227941) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664227982) (lf 927825091356753944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 950367282910494732) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 7674647256766074994708) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3408207) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1144006672784883740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 116012436029488) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 8781695104366632828964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88255274414891845003001860) (lf 3441021) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150149804) (lf 136347495694364) (lf 138551150149804) (lf 138551150149804)) (node (lf 1007643) (lf 846753699786227720) (lf 1007643) (lf 1007643)) (node (lf 136905641320661) (lf 1071964470836232240) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1597573) (lf 2023543) (lf 8560172053591711318066) (lf 1597573)) (node (lf 100617059377319) (lf 918841536568459288) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551768223) (lf 927828391100006430) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389402717) (lf 90163711868936) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797112474035109892) (lf 14093884494345342271550) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915460059277) (lf 94567663894544) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249747652) (lf 8855365006862502707272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731948684) (lf 3506479) (lf 9731948684) (lf 9731948684)) (node (lf 100617462112403) (lf 1080958478770372632) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 950373880517230612) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930661) (lf 747687701318516772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671579275) (lf 3490145) (lf 10671579275) (lf 10671579275)) (node (lf 3825655861) (lf 1116988373152940060) (lf 3825655861) (lf 3825655861)) (node (lf 729111) (lf 116011227922488) (lf 729111) (lf 729111)) (node (lf 62129856913457) (lf 7674692302657953431590) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630814725) (lf 66528306077753) (lf 1071960072789655608) (lf 4630814725)) (node (lf 26940786663461) (lf 113262784528412) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 114354578391048) (lf 2089183) (lf 2089183))) (node (node (lf 43433863553039) (lf 17047716080) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349391) (lf 8855193839290336739344) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1135023662652194900) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 936826793187803150) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1116976278525444120) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 950373881590972452) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 90163711967268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 999903581552459918) (lf 3244397) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819341483) (lf 954863182198259740) (lf 12819341483) (lf 12819341483)) (node (lf 2023623) (lf 1098994320172548156) (lf 2023623) (lf 2023623)) (node (lf 16175194321) (lf 846774590507466800) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 11208417415) (lf 8389615723) (lf 1099005860212703288) (lf 11208417415)) (node (lf 31339370061833) (lf 900827139535339566) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 1080976072298594380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1071960072789655560) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3244301) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971431) (lf 1116971880478933008) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 116011093688328) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 765693304271880212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087250813074) (lf 3260741) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460787) (lf 1144001175226662940) (lf 134702859460787) (lf 134702859460787)) (node (lf 132505178546321) (lf 1044951123167608870) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438324271) (lf 1044925280483213348) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 794653) (lf 3375481) (lf 794653) (lf 794653)) (node (lf 1126003272882405530) (lf 1144026463994478620) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 14564368537) (lf 1071972723750453328) (lf 14564368537) (lf 14564368537)) (node (lf 2007157) (lf 936852081955274800) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2885787659) (lf 14020088513050675347516) (lf 8781713133058793504830) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1080976073842098252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 9150404814656219037748) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3162407) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 1116976278524887064) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 1004392886386851854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 855765297222058004) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3375445) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 109962706092060) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 129756532932656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407411798191) (lf 846767993437683750) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 125905692598437) (lf 3408255) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 1144046255204073500) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 1044912086343319560) (lf 1810635) (lf 1810635)) (node (lf 134706483601589) (lf 1098992666072973360) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204363) (lf 16712130803) (lf 9002947954557074407474) (lf 1204363)) (node (lf 127005875314855) (lf 1144021517937393688) (lf 127005875314855) (lf 127005875314855)) (node (lf 516157) (lf 1080950779504492574) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 91262686642184) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 17114816703) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 900799095143366672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 927853679867445324) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 7674728317161321299980) (lf 15638257831) (lf 15638257831))) (node (node (lf 13959831694) (lf 3244337) (lf 13959831694) (lf 13959831694)) (node (lf 12282388627) (lf 810731502253277208) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 1098994317488193556) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 7674593222366639472676) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1946329101) (lf 3195235) (lf 1946329101) (lf 1946329101)) (node (lf 8120639543) (lf 900818886352863260) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 127557509644344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722499121) (lf 8781587019075087368230) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11074183301) (lf 13872496543863466033208) (lf 1071961172301299768) (lf 11074183301)) (node (lf 31339370061863) (lf 13087014940) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 954855486422417448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 134148203610120) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 6715398548333900709904) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 1144050653250650208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820872) (lf 7674728318260832927758) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83417800140907063963435012) (lf 3326269) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 94568603435036) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750363153) (lf 1062965521542905892) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 1044925280483147812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080612369) (lf 3211631) (lf 2080612369) (lf 2080612369)) (node (lf 16845873331) (lf 918844280247222300) (lf 16845873331) (lf 16845873331)) (node (lf 1777753) (lf 1044951124778221630) (lf 1777753) (lf 1777753)) (node (lf 16175145169) (lf 1071954575231434800) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 22541666230281) (lf 16980599027) (lf 8560145037491505184828) (lf 22541666230281)) (node (lf 89464347826477860678582308) (lf 1135014320159031342) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5302198343) (lf 1080980470345105492) (lf 5302198343) (lf 5302198343)) (node (lf 1089999768121016514) (lf 7010402336126691033100) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 6420178585566483398790) (lf 3211535) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 711652306021744664) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 127557509644296) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 846758097833033748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 900812289282998300) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360086160) (lf 116009885630506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 110620845065368920025317422) (lf 8560136017098110894116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 303139) (lf 3473785) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 1117005965339246620) (lf 8389107765) (lf 8389107765)) (node (lf 1117012018828214424) (lf 1099005866588143720) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 68727597867061) (lf 882809985133166640) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11476770955) (lf 16980599029) (lf 8781713142954398154832) (lf 11476770955)) (node (lf 96218878664843) (lf 116561319559252) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877828) (lf 954862083492184116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8781397853597086302220) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 3326247) (lf 1140957193) (lf 1140957193)) (node (lf 7583703081) (lf 711652310450946072) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 950367283044712462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 1062930883168108564) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410069) (lf 3490133) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 11543511068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 122607492333618) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773255855) (lf 1044926379994775590) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 125906229502117) (lf 3539327) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638307647519) (lf 783720903766032414) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 846754799297871880) (lf 2056415) (lf 2056415)) (node (lf 136905641205973) (lf 1071986461069115440) (lf 136905641205973) (lf 136905641205973)))))) (node (node (node (node (node (lf 90119) (lf 139104664330421) (lf 1044932977064607794) (lf 90119)) (node (lf 30239724216359) (lf 79171280199696) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 783713203023888414) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 801722100888010760) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 16980353213) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 684626310076760080) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 918834385984782390) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 855760899175481356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398541) (lf 3244331) (lf 44533509398541) (lf 44533509398541)) (node (lf 30240126951443) (lf 756688306724732952) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532717255) (lf 950350790772703252) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787))) (node (node (lf 118757524684948) (lf 3490135) (lf 118757524684948) (lf 118757524684948)) (node (lf 135802505322675) (lf 810743593928343580) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 1044951123972915250) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762097385646) (lf 855775192826708006) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 9003074055346641010738) (lf 872488965)) (node (lf 127005875298439) (lf 107213658325020) (lf 127005875298439) (lf 127005875298439)) (node (lf 499769) (lf 94569275064360) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 93462246801416) (lf 16980353229) (lf 16980353229))) (node (node (lf 774698310208405636) (lf 9408965512754617893054) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 1116971880478375952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 1117004865827766348) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 846754799298150414) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3277107) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286643) (lf 900803494800850968) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523123217) (lf 950357388916310052) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 765702100364902436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302559) (lf 3178857) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 1080962874132037660) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 134155384815672) (lf 1777815) (lf 1777815)) (node (lf 13577312605488242360368) (lf 882798990016839722) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1006706695) (lf 16712114409) (lf 1098986069003108408) (lf 1006706695)) (node (lf 57727112241161) (lf 86867861331998) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 9298239969427482083368) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 127550328602632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3350935) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810471) (lf 7600977371862391160848) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 116009617113096) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 6936714443421567451156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136283283) (lf 3473729) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 918821190502694940) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 116009617195046) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368015970476) (lf 6936777502612443775012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6509813785) (lf 3441009) (lf 6509813785) (lf 6509813785)) (node (lf 16845889707) (lf 1117002666804314140) (lf 16845889707) (lf 16845889707)) (node (lf 6510288969) (lf 950373883738456132) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 114354578456624) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 79791760533807327459983364) (lf 2089211) (lf 8560226102284798001212) (lf 79791760533807327459983364)) (node (lf 127554691580068) (lf 918844288233209928) (lf 127554691580068) (lf 127554691580068)) (node (lf 15503794375) (lf 810743596881182766) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 9002677717688710758412) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574514024582) (lf 3359007) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664260774) (lf 819738698689249304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 116007872364556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 1098959680723877908) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671562903) (lf 3391821) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 1080956277062172700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990867) (lf 116011093688368) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 8707800041680603316260) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10773132748219717271556) (lf 3375485) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16980091061) (lf 1135023662652096540) (lf 16980091061) (lf 16980091061)) (node (lf 1007699) (lf 666609712007053320) (lf 1007699) (lf 1007699)) (node (lf 112434676557187077582389300) (lf 936856480001851440) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 1106053) (lf 9150688575524852891828) (lf 7674692309255023198258) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 878297595049787416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015642808479) (lf 7527172388865490616350) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810525) (lf 747687700647411720) (lf 1810525) (lf 1810525))) (node (node (lf 9887580933094851559428) (lf 14093884496544902529118) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 9150269686876188377104) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668971721) (lf 918844281589432392) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 1098955282677366796) (lf 7986864231) (lf 7986864231))) (node (node (lf 5436219409) (lf 3359023) (lf 5436219409) (lf 5436219409)) (node (lf 92487031301390908245950482) (lf 918828892184739864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 950362885400789012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 927837185984806940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 1099000916571226162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 1071947978161717286) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483134469) (lf 9372063017957968363702) (lf 936852081955274808) (lf 2483134469)) (node (lf 1035927981128999046) (lf 112163272884252) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 565315) (lf 819747497601056808) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 103358119936008) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 16980582641) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9150296708473952649232) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1117005965339394126) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 846754799298215950) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013723795) (lf 3359031) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 954846690329395224) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 950362886474530852) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 8781415881189735350308) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 105014031999119) (lf 3342697) (lf 105014031999119) (lf 105014031999119)) (node (lf 8120639529) (lf 900819985864507420) (lf 8120639529) (lf 8120639529)) (node (lf 1827015) (lf 1044951124644003900) (lf 1827015) (lf 1827015)) (node (lf 132507192107217) (lf 7674692304856976687146) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10134610055) (lf 2056315) (lf 1098992666072973368) (lf 10134610055)) (node (lf 31338833158153) (lf 13087637600) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 100067101638710) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 882808885621522440) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 3326217) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 8855364976076177129488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 116010422517768) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 747678905762365460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136283269) (lf 3178821) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 1080950779503951900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 950363986120392742) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 846766893926121508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6509797401) (lf 3228021) (lf 6509797401) (lf 6509797401)) (node (lf 1126004373065187498) (lf 954875276826345500) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901657) (lf 1098994320709419076) (lf 8120901657) (lf 8120901657)) (node (lf 16577880243) (lf 134148203675696) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 79791760605869320014209028) (lf 68727732084797) (lf 9003056046445689634876) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 1080959575597514798) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 738667308461096972) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 3260709) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719401) (lf 954846689523630104) (lf 3288719401) (lf 3288719401)) (node (lf 44535523106831) (lf 1098994316951322636) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 8707664924895688933396) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282159251) (lf 3457359) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319459988) (lf 95669054717980) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 51132995510293) (lf 122609505796144) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507191861423) (lf 9003056033251550101540) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10773348927598900822020) (lf 3506557) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 138546787385372) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 855760899175186440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641320629) (lf 1044949469739221040) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1138823) (lf 8523817079) (lf 9002893911361545863218) (lf 1138823)) (node (lf 96218610196615) (lf 107212585041944) (lf 96218610196615) (lf 96218610196615)) (node (lf 1144019320927797406) (lf 954849988864278558) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321693) (lf 846766893925957640) (lf 6510321693) (lf 6510321693))) (node (node (lf 9887797112474236461060) (lf 115457101795695841518534718) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130304812884139) (lf 783705503086903312) (lf 130304812884139) (lf 130304812884139)) (node (lf 1044953874296258756) (lf 954873078608461896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 1044912086343680012) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358941237388) (lf 3522863) (lf 114358941237388) (lf 114358941237388)) (node (lf 133602945179827) (lf 6715398552731947221016) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 1044951121959649300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 6567788577942053109796) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1302683) (lf 3514795) (lf 1302683) (lf 1302683)) (node (lf 66524279136309) (lf 1135002771930857500) (lf 66524279136309) (lf 66524279136309)) (node (lf 974919) (lf 122608297689144) (lf 974919) (lf 974919)) (node (lf 62129856716849) (lf 8560136018197622521894) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10000375941) (lf 66527500640313) (lf 1098981670956531768) (lf 10000375941)) (node (lf 31338833174565) (lf 116561319460892) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 918826689403387944) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 127550328537096) (lf 1826975) (lf 1826975))) (node (node (lf 43433863667727) (lf 17047683312) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060971) (lf 9297915697060171284496) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 1144030862041153620) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642281) (lf 1071934784022183950) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46731190542357) (lf 3522871) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 1134990677303361560) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1004417077119418404) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 846766893926055972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 999903581552427150) (lf 3260781) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819341467) (lf 100062001020956) (lf 12819341467) (lf 12819341467)) (node (lf 1630359) (lf 950367286265937982) (lf 1630359) (lf 1630359)) (node (lf 16175177961) (lf 936846584397054000) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13356032135) (lf 8523833459) (lf 1071986461069115448) (lf 13356032135)) (node (lf 57728186064937) (lf 918841538044854318) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 1117004869317623884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1098982770468175880) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955783) (lf 3293453) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105904783) (lf 1134986279256850448) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 116011227922440) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 9002776801278559600660) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 94569274605596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118984) (lf 1062965521677123622) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438291503) (lf 1071946878650089508) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 204817) (lf 3408249) (lf 204817) (lf 204817)) (node (lf 1126004372394033306) (lf 954876376337989660) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16711885001) (lf 1098994321514725456) (lf 16711885001) (lf 16711885001)) (node (lf 66528306159701) (lf 1044938474622779440) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 2885804043) (lf 14020088513050675216444) (lf 8707800059272789360708) (lf 2885804043)) (node (lf 1342130965958639626) (lf 1135019269370642508) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535120437257) (lf 900818887963639860) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 9002749775282748817420) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3211559) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703087) (lf 1134990677302804504) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 116008006647822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 882786895388934164) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 112161729380380) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 130856044576816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452495) (lf 855775192826642470) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99517145063557) (lf 3441023) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228243487) (lf 1144050653250650140) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 1098955282677071880) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 1062977062656868400) (lf 139104933028069) (lf 139104933028069))))) (node (node (node (node (lf 1597579) (lf 17114800375) (lf 8707908135768241799218) (lf 1597579)) (node (lf 127004935774343) (lf 86863767650332) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228325425) (lf 1116979577060327454) (lf 4228325425) (lf 4228325425)) (node (lf 8389369933) (lf 91263223513096) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743109) (lf 17114783983) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 918813493921284112) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 8855365009061525962828) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 8560226075896518934540) (lf 16577847527) (lf 16577847527))) (node (node (lf 13959831692) (lf 3326257) (lf 13959831692) (lf 13959831692)) (node (lf 16308953267) (lf 9150395792063801491480) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 950350791846445092) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788191944845590604) (lf 8560036937906308562980) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 4093878293) (lf 3228003) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 918833285130780700) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 127558314950712) (lf 1777875) (lf 1777875)) (node (lf 62129454063665) (lf 846770192460939306) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221666949) (lf 13872496543862660726840) (lf 1098982770468175928) (lf 13221666949)) (node (lf 26940786663433) (lf 131954482479132) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 8855392010868080934952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 97860293378056) (lf 876647) (lf 876647))) (node (node (lf 96216999387275) (lf 3227907) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994319) (lf 783705506442493968) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 14160748592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487820840) (lf 8560226076996030562318) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 83418980840614172431630340) (lf 3350935) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524332597) (lf 783713199668314140) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843385361) (lf 1071972720797663268) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 1062939679261065252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253981) (lf 3285391) (lf 253981) (lf 253981)) (node (lf 12819259563) (lf 927851479636181020) (lf 12819259563) (lf 12819259563)) (node (lf 6510288981) (lf 1062965523287736382) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587536) (lf 1098976173398310960) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 40133852274697) (lf 16980599019) (lf 8707718990081450033212) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 107214464090164) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6912860231) (lf 1117009267364134996) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 7674485122781442850828) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600770206283894702214) (lf 3293455) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 756688302966538264) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629901) (lf 129756532932616) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 936830091722620948) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3691192343) (lf 3424585) (lf 3691192343) (lf 3691192343)) (node (lf 134702859460773) (lf 918826688060915740) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 116009885696042) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8781496945983028166692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 319523) (lf 3506553) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 1135020364117164060) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 1071986467847127148) (lf 761939) (lf 761939)) (node (lf 66528306045013) (lf 936853181466918960) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13624254603) (lf 16980599021) (lf 9003083079038570184784) (lf 13624254603)) (node (lf 129204361732267) (lf 136352529055840) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 1080962874132398132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 9002758782482003574796) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 3424553) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695639569) (lf 9297870665461944008728) (lf 62125695639569) (lf 62125695639569)) (node (lf 131405666967755) (lf 1004417075643023374) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 1098959680723943444) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 3539285) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 131952938975260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 950362887414054962) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762366017742) (lf 1071947978161651750) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026915284316102788) (lf 878285499884830736) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823216672815) (lf 819749700785061918) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 855761998686830600) (lf 1826971) (lf 1826971)) (node (lf 136905641205941) (lf 1099008059235991600) (lf 136905641205941) (lf 136905641205941)))))))
set_option maxRecDepth 524288 in
private def p33624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ac4eb438b871616e41c651f382d647c62ea8186a3df17dc2fc83d0a3db15843ed8576a3d717548d551e9880e461a8f3c6c313ad47961d491e38fc220f28bcc63722f1478640b9176a3bf158421d8572a30721448c1492f93e624ba8eed18d13a9476e22e898193e626042ce51d9904a20a432e458b8baa162a4a5c94d1295475e4fc896f939625ba8eac7dd1079474e1be838102460c428e8c637081a42228e7c14d0b1547362e691cb8d6a20fa8e4c31306d1471e2e3853b0c714716065909ea387159c30651c180fe008a8dfc54d0a2946f6312858aa377276c49851b99042207432e51b793d627a443c5169a2d227c24e7c9d3139d218e43288630cb946d62b388630fa546ce33986eaa1c3158c87051b185923f6a8d7c63510ce103445351ad819614428d5c5630c46162a8d4c5630b15469e2218586a34b151c25084e2a347127427451a18ac6161a4cac9971329467e0b8919d88d216ea8cdc7730ef219728ccc7ef0ffe19728cbc3130799465618983d0a327176c8b85175832a02f40d84937929a24da4bbd17512ed4646380828ca31f26348c6c9f313e1462e1ef9164a313208c0b9918786260e3a8c2c62f10360fd44484c27832e18dc84483d102da05cc1914b5796ae309a8c1c62f103610044485181851219728bfc81b07ea45da8bec465093145ee4f589e893db27b48bd857692f325e443b89db13d925764bb89eb12b945ee4ed8978a2f310140b99088a2ef18bc4289165112227a48bac9eb13e92d5e0ea8b56a2e7059c0c3517182d6061a8b7c5630ffa1c1432e516d8fd61fdc32e516b932a265c4ef516993e625028b3c16b10560e3a8b2c85110ed458e0b3908883d700d40f551618c46110c2c446a78d4e1a942dd515f8e0e1e02893c6a7224d457649088e8a2b71a042c28812a2b319cc37451578cea1ba28aac677217e1bb28a7c69d229d454e0b391518bb60622275c6a30e0e13ac118514f80a208c28a6c5b90311452e2ed9149903e21328a3c6990f9e0e1c4508845105d4516340880aa287013c2dd493b937e24ea162c6970f0109d603b82c504e945062eb86e5109944fe21784b9088144f6257809092af240c47444df9316255a265c4cb09be183289dc467093144e60959137806e054289ac6990cb944c63c6913093371e344cd513388d2008a21fc42f0ae210fa898c6f50e3544be03980ef011d44b63c58740a25717442dd5129807e16140ac512780ae08ba857c03f215d26ae4e989aaa24b066c0cc8022a2470c6c32e48d393ca234a722ce45085638d2138c1e104e1448632b8780917722ec006511f85a601441468651046144760ef83750619446e33f8742a2331a2c88bc7950d7d116621984dd08b14456217866d0ae21102889c03d06ba080a888c4d9098e1832490c9e31241443e30384e693371bd4345871b0c8e26c44f1899aa21b040c047510b80a616ea884c43308b1441e02b85ba93a31a5c37548c38d2e1ba245ec1210f82078c4a78955117a230c49088e513a20c3c3f483a3027d4416028822ca207234c4f2891a9377191c47b89e51339231e46389ba91eb278c47a510180821a1410050ff8cce10bc01884b908821f9438f48f98d2e211c37448c1918223e24d2c647118e2692286c43500a614343508470a1fb1d0487dc6fd0dfe183287cc8f513c6246287bc65d0046089c32e8023105a43d60ba8392a1e7246418150f18d061f2c1018013064543be3e5880aa1db220c423880aa1d701d413850e991ee24164f289048617048418549279186249a873c90311a1439621980410d0a1152871c43300821a1422b50e18ba61632481c9e31205248e47b89e51245126e0f1824506ea126c004830e89d7005c14644e589d617d427250df894a139a86ec9b911af262c46b50db91aa254e4e98952a1b3010434281fe814f00e405350d78ae22c4286ac9b511db274c47650d391a2253c04a813b0881267e460899f0c8d1d2e041870705191d1e3a3864b0e9543460f0804b058a0842473c9f311cd039633b86e681c7038c00b80e4a19f1f2c1ac880e9e070ebc1ce83b116053b2e7818ecb06963d72781c349069a3c0a866c0490d1a0842865c0890c1943263e586751011431e042860ca18b1a8c37d8788a18727644ed894492c32774378c9cb12c11bbe37886490ddd426e319909aa1830b5485e50bf891a12142dd50bd8e0e1e0a384c709051942ee85d879f0f3a414285dcfc90f323f2a85cc7050efd1f362dd860d0f9a1974432882ea16f0f5485ac86b10d21972859c195004542c623384690461126e3468212892b126c2d18494a15f10cc2c2868108b142b645088b68e0b1c14381860ca15717640c450a98bb2062a362c98f0d8727ac4bb463b8d8a18ec36150a7832a022a852c49f0979428e2548516913318d42dd88990c1923264648970a14305340c4509f8c66119425085430a214276430827b07d20f4a84dc4650a294266430888aa12f128427047878c6a20ac43388a705b60f4a3c2ce1d1c5a091471b43cf8f0e19443c2418d8bb6062a0c1c18d0b4e060a1e6c3cf0c160f3284ac6f70e35424e0b68193037142463b8877301c1423e1708230a11b1c9c39c865ca1171ca439d865ca113065c0d94c7598ea2c941ca8b1e98eb0e9c1cd8c7480ff01ec03f860ca10f04ac191508583ba07aa841c0370151) (ReplayFast.packedGroup 6 0x8c293fc7050f0549f64628984a4f719dc22a52798ba246a293bc215072543d610d90f4a4e749cc41c527580821a1410152738b2e11f2938c597107d492e24f84f4a3e70d5c1308390a37f0c4c1c551a392d613d28cfd1a1231700fc22a516f819644fe2508510a2631d441ff8894a1d7130c30650d38e9e13d2866c00d11a927ce411884c93d7112c8d049e588ca124a4f1c16f0045259628f8719097613d44b5896493b718b48d149d98fda45ba4e9c42f21a5272e2ea818a917b0cb445e49c18bb247ca240c5c1090124c640d8930937f0d2c92549b38c6646fa0f5c67103d526be310918a934718dc8cf49a18cbe44c213ac1df04e92676334913e8617078c1854997848e433231cc1e121d508360ef820c861f078c187430d83c60c32188c1e3062108460ef8210841f077c107427783c209da139c1e104e509e60f08278887b10bc21e4441885e11020f4c1dd03d107be0ee81ee89ef18b427b45778ac215da2b9c5610ae515e62b085788c5718ac31c48918c5e22420d5c6310355224e3178892911f18bc44748978c5e225a27ec62d09f913ee31684fa89eb18b427a44f98c5a13e20f6c1dd03d9079e0ee81e6917f265c45f4963932e258a006c9d30019232e4e988ca930727944c1495193ca2542475c9e511d5262e4f289b292d3272c4b448e193962382480c9cb1201256e4ed895a91ff276c47f496793b6276249fc9eb12cd24ae4f5892a921f27cc4874463927e118a4c4c93f1381261e49f89ae92b324fc4ac48df9316237a466c98b119923964df88e49177278c45d48db93c6236a323c9a10c8d26164d186469307267432345ef931217ba2cec9850b39256e4c1859c917f261c2ce446392b6118a006c8bf0019084e0ef8212a38f18ac8e350ed8cea43b28d3c5d10c46469a937c167036522563178894888f1894223526d8bb245ca88ac0332229433e34190cea1e30d6487850c18d464302851c63321451146219845088af10cc22b47d38ace1f4a099c5690265163e2b1858e8b13158c2c4458d8ac61632256c4370959114e219845288ab10cc22a45118c661442238c43508e1144e31985128a1f18cc28745158c66145228bc6330a2d229e31a88a6a4d705ac0c641b78c6e06da0d8c637036106ce31b81b2a407101490151b5904a46d2849c637212549a60b28184890314cc24052678bae1b7c42652658ea63f320dcc6370371498e23385baa4c311942a58498a4bf127c25d525d8032055a92dc4a109cd49668ba8022a4af032492ac197081206d631b81b4a4a7477441e52518ca61ba2223c5631006111a927c6990dd9493631984650b75492e1a2834d1e9d45d631b9174a49310e42495247880a05cc1c752458ae235e21f0c7e507c127b60b390a887c3158431083e113d9490e4be89eea48319e437549ed90ee04ec4f6495d92ba11f291fc0bd0186008a8f9c555030a16dc24c4c5d829a47ca58acb15026e317291ed0c3085948ee29d87a6a473081c7ba5237826a061a91ad169085948ce42f885d0cb948c62fc860b1115257e4ed895e8e431cb4390865ca42f06fc90b522f840e3dca916c83f13aa27c64f9862f13e22242492c9d3124948ae064811ca3471e8427a870f234546b631b84650a9646b2914c3a1244f206441f44818d76018421d8480a39f17548e744bf811a12fa90ec0a1004515d62b08574a4371ea44ec89db138d46f62e991bca41b10ec23e4c5986ce31641b44587837e161a462c00d131623123a5c4070e9547de1898403129a06640cd91f6a39f201c8e751958ce619722c5c5630c4a162a8b1c555023931962b081350aed316601e81fe989f176408f811d00f202b401d8037092631262db8184962720fc3a7920d13b925f64cb897c92d727cc4b549718d2e1dfa4a6c86107ce465248bc62f102e245a498c3ff241d245e3a887a7112a46344e14587a42e161c1f3921b03aa2c4c31b916302ce07545ab83a5080a313c2048c49040e0bbc2068c65103618bc1f781970c6e07440d88ab9015e032c62c8759059e24544888917132e276c4a68971126227f490e88970b3217ac27e51bd8ac646f2912c5950b260e02911c5610b8604ec3f0861d0aed469e2b191a6a2c3158c8b052218d761734030845d0a4e11fa90fc1d5162548761f784090702081c624521b83aa3132906c7a71393272c4e44587a41a161c90b474b8626459a2c3c63510c210340cb83d30e9607542c390890b7246bc16d81b4a43308e4716458796ae313c1cc92191891111e2238586a4330bbc1f88fc28e9720ac3a591aea423103431a9162a41b4844906921783aa30028dec7f92379483690681d51626485631b9162a11318dc844520d880a07549064b13839a2c4a906cb57189e206c90651cf8ac618948e74f7d82ce062a3c2cf7d04b61e12909c94d122d48460ea8c64a41f081c1c0520d8c5e07440ea81cd18022ae45898637032e45e40b391630362313c1f78409015e032c6248c5905de081c3ac8895059e27e4489c9cb1225482e39986271115482613783d4a40f158c8e749e9907a0e361c689e88f0f45ec4a1474b90ce101c0cb920307a61e1c3a55205a3ce20f20a3c14f028e008a901c63702e6065c0dc52018c4a222a8ffc4a10c1947f630484e8a3f7051401151f98eda22e28fbc16b07160e3c2d28221031247d60a48022871b)) (q (ReplayFast.packedGroup 6 0x1f2c1914c959dda3be47a983352009324664a8c910a46327aa10c34106563cca776d4211dda0d047a4542186520cac7644c8d8a6a3232647c51f0a4a323a646c5290a76323264ac51d0a5e3252a0fc6fb0e8150762e986250ff24682a0dc76708d6143a225c62309421514397844b09c1034606890a6a59b189c96649c19382061436a85b72212124aa0cc5c70a4618aaa0bc1290102008aa0ac5c70c2a18aa4cdc65f1335504e2a687bea82301449ea540f93f227ec4b7899509ea1644315540d8e9e434c40d92dca81717540a58184a8131b6c426511d8f824472a03d04b1f8e1e6c82454058e0219fc1498744a8070a4401c80aca803081c1ff8f86a7ff4ffc7aa8f1f048638629ffd3ff046e093c71153ff9c8e08e47c653fd9392264a9fdc6250c4e442278ac4730dcd387670e824d048209647074e1d9e2a094c11d8e1c9e2b3c5470853f9801e00640a953f78b9214d49b453f58476090479b53f383f220141b353f18cfe07fa9f7c2d504554fb62b88fa6a2d745ac41f4f15848e3c529f5c01d02b13bc69f58ef11e9a0d147614ef186860d0477853eba01a3ba41a68f44a7d300dc0ac508f8d46423a9f3c699105d4f9601f8022a7c7184c31553e18c2614d431553df8c2614bc31553dd81ae034401153db807601e405452a7a54e1b029ecc03d008216229ebc6550cb21e0a9eac23110521a8c45353d38bd613d2384c70907a14f3e8d093cf23514f468d491a102564f3e01f8150a79b17dc2fc83d2a79709ec15253c98aaa4f1e3718498a63748cc98d53c58d4e08c249bc93712e54f0e2db81710a224f062548022a77f145428985b70c1206e28b0c5d122c14ef637f84aca77700dc01d8588a53f1d6422e849f253e225a91fc1b3247e42ce0d981b7036a05c485953b9817e031401153b780f203829dac98711e54ece30384e0a763065c0da53af8b4e16dc24b53ad8aa212529d5c46d018e14429d4c657101d06ce0c9816d03654e9e40d837ea74b155408f528383264a0a9d1c83d071a21ea9d0c27b05514e7e3608069119a26b29cec1930c194e6e282855aa733127c27c539784f60f329cac86107a14e4e0cc8322a7231f44191529782e24a5a869c531093e11748695321a64220fa8edc62d23b54e3e43288a6925b15dc496834ea71b23b446a538b8dc6155424a53898fba1f6c63e53878ca6203a92ec00f24b94e163418202922f1ad448b53798b924de29c1c73505494e0605781aaa6ff033408e537d912a477441f537b912a463c31553798b86173c5975377891e121c2dd469b8d361a642dd53758c2215da598cb310b9632ca4f8c9f10c554dce30892daa6e3170c9b7c7e10c324b6a9b6c43b0ae9490e9219164a6d721449298890a6d320f48b5d16b0c552abe40b881919152a3e5478aaf038e2b529b3c077056a09c28c8c29923214d96141865ca6c724dc4fe53618b861f6c30d92da925b25f4496535f920a246a9aec16b21514d6e463871ca6b31ccc84b49f193e226320adc6270e6613820aac15b002605521d1c3a317fd4d5e3ed883ca6ab175c36f8490a6a71a7411853518aa604629a7c75111294d360418022a23f020c88f470981061c221f0c85107c1446e380911aa69708141355349886e18329a3c76b0a1d4d1625084e8a68710ec83053418d2e19d432e494d832e253299fc81710794cf610a82648dbb1b4436e865ca677085c13153398cf64cde37d865c930b261426f843ca66b219c1e8533385c21e0a998d0db08794cbe0f7932d92b223ca3b8c7770ee21972995c67d08a94ca60ca80d103614c9e23885baa64b479c41c532382ba062a990c8bf13bd4c7e329880aa63b1294274531b8f92202a98cc7330e5a115298bc39710794c5643388a6a6271194287531182d6062a987c16903094c3616d90bca61716dc854530982d24542983c81d0fa545362d2914ca60b00ec22953038c12139a980c03b0d02115a97fc45d24954a7630885bf0a5e10ec94e52fd818e008a06ac1b9019f033c06a8022a11f014484752fb8d7648a297cd2d511154bde43083e71115425e2a29096a5eb0c7c3e94c498b463122949c81b25254bce36d865ca5e3128428b52ef8d0a4422864c36521920dba976c5b903154bae4b78992a5d3147492552e785aa0a1c13181f700454b9621c87d523414b8e20981b2a5c3181c44552df887212f296ec96f13f2225296dd2050aed4b6601d8454a56f4adc4fc52d78b7206ca96ac60709d14b4e10e882d0d514b464158413114d4b3e37286db08a94676027919ca59b48cc3064c658faa3192965c75111254b2684692c789461382962c827062e1f4a961c5eb111d4b0614383d2a57f129c3b0850ea57b1bd432f86c125771c7495cc98b13514ade4b784f8a56b0f2c30652b3803a0542958c65310114a3e0b7928ea49349242b9450b8e0a142c25652278746489a957c4650a214ab625284e2a557117427b52a98d7e4a9e4c189a8a54b19ec3a152a3894618324f1c17513c51b163628572a54306d42dc860b114d4a7e8eb84f4a53b15d4361898f0c55257630c843b12ba15d294dc4f50f424a6646489cca52f05b40115295902e4a4e4288890a523065c0d8528f862a04ca946c68108a94a2e8f38572a5131284287528788ba13ea409c75309f52036409864d10194a1624f84f6a50705b409952818d46) (ReplayFast.packedGroup 6 0x46faa84c5cf076220faa83cd751bb21e546ef550583e2098aa81c4350aca16eaa7dd4fb0a3a2efaa80c6350ac6189442d807ea9ff288c0e58a3ca9fb026404f8022a4d317540a29268a9f7146c2978bd8a517170c945546fa8da51baa7cc0c5044252faa7bc3190267059409954f59fd210a483141878b3e16b40c354f382d20162a50c0c508d25282a78c54d26fd531e0b594c703151086a788427084210ac7e854f1a9e23f0c214902aa9e3108c20e8fc0a97f11a402c54bda97a52faa77c499092653b633b9108a3c7102c8fc9314a347170c8f145398a7214d428f8acc946f28dc0114a2b9456008a589c74f16261e9c2c891a313854dbe9cc92990f4d2c4e40b8b12a49305340c1406f8b861f849b7883d026a275c0c286c30b6e4922036c06d000201ba41dc83b0b262102a75c8170c3e1f741ee9176a9d322548eb9398a5174a2c4205277882220ac0b59276a40b173430c843b0fc24812a73c4092111538e40b83fb22ed494e3ed85c3102e0feca719295084e494a957c54b255d539641588250645538e40b86190fb645daa69c61f0876534aa70c173081e06daa6fc0cd0efa1452a6ec51f0f491ace24f874f112a27dc4fc8967237625bc4e484f50f4e1e942cc859108be118435b86b30e260dfc1c0883d0f8226ec108462f8c5e46344c094db8bce2242a14c61926d92bf60eb81d91549074e0e981c903962a320e9c1d315f9501e1209428a17742eca0351cb8b8e472a4aec5c112b932466468c90991f14a464748f98cea23e2a1cc25128714476196911ca263206c898522782da06c22cdc3450b352cc69bc8b3088c7173c91344318862118aa65c635299552ae30894aaa5e71a04979540390a246129f7c6a327dd034625480d0a5c701f4a01494d82e64b8a0f5c405129907760ee81ea933b00c44ce44eb85aa13aaa6cc7cf0cae194c3c187d1114d111e2e88446a9af0c6c8da53d38e9e4f4c4494891902e22429e0c5150a2611b49e054d5a38e14ec4c989c90f5144ae2b1912aa9a71f6c902d2050ae55346291845d09e9142e30680850a1547a641591e893d3205c4f4916492cb127c30f8964a99f0dbc1b287cb101153360cb863710c2189c3065423893e508aa65c565086a176ca64c81f0b75531e2d28390a98b1ef408f54bd8caa193c37694c10dd125e63f289790aed41ee2a894bca0f341e47f7879120f5530e7788eff06523b329fbc61327ed53062aa94bca97f10cc21a85d9092d4ebe9d790a8a96b070450043c5878a1832538c82b2969056e2a2815a94d329c428e852f14d129c6538852314cd056e219843702b552f621984350bb2124aa5dc54d29754d0e28d9342938317644e054bb886e10d49a35355886610d49aa54b98ba61622a5bc5db0aca10d441194b582d616eaa59c1730725528e50b81cd14794046a518a3c9ebf40447af8f57065e40d27afc329064e3d7a808cf4b20160cec80854b187ca52be0f88366a95b03042548510a95716fc31553ff9e7a3f2419d8fd69c3b38749ff54a9842a100c1c952f38b0a115a43dc6cf25e521d643a85e310f550b604187072859463e315918f1125116601d867d08b1529e3b487630cb92a26007801101cd297652e865c83a72a240e98adca32301f48c854a58e1a1972a51c1bf149543e602590f8932f077c4cb54a1842e0162a4fc313082d52769da86bea7e300e49f8549b8c9607faa4cc1bf1845525e0e681d515f9364e6c98637242e525659e81cb16f9524e34e822aa9231f04188548f8c6a22cc37088b4a91b12dc5bb548b919a23c2a44c1c51679521e0d2857116f5521608e80a8a9071a748ac54818d4608ba8acc7b722b151fe49c8925061951962fe85fb0ec61c329c6d38d03dd513634e822e9b270f946b4cd69085251326b4cd690856364a947c6f704f13526351822a9a4b050c9474d2180a208a2664c31b0fa533166628d49199a08e46924cc5999208d411f8cc4999333241258d209acb1a74a324cd3a902334ca3f8d64a903349469682551989334e124824b19a551fe1278ccca8fb1a74116547b86ae0f52a3cc0eb008e0192a3bc847101151d62398556a8e709ec151547183aa0744556546f969a076c548546d839206fc0e58aa4a8d7518459d538da71a023aa34c635110222d2a33c5ff0bfa18d431b841704f60f52a32c22d00361972a31c22707212cee59d81d517f551860df81cb16c9517e5b281cb16755176024944686e70dcc186545b86ee083aa2cc1d103b62d32a2bc0490425515637c8278a8a703a4054545180a20b74073544f80960b2ca23400b8622002c4d2544d884e3592a25c6970c6618d437d87ab0efd51264608210a88f1a4c108544587ca0a92a21c78b283d5106395865ca87f261c47e543d82fa2b7aa1dc6a32209367e081935e9ae700bc0f34d3b80a2039a1bec37d1b3e35941268d2c8b370cf41a08f6086fb0df46b982511a490df612482571a750dee1be859b06f550e612682531c5950de04182d3051950d60149084a867015c0288510a86319aca1790d50e394d7e03a935ea6671bec35187af0a0a4ccaa17c02f21094d7e37c82b706064d7c13c5429809650a2a16c2db051950ae1819103012150a634690f985760c0c87c8210a84f01d415882789dd3509c77483471e89509e198832f1d8950963ac8892a847117429184f69ddb))) (q (q (ReplayFast.packedGroup 6 0x5841fe920eac1f19f433d91a0ac1b1f7498b560b8a4a538e22e80b70ea6538ab04c03702a5581e0f8944584f651129e3c5b50b4a4f1a89fc547227d580ea7e82a2a5bf127c96f560193ee259c41c55dd875657728f6d29512ee47b2afac7530599204e22e8812ab7f1134271514380a6450aacbd5bf0ae9542e298950aa9a701bca6953578b864d5a037d6012b2e27d436181c5039606fc0378af103060534afa55618b9a5582b00d5d12c02072c0df8bb710320e74b018be326c2581609a8182ac07492403752fb8b9a4beab00d5d1039606fc5f8874b00dd53de0cc94f6abff02fc08a55fd831657ee136826302d24d4aafcc1490305526e01c807d0522526c14655f78a8e52b2afac13523da2f8a86ed0dd0e394f3620593cca3f320ac20891f8a79b0f949e655f38942151c27355f18cca07baaf7cbe505fa2d8aaf6c5b70315579620595e4abd72b840f88adeabd319c40f755e780fe12b2af2c3e5272d578e9dd80a8808711249dd93d9008557861778b66a5ff146c97f55dfa336564a8f6c61b23d9577635d883aa75b110c9d655c183965702aedc5250f4d57662d4860c80df51b403781bf03962f44aea8b7d2baf154cae655d5906222e2ae9d23d107557460e281cb037e2bc2ae7c3f705ee10b2ae6c0a3023d276e22e89daab97440415355c9a24a1832ae3c4a305121c32ae2c079023d570e30a93698b924da2ad4d5a91171544e3b69592a9c71e9c94c84fa8a07140c2dd51458efa564a635c589228a46a2037c06f037e072c5d249e78c3e21e42f584ba80df534c30f87dd07ba538c03781bf03962fc2037c1cb29a601bc2b181a7037e0714a3794ff15e21754ae18bb710320fcc4f38beb18d62f0c93495130b7242a2a89c63516fa458c9d2919d29f9426e2aa876b2136119406080c7092611240114c6b82c20fcc40c83dd0fba0ea430f86310b9a56444ea89d713c2239c497917b12960e0443b842d040a17b42f381ab130202bc15d845d172231ac20582ec93cf0f743ee83a90c3e1c64a8795130d6a1e1c9d189e717860bdc3ca879f0b2225ac5c8924b26fe2f62ae1c1bf038a2bc4adec5d5262156d613d82a6ab432d6417d8a96a9a7072cada52538a1a16ea420c6b50b9a259c4208597239901be0e595bd00de20c440681bf17de2e941d492530fb606fc2e18bf11786534c40c95a1176d01be03781bf2b83071457855bf88721252037c06f2b7b06fc5f1406fab6a06fc5d281bf034e4d741ee83a90fb618642e185d928de2edc40c806f27461554addc71917d556e6a7e811eab6f53f49d255b5837e2fba9e6c27b27992c6e1ce83a907622c6a942c51d250956ce3d69314ab631dacad355af87565662aadc43b2711543e1ee950ea713170c30c8572a5cf219c205931525ce0f4a637c1692ab531ae637876b0eda31aa637ccad0efa31ba65accb52712320aad6c82d24c556ae1d7839d185d02ae14880aaab5322cc3da95a79056101c98a55a58cfa1142939c5cd24e5568e0b58c72ab43101c81f84231f9d567e232854b29dd32d619293890fc232d2acec8050fe619724b4c9690975566e298920c897f0a94151870f097d5656872959508a949ce2b9897b0d861bc44eb9272ab331adc41d470b8e1612b2acbc3fb2529118e35a8462a26710d489955958cfa0a92218c43111f9542e30c86b526da2574361859713ae4732972c2152a1521064b3895f10824b9423e4c47aa2a311aac9c82b0822229aac8c819073a20f2ac7c3fb07e6322a621cc4318de0bf46144c4385de0bdc62154cf86de19eca67557faafe008aac6c21704cd527e1ea949f07a5562e41488a6ab1320143f9919aa3f347e445355879056478a396c8030e5a222aac2c54b2135560e35a85310f4d560628f80b72a2155fe4f1821b018e55f62368058aaf700e4a95531f8c924c7aabcd037068e3d62774cee91e9e400419a8ef2aaef1a8c13555758d4e08baaa4c6492a9155ce7738f130f363c3aab8c6550cb620bca81556f8b864b6a977c04125dd55b622890e50cee09b22f7c95b0bdd55ae3a886b726f955a632586510dd1559e01e8200a6ff152c9bf556583e20dbaab1c82d104e422aab0c5312435557e114822b00aa1a9aaaec7912099556e234912aa1ef0c7487b5559a31a2242aabc1f1054555567e083311f655536aa6867d0c1a21ac3a0527b891649eaaa9c685222547b62e191ecaaa33f2c82b87972095553e280860caa9b19f437f8740aa971c043a055498ca21d02aa3c5a50b4e0e3aa93c5a70b4a549c1c844f7816613daaa2c29f0e8d550e1108392a0a33f2c828879520ad0e1e01d9108870b0e1c1c285baaa831684306553f842a0b92a9ec7cb2a3154ee2e185cd192d54e624f851d0eb254dea078894aa6b11a424c55338a3a4f8a055c07d015554c606092fc840709ec101552f85020f4aa96c21d04d554ae3418200aa5311b428b42e784f60b9a945c6bb0c3210ec94555278436008aa92c0d90045548e2e486130fc21b12a90c1fb0559547e392865caa3b21444f8551b88ca52b298bc819262d1b16297843b0d8a18aaa8cc6831015545e33d938fa83e4e3c3a053a98c964ea2a8ac2fd06022adaa89c3dd0fba543c1c6883a90ef0f743ee88768f0f10b43c38874aa231d4c9cc521ba43620faa87c7dd2a1b1c6443a49838e2e1c4c4c1550b8806) (ReplayFast.packedGroup 6 0x6ac0c785e903220f44990927d1142116c01289370b7548b620591a387d24e5a84fcba5075249dc5c883f705ee101c7e14eb78d6a28f42e68631239e060cafc814317c604d42b08eb7176e058440c839d2642542c22d845d17a22f642a384a1295a4bf42884eb78d6a28f42e6931124ee168c5c88eb705ee538c5ec957f213e03045e890a30c324db43a6897b1392560a84fd5f72afd3ade51e85190a4a2f64a56957e9d6353f408a4b01807e4bca4e0c21b00b122fe30994d48d6753f4154462f873a0ec457345ed844e534c0d385ed073a0ea4ae081cb174a53fc5db88ab10c20f9c58045ed844e534c02685cd0c62069cae081cb11562fc440b83fb1d621acca7f8ba5176e05843178be3234648144ea8bd111ce46342a98891023a17b49c0462f90c2173423985630c4a1754934862f08ba2f64319854d023e04749dd80c7138118be312881710c218bc4ea883f107a1aac3ea91a1235200fc98c888b07d222fc1c082052aa6099a45fc817126a46ec45f89f729b51ace40b93110306175409a8ba50d662f8a758d4d30396013411395c111562fc41fd881710c2173431881a7239e2f8c1f38561084253fc5808bb7082e0584a788bd908ba22fc99089350d56395e9a58380960313bcafc931106264b94a93819b293e020c03e81148d2b169497644f385b61efa254c98911f910c635a923a844f51840df84a91c9a12a41d7804d0d76173431882270862072c5f88aaf09e620fc2f685e713aa239c8c688950e9a2edc0b093210356116c22e80af13662f62218c1cb2b1d089ea6984a9075e013435d95d10b9a069c0e58bf1102e0fec279883f10ae27844a594ff0d2a10b41ec886d16fa1cd4580822717a2154c05184e522020ab2113c73510c22e94218888b02d611cc257920517c6158c2ea940b0e5a1fc4a95928d055a0a942c480990506051432e8023105a11bc1138cc50b752c061b8832506260f8ca3f8fb28d2b0bbc5c88b7d08060fa421044f3902e48b2254c1bf29a6072c02683af1156587435d847310621bbc7e4445f8c4e028c39f95f2886318943138be317a21f8494543fd87520ebc1d88b00809b06fcae8962703960ff422f95a309524d74557958f0466534c3188bf1174a2edc0b08e5717c615842e191a313aa239c497918d13020e044488895009a1a542f681ab09e610c4a274e57906218949348043116e17648b193a5279201e4899445f837e42a40b484ef2bf2534c1f391cf26ba563c2ec88611062069c51e8bb7004644941ce909f17b2117c5c88417293e02dc0418eb088bf117c45b44a9837e12a24e0c023224a01fc3068085022d12a64e08183026a568ca6981a717e22e9440b83fb09522f8c2e186b38fc2468c96d89d50bc65562254cbf116ca568c41894bd0bb2158c2238625008608042548b911c9a1acc5db84172802365caaf4e4d906222da359c5550bb205ac0c28625008649a42b18861274a458c03c8023226601442498499198a110c2c290bf189e558c1f4888a8953189402192690ac62fc440b8a3b1472568c41894bd10c20abc7268bb7215216cc0b48023224a02fc03f860d22c658a408b84a9094a2fac28c8bd90d662f42726d4f90806449484e8b7c93831764a6991cf262256ac4e081bf0bb24c44557863117e22d945f18bb7172215842e18161126224d449791bb117e27544fb845b245244c4355961a93831764988958f29a6473c0df84ef0bb24c445578831297a2fc45b28be3176e170c0b0845f17d61adc91489d511ce463444888950bda1d343a781ab17b202bcac2445f8aaa458c22f811f017e031490e8c4e89df050ca7b445fa2c603142aa811f2b9a56e404f814313810ff60df81cb2ba2589ca69863126ba2edc0b0881907e60e742778ba507fa117c5c88e4d17c622ac8d18beb13aa2784497894b06fe573c5be83312b9a4dc45e84e4d947a18949348043215224de0b486250ac618d4430912500461834a8080850229117e119839d103228f40bc80e9055e102c9bf8bd9294224dc5f185610b861f848d189d5125e26041c0845f08c2084447d88cd00da395c71888830852393249bc62524d2010caff802287fb2e94a69935d176e0e741f9881916ca24dc5c8820707fa0bbc499892f115624044a089d517d610b4ad786b70692097249bc8ab081658747e144efa6ba2edc1ce83f3103228f431a85d9239e0f9c5f185610b8613bca3081832bf222ac0a190a917d616b42dc8169224a008c9738b91213e2f6405b8753126e3ac44518eb6926f05844308085010618341ea8627060a2f441bf89372b01427eacf80c1213d13be1ce881902c218c42778b9107fa24d449788bf13aa116c91486ab0d6e586e24c855517d513be1ce83f31032058443086311156102c5f586b724524c844ea89dd11ce24bc4e4837f060a0f440c78609035602bc9578bd909de13ccb0d562d84f60b92b15c39d07522e6aaffd5012bfd010e2ec814b008552860b494a0ac534e94b0e55a3873a0ea4ad190a8ac4f06fcb12c1cb1785588e9fe87a6ac431fc497a561f847e5172ae9c2fd0d6e574ab0ecbeb05fa2d92b0dc6b705fa1e9aa6fc46529bd53e60ba94f8ab9b1544ae652798c4a49e2900c8072401586639b82acac2f18cc250844b283642d430693ab2249585606394fcac270bacb08c051045d483e934802287fb)) (q (ReplayFast.packedGroup 6 0x4782037c86d00dd5a4ea9c90870fa21832b48c2f30ea60b3a910c165028645427f1c43b208d25864b092208bcb059c0d844f78c5a20640b0931713aa25ac4c085e509ed30961a5842c983702140704c19983630943f28c1898371f743f08c1a9d1f3a3c07e8e3c9fc33f847f2878d1fc5233e4ac88cf00cd03b607980ed1bd13a3674680fd1c6d29c631a8a70abcf579c306538d8cd64e32b47cdfb01fa396aa27c5bb0e0a513a8e0c1652381553e0d6954ead1b14fc35a8feea31310148c4568b8d321a6c85f84570ba61bbaaefc195036155e612782431e354cbe01a932f087926feaef89bf2af15a261a48f44ad0f0ccc7a65001a0020cb41a18f46a0033d3c19b9000aa5f008c83bd1252a5d3d9e3b093128fdf197437490b50fde0c6c9834f63a0ee3d9c3348f62a0ef19c43359076ad0b0af43ae568392d646349258597111d5a06411838eacff05ac1c7567d90222132b3dc08d2ce14b2e42892caacf31d6424f940f284959d60cb9674acef07c443d8264a5474a8c32e567588124272b39c50b114d245e17b8916ace30aa41ae82a6a30f208c8c34ad180ae08b2551cad103aa2a8ab37d61b131959b61ee8395085959ae0b490a8acd32314485472f8e5e1972359c09d014a008a18ac31507d61acab33c86710560f4c87a9124930b10bc4c2566585a61a7488254a58aca159c30086032949598e259847708790e1e33b8386acc301d4b2fc6f704ed597634e9648acb71cdc2725649a24e08bc02a85baa8e34a4420b546fa8da51c4a37413f824204fa187c7c1061d237e015964900d102ee05d88df1215515e1ba945691fb23f44868211000e09e2b2cd3db0925595e2ec9133092559560e68b68a81b1004a064c45acaa3112a8dc0cb0a9a04720d4d18d12d61d3cb0d81a92a3559560ea8b68a55b05a406181b0a2c31764311844322c215440218493028a44cc04d92ac951b07540e88a8c992f075464b413d824204f2b29c35b210d594625385169c9b147c726564f8e9e586ab26c6110c26185c5e7564ba24e08bc34e8496ac93522c0ee516b8b9245aab23d55f04561a741be55c38fba570aa2bc8f51242515c320830eac8b19e41005567840e30aaa2dc5690ac60562a08c3632acd4f5632f868d08f61e643605207832e219c8d7942d07a5404e9ea941102e206e2806c5d5240d3d8611e945a9e9b3d847a69013067640327b0d6451ec20ca481b5645864e0cbc7ac56438192480ab0dc96b231a586ab20c5cf076220f2405c8112972202ab1fc02d034a023ab1ec24d285d58ee02582bb04213b1676283391eb131d6353932696372c6c63a563990360e02b1bc3e9274158d640d89f0ac6704a40a856318ac6159c408562f87f24d3ab14c1672521589e06481b90232424c0b894fcac3b20ac453561b89f613e42cb92c2ac0b16dc0d855ff912a475c27e55f782ce06da4e9c6690972274aaf9c383211d577e7798eff06923b124bcc61b0fca25e4aecc59322ed573e0ba838eab83218caef49eb8ffa174c4f555118a3e544257ec1cd15f94dd62df9374a6e306649b853c78aaa4f1a97ac82725e954ee2e4953aa8531704a1455b98bb24c3a47cc7b111f1489e0c992268017078c00549d38062274a94fc51b253d4f0e0b693c2a6e7170c9b955af89461c32ad1c8711c7953ce1ac92fd8f962042964c4a110c21ccc2a294f325fa222c34092c8ab3f1b4c426558f8f7a1edc27255838e6e153c273477b8ef6145aabfc40b262955863418810aab31ae4a6a55538cf6204287bc86910d621ec85a882110993aae18f90f690f3214443c4e5f9cbe03fc75555398ad2159c19155258efa4db2a8dc8950b2e4f4aa85c85111255406143808aa9f30e7c49854f78ba646aaa79c86b0ec2538e31984a10a8a576494454df8a96537aa6dc67f03e21d12a69c54b2a3551fe36a947e815700e405554bd923e0c0aa3fc6c90cb94d262b29348a8c30ebcacc544f8d421e0a9c0c64f0cb6203a9bfc567101d4dc618e8132a6db03342a384a10a254d1e39f888aa5c31394273858525c14c9610b94f2a3ab0ea48ea53218942151427351ff8c6647fa98cc44d0b114bf631984a10a8a506c84b872f0e46470a978c74d08b64bc2979c21904c9034e0699524a5db1b0421e92e792a226a2972c2ff00c238da96ec06108fd4b6e250854326254b26319941b2387197485a91c2a58312842a29346a51b11ac4d951e78fc2488c8f3883aa5174ee408a527da64a15da91dc7e1072e20642e186112c0a4b6a4aec6bb08ba04d44ae51c18b5a05a48e0509f88d616ea75bc6bb075620fa726c74f25ba492a4f0c69b0dd124de309953891cf4bac3154717a24a4b0401146318d6e48a22f6c165028606122f4c3eb2ac902b603f80ac8b1f1f5499f42cb8c4e15448d384430fe2125436892c90db9089e8d4858f0ba24392104c67d221107a62ea930f0b12113401141ab825600f40ac404d837e01320c8c66b03d1063e1ce83b11645013611395c10396534c02685ed1c9a17345f58a3d147628e435a8eb7174a0ea484f8bb702c220641f991cd13aa2784497894b07020dfc1828309060e2df41f4922d17220bdcae7820904160cc40c88bd12a16063c5f141918146047c28c854729c62f620c7d2690baa158c8e689dd1392275447386b510b618d42e686312ac2560c37a87170596) (q (ReplayFast.packedGroup 6 0x5ab450b4015948227fc01080150bce0764b568a1c8bcf495c32d4015948200544ff8021142a28d428e8613093e24dc508881b2a6e206c49b888f0a3a184c316874f12b6172c0af862b13e226342f3898108ba495c327495b926e223c50985c708ba1474309862d0c5627c44c689910bce25aca11895b015e0574b1481b70812283a509ca2b180628649aa8a129457283c52d94c114a92846447917924ae294a49bc3ef111e147430992572762485450780af0b9618ac4c6896b2c36508c3a7864f8c9e2952447c51d0c261d6444788510b2624dc96183ef07fe4ec4057961b2cde263453595330bae172ca8192151421164e28e86130b26165c31592eb2495285651a8a2d22f2495c530865b14ae29e43ac83ff103628ac44a89f913f625bc4ca862b0b22172c27d8a15015e58a2516ca350a5229a49aa8a749457183c2f1861514f629da501c25704a23842447c613093e503cb41888f131a164c31549ff83b6075450040159482076c00a89ff296a280a4ffc015003e006cb3c89fe94370fd49e9464fa6aa296a30bc6232971005600a8021839628da00aca3524ae196c8bc92570c2e10dc2b294cd002a008400f801b0c9e075451f8a45145628a41fa881b10a24b0cb1a8a2d0b9641ec505465b903e22b49eb91ae8c9f185c32c865b0caa193c5218a6514ba5bd450d94cb20f62a14b618a6eae070f7c43c4a419482075453f570181461cfcb1b5679ac52300c0704a77950229dcb3c8a84adff0e349ab56f783b2282ab2dc0c90bc928be0ea8a2ea987154c051965a9de30b8407046c58b7e1b1251fc5230a5228b49aa8a3e9d8b530c778832d066e3b124ffc9ff039e2802b44cf4d2dee5a2480056f79e9a0cfc80046178c2e28f4310861d2ded29ae2198a6b283a29ba30bc6150c2d5bf63f2917eadf70e6417e842c946f075451146178c2e184451b56f983aa2912a65c16729954d562aa9354adef10cc540941d14f928de21980150042007c00d8a37283a290ab7ac1cf150129ee4309348946b29ec0ea8a34ade717542c453498c6e065c9a453738baa4dcaa61cef129860cac19a8f58aa07208c31b81732a05435637a866b0e364354a1a54378e0250dab78c6252341547e398951eaddf19ec32e56ed904620ac45b56eb88ba10ec4b254f38d0653cab74c6f7284d5b9e71796e581f237f2b71c35f2a5547c60a691f098db272c6364ef383be1a4c4d24e0badc63bcc0c08e0aadc705f40bd8e42a6a7098c9a9826cadc3189c8ff516fa2de2e12a71d25716dd45be8b783f507f22dccb218b6ea2df45bc5be917916e6495c5b791310ea227e44b781d915c258a405780cb16f214a427d84f90b2217ac2f09634a35b14a43a7966ea2df46b45c18b7d16fe4b9cb70916f13962dea8b7d16f16e222bc5c08b850c4e1f84308855324562dbc40b85c907520fe4b4b883d026a2754936918d16ea225444892c30e9a213c5bc819729c545be5c288af1702205cb70855303b22b848e7922b16f62dbc3088f7d2152168c5ba92c322de2de2b70c16725cd46b65be8b77235a2e140ec8ae102ce206c92b929121122dbc06583ef126e2de28d6d17916e5070e0d88609235906f64fc896f25fd06ee0dd81bd038531461f983fb18a14b163f992c4922f0fe448b55f78c1213829c2d2ef04cd4dce0a6858c872f1f8440c839726e5318e40d96a497072e0c0ea8c62a53f105406495f6a5334a649254c0382ce539a0e1c1c315c12bee40d83ff253d2a2e9ec938483772a540dd8a8a8747300c1d18afa98eb441c63a539d8ad24e72b6fc8230b755b7625184e8a6b3189c9ac4f819f223c6419b8f80ada7186cb6956538f96594ab6dc5f70e195b660b4818a9e3b3c747e38f8b046a3d4a78ed6d91e7608f478e56d9846e09247bd54f982be53e2b6bce2d1c3e08d470a5181a3020baa841c07921054f96854966b030605949f256d58ebe1c32b69c5c10aed5b46abc8e20acc70b7c6a452e783b22b8235ec03f08a513c633184750f2610f497386bc8593134493d40bb80ee0b2427880bb04f1233e023802b0cd211dcb3180f7119d019e0bc8066887f17548d04033806610faa2bc12128ad084e024868d048e084aa48c12129215b3e31a88b69d7f1a3475f56cd903a0c8a408c65710212ca625c857116515b2e4d5890699530d7c9c24bd597aa075465454a982d652a2996d32d03b925d64ba9428ad93253430592d0ad8f4a5c2dd56c588ba149c27d566facde52aab61c81b25855b069098972a6d71f6c40b936a9a8f358c6b083751a8d5afe3c8879b1bb55af66b388711af14b1642e92c4a58750643ac898d12d6463496194d092eb25d44b592fead77475c92556b9819248fc9dd8114a56b0f2495a56b7900253dab5ac01701515ace40f9140ad63051c8d456af8c4a1832b56c5db1ef95aae400900cad531a6c37556a78fda1ff48cd56a587f224dab51c43b1fcd5a861f7842cad3f175c92656798c261474b3c569d82ca454297cc6270e7e4be2a1fc4d127b5504628283ce93c319e44f050d18d06504231fc19710ce10341e9427591ea240c868863f04e93afe108943f0d7d38067008ebe9d7b205c44a4e019c0211e475e537d87f21d6440b937cab1708ac6a4958aad3719cc3a05699882a036c45386070c16145c2db81b8ad2f0ea440b96958fc255ba8f0c61b0fb6) (ReplayFast.packedGroup 6 0x167c07f820d055259c41a98189073e09542f78d190ae205fc58245ef806201d425c86f70122234446c8903118e4a3c17b871c873f02342f984390c0213a401880751b4234346bd84b906bb15c445e420d811a17cc21c860109d2158c0ff8b57007a0954686927d1b41019e02d8d5d006201d433c826103e2019c07f820d1b42352c25c96e921ce0242106cd5d0cf2016c13081f100ce158c2d6859f041a04d42b8817f266908366ae867904c207c403382330cda1f54018842f0c06159c2b285f306ba1a5c32e86f3041a355c6839113111644d46a6420d81fe01241589427120e2304465820d07360192033c08d0be610e430084e90cda158c66f8cc709721bdcb748c53121a15c44638cc10e3e444c4388cd480b73574336842f00ea158c2d6859f1abe016c119826103e2019c1ae81350ae206240be8b1086bb09841198d5d00ea0e7c1ae8d1b19820f1c683439f84c208cc6ae8075190e1be461a890d073e330466383571de61f04667439f80ea0f1c0a9c4251a99019e6688da3078e352a02dcd5f1aba19b4018842f00ea0c9433c81e10ace15942b1856900b60e7c6688d0d1b4603fc01e83570df230d40ff8d7b120e1f0449288cb133e0c4434480092a3e1bac239806702a50e7e6ae8d5f00b60e7c2f7835726ab109468745ef9abe357402d839f23ad12c625885ee873f0d7414e8d0d198209545ab405b8faa00c421780750ac616b42cf81350ae206241cf8353053a2c445ab817d03c233446bd8da300b60484b348c34873f167c2d68135031201d42b1836926aa069420d8b6315de0e7c6688da301fe30d4873963e873f158c12a8cd7047a0e7c663838317694d562cf85ad0312158c6c88cd5223609545824c878c0a180ca3d8d1a986b0adca2a4bb19762075464348bd8cda158c61a9115129e22f44818d631b420bbc9474b0d82fe0dd458653498f16551299bc4af25dd4cd60c48b10a63305fcaf552f582f657aa970c6050c0651ea96bc5ad0b3e062a965c5630b52167c24b849909a24bba964c47321c54b0e346963aa5731ecc9cd5251857a587a6afc69724a135766ae8d5ea4fb15c425c8c52a4a3159c2b28673266d481e37d87829abb10ac6ae51df806e516a83dc88920f5475e301860507a944d64388b8299af34440bf8cd6a237343c0bf8cd4a21b34240bf8ccaa1d3167caa0475d89521d72856c1fd06cd15ce2e085729f1b3e34856507b8cf658c2616c3ad18594006324864b0f013c1625b8dca9d9b166c1d98ec4937f17048ef45098c6616a4284860c8b3726fc766859b1d8e0d0c7824f4da0f640047a6509b82d60e4283dd6872d113b364df859b06760cfc766501d8052079ca45806aa023231c38f43c78df20b1c1e34f8d9046207c20b4f678df20b1c03a83c7a8ba43a413c43c5878e0f12778c8b7116a211c4454eb7904e44d257ec12b02a52a3657e8a8d15e2076c5434e67832e4cd252cc7db2ab528a652c81d514512aee2a785511575398e03c81130a0a01447784e238cbe1a2c4d092b90d81387e017938c82b7189c0ad4e0d804e51e2521c2e3148528760858a1c959f1884b81486590ca5b52362c6130d8929963388a64950b0a4c88d4a818672524253ec113287d29ee2538f66806719b40194a6790d2299a385c29f27e10226044870a93d7188c4f541e98c4607a253cd4bb213529de98895fc94eb1894970415b82b64b22539c5c324f929be1d795d294db147c9b74a6b8b9a3ada534c0a32c31299e41396208e5b18943964a65806a1102531d1d72d8929863d393fd295529763ba870c94b7422cab18a5784460e4a52ac86925e9294e2ed88b8948b0b84a1d4077856a01dc9474a4391465042520c3bb0e0928fe11f823d2dad28de31193188f0b28dc51f878504ae09547114a3f946e387c7b982591f1928de51b8a3f047e09047234a3f946e38b41238fc8946f08f412282431c6d20463258810946b14745674a2fa03a3c24195904e945b05ec77f4a2b9c9638341958e40944f3994733832d1cc5288e3359434943b042407e8e8a943306748864a1584ae1afa509c47308e1284660b8c210fb6307a506d5d1292e2b740ec8b4c93ff1934928495b87f24b2a473c77d2d31179e0ac80230b7b05a44e54015802a069c0df94fe80370134a3740158036528c473895b02ce006c31b8015106228d421b85651506205c8bc8c03242a298cab88a5907de0e742de85d50bb219643ac8a7d14da27e49b5896f15024bfc2f348e7a422256a00dc01b12b513ee3128a7a8037006c00a883109f622ca32cc75907f2225227dc4370aca533427d801b2df228bc00a8817146a5a942d381d529ce28a227dc01b002a18dc41881d522f255c40b396f68037065c00a88310866196421a801f0036103443393490c1e27fc8bc921123a206d42d385b9015e46bc8f188b90e9a1ed484780e10f62124427d94c3051a481c1eb83ed06a6099c70e8a27039a283227dc0150b9213ec53488e6941f10340cb92d723c527fe21b8565299a28bc20693b1146a00542e49533131a25ac28e80af27321d344d7c9af235d13ee51a8a69273213ec22e8a66935f16e48e849818c221f849b4495b94460754525493787f24782447c7db102e5bfc4d7465b87be45fa327c74f1129008630d83dd2df9005600a80212021179ea668a728043290400a8a3d039a))))) (q (q (q (ReplayFast.packedGroup 6 0xdce68a8d5f1a2e1e7c2b185a90b3e0dcc15181f125de3434689849104ae11d461943738f5a3152138cd151a1e02342f9826f0c020aa468c84e7096e06845bb405b83c201d4137808d0c0217cc01682710552139c02d81a51b5a36c408386f7096e1e740488c5511b21ec44638daf0cbe1c7202dc5f3011a180413884e704de0aa45bb805b1b5a12dc6d8405b811a17cc1378271055218042738b77000a0c942b183730c7a0d6497786431ba2375c02d8dc68c8712d4782463d805a01d431e8107096e58fc69e88d511da337c12581e68c7b374c69a8e1f01fe336a1b9c08d0be609bc13882a90c02139c5bb800506e618f4320cda1096e366a31ec6ab0bdf095c1368b5686e71aac5bb856316f616a42d5859f06b24bbc426849109622e045ba88350876373a138c00503c201d419285ab0b3e357c1388dad1ba206941b983591b3621346eb8257106a2e040f88b6886e700b4006cd35001a57c2138c00503c2357c046826f0ac6041c13881a51b5e1e7c1b982a30f5a061c58a43739abe36bc37d85670aca19fc1b9865d1b22198441a86890d46095c35f8d4d130e0ac4a5e4271820e357c37d802d00ea0c942b38565011e235447689ab04e236bc3cf95f11a5e19fc1b9865d1b22198441a8689142909c60468271078e1e7c3d68b7e878f357c1e342719abe1bec13785670aca0a8c0f881fd0cba1a8c13883c7884a3672138c79f04e2090413bc2571a9509c63d68b668247139ca464005800a342c09184291afd048e016807504de048c693800d064a002c6bd41238ac616ac2cf835f1af636341388d83024615c44268d8704ae20d462081f118bd09c6016856325de438c257847304e2024446a88cb199e0954036c17f00d909c607f8cce83c3001403a827104ee0d4c6c581e11a1509de13b8075078e368c6a58c35120e23049288cd0878f09dc21280751a9a36cc6c8823d078e33522afc4251b4512c66d285711b3109c603a82711a0a34fc0f0c02d03c109c613b8325005e09c4474800b0962079a138c075120630d46ac82b104e109de0028075064a10a413b8d0f1a16346c6868353186a17bc6824277800a10a42af8075064a09dc1b9864106aa378c6d2863d1a85190603a8db31b2234bc31ecc350bdf255c005437386b20d4c6da4277800a10a42af826f0ace15942b1837304ee0d4c6d7869d04c219e402d94a50cba36ac977872b21b109de002842906e600b403a832503c201d42b385651b4634fc6ed800b0d3a23a448182770de61bdc32e86731bbd0dce016855f00ea0c942f783530c7a368c1b98d3e8c7b198461a890711da26ac0f7856d1a5517be3308db31b2230d4b65856c8abf01d413783251b1635fc61a890711da26ac6bd800b1a4e0d7c6c685ef1b0e1a2c330855e8bdf0d7c6c6869d04c219e402d94a51b060a7486c456d8d16157e12b8835222d001613786050c060c1400283d907a912c611a8d4a873f19bc00681ee86e7002c006c00d11e10d762b3856526710c4611e8375041f1a4c10741ed8df230d43ca868b121a26243ad41e183c230d2035c7ad114622144584005800a343403a802d00d604840168075064a0c44321827703c30034485400580ea0c9400281e111a207b40168a1883db0c9403a800503c223a400585670aca343c682835f03da249c484965f04ee09c468c86f3056219fc683830d8d4619720f6cd1d0f820c9403a81e111d2002c68285ab0b3e447418683731a0e0dc4688908f2cc60b7c678826103e20ad4426839d18950786481892104ee09c49b3864305620c341888371024233c48478d06800b001403a83251a3636cc09081e11a7e002c4748903124209dc321831083c300b403a835f1bc62a04035c929001b235c50c400b805e09240f340099a9a356c1af8d1e800b01d461a8907124a23b448686f904de0c940068d0f000a345c12b868b1ae634141af8d1d0cc21f0400540059196249418283250ac6049468e836b00b61f04689830d0622438c1cc839b000a0024239806b198104962b3856306b9003603a8c35120e26ac49288ed060a078419285670ac600b40908a8106160c441b8837507320e7431e86450c8207b40068045222e049469c8d2f06d60d7633a888328ed04960928daf06be3772092c12504c207c40fb8d4d1952356a092cb57289a07ec6a696e31ab5048e33c86050c06016c091826103e20494889947a824b358c2b185ab0b5a167c0c4839f1a1244341a985711a8e0e44590412380b6357433c835d024607fc01e859f0b5a06242b18d631a12443486b41239abe19b4018842f00ea0c9433c81e10ace15942af829d1ace32fc6bb86f9073e0d5c6b087c104ee241c4928953139e267c18886890d221a3c09181252a3e1ba4375883108e61f9c3f4843d10e621bc2b684b0873f358c6b385630b5a167c0c48d09221a15c40d28aee86bb016c04685f30872180427485630b5a167c1ae81891a12358c6ba910d16510d7602d967b0cf216b42cf81ff007a06240338d09041b02342f984390c0213a42b185711622314c0bf84b91b41019e04685f308721804274856319be49f4660405b8872023433c86010ac617cc02d84e900ce083466f84b906ba07fc629803d0ae233021aeccdf097202342f984390c0213a40188d5d00ea0aa4b38835319820d74667420d811a357433685630b5a) (ReplayFast.packedGroup 6 0x11c046830d00120aec13b8d548013011c1868d57041a0794683802d001635646a886690972054c4da89b912a6235c88a8009034a040c04b430d841a011c6838233001600146ae85630b5216ac14982b921b21aa46a887b7150a0f9c4408d4d290e356a106c0471a3e09246a541538f221bd425c871c80db19a438e406b8ace15940354047808e01b466182551a5501b6124824b19a1019e5b98b8508022cf2023c047000a35740a982b904660c340368cd519c20a3c86c806719b101b6023830d000a35740a982b900da08cc2d6859f04aa364414790d91b4a06241068d98861b0d7c66a82551b21011e0028d5d02a601b4023842519a10b666ec88711bb9011e15c823304aa096416c81a5005a02341ac8d7b1b3a078c0909665057633dc0238d9885b30b646d2404780e6011c897842f21990b662f9860307b2222c04686010ac6367415d84e91b32368425888710972328a15dc6010ac617cc97790e30916139a15cc5670aca1c0433f865c82a71a740a9825504b236720f0c5711b91054e34e8cdd04ae3342036ccc104aa3432035c7012329002e035800b1a1901ae00580051aba01aca1683e508523642035c15307b2069403582b900da023415d82ad03c10aee6af836f06ba1a8c68f824d1aa90ae6036827100160c9467b912f11aa23b46b98d2a80d7002c0368271000a3574383806b046a0c940f388f111ae23a446d82b919ed01ae0468cf3225e2354460806b1a720904961406b87b2180c2f98d5f00d60ab44458d3d226a350a15cc07301de0aec025912f037e02e20a9c15300160f946c84153801600146ae82b91b22352c1dc8152857301b400580051aba08146c883b90567016c092836a80d301a49648daa80db00146ae870700da002c1928d0d1b3a0acc6ca82b91b220a3c1dc835f285a054c6bd8da519ee352c090837904824b0c491830e8573002c159841b1b290ace0028d5d0e0e01b40058d9d1a1a159c2b285ad0b3e0ed46c881a5056607f432e86a31a960904668818925e90ace1da82d90e0e159c2b2942d16de33dc1df82bb06d2352c341830c80db159c2b286970cf21972005c00b000a3574036828f07720d7ca1681530b5616b41c880051aba0ed420f8d4f19f634446e28d8103be01cc025802d223a0dd40908929149a23120a9c5ab0b5a0aca036c00b000a357438385670aca01b4351865d03f21a0c8e493ee80db002c0028d5d0e0e159c2b281530cba07e40fe867900da2d5a0a9c1530d2e01b4344800b000a357438382b9285a2d5c9aa802d084a33e41aa807301de58ec3d688f729b6234c89e42b980da00146ae81f104f60ae40ce93548573167c2d681890b562d6456f82b919ae0efc1c88b5b06ea342c0bf8cce86ab33e46d783551b6101b611e82571aa9002e0028d5d0e0e0234036837306de0ab4035835d0d121a8c1328e1d06ca00146ae832506260efc1cf800b1a5e341468f8d31034a0ddc5ad439f91d223d40a9839f084a36a21cfc2b91ec10dce1f2806c86ab03bc3cd940686a7346425c8d1280db00146ae87070b5616b40f083b906d601b4159c4eb076a0e3a0f0c0051aba1c1c1b2836f062613ac036c05b00d7159c2b29340800b10ac002405b84ca38745ab400d84ae061ca1e4005801a00140f0826f00d6343402d802d00d9016e159808d1b2234ac0d2805b0ace15940f881fd05521bec3d78d5f0cba2d9c6ce86a30482352a036c00500d60acc686800d03c209bc04685670aca1e2c03682a303fa0aa437d8d5f1b2219746ce841b034a1a8c6ca8d4b1486090467b912f04ea2342159c3531a5501b63c5800500d6343400681e10ac63644695841b034a0d646ca8b7b148612c467b92ef21c603bc2a88a9480d700340f0806b00da34343c5802f00ea0c946c8841b034a36545218cf701de44bc70f88d51b4223b4af883c680db00bc0028075064a01b2035c02f000a01d4192806b00db0d54686839f1b4901ae0f2800d03c209bc04682a30f6a2dfc6c881a51a19016e3da8b7e801b00140f0826f011a0c9430085f300b60d4c00684e7054e09c4035837300da19046cd82b31b410dce2f9808d0c02139c69e8d35096e0ace3ce87b118a901b603a800b049223a4478890311ae23341b9806d0f3a4a3c15983b31b7501b603a8d191ba6041c048853100da337a1b9cb570be6023430084e700ea158c2d696611a32374c08387b10122023c3218b15215655b2035c06b1bb234e46ce8dd10dee12dc3ce8249286101ae137808d054e17bc0354271805e00b4682406b8c8242ec6d08d2b0dee0934a18400d800a016c1aa835303c201d419285ab0b3e357c426806b005a09c40068dd084e3357c03a85630b52167c08382711a72367400588f111ae024425784b50c7a3722138c271049a095c69542718f3e041c1388d2b2be223ac48d830305660ecc6ca427184e2107c1b988350c8a58f41d98d308c8b1e7c08380750ac623c447988eb11ae261c48d80910c761afc18184af096a11cc34682b52b4a33f46db95f31aa10dce1d98dc484e319943308d4280d7343420f806b1a21016e0f08075011a18042b385650be6016c68a810704e21bec6af8d170f3e0dcc25784e30cfa197434486a31a0e0ac4120830328562474000944886e7078402d82711abe3454137808d0ac616a42cf8373096a344c31ec4992b49)) (q (ReplayFast.packedGroup 6 0x221438088eb1236002c2b3856500e20a34176821900cd01c60388287026e04fc0778091095e1d1c3c58303057e0b0c6e0413f8b5a18140dc8d0319f60b040df8bfc826f44bc5b78d03058233ea091c00d000a357421083bf06c901b644492a480d30af41074047808e0f940068068808f00340238069885234ba023c009001a002c0238d05000a35740ce806880d70b0c181406996ae34fc30185ab076a229c6988b8505820fd45b7933d16e5011e0068d05033a0034023800b1a7e34f43c880691a0a09c40358d2b1986061c0bf8af280d734fc37a8791024a1ef46a18d350cce041c25b90dd012d01a669e8d05011a18042f982ad1a5e06945bf87bd024634d2023c00d001634fc6828009000a3574380806b0d3a347c15e80691a5e0694023806d04f62d62036cd051a7e1c04035804700d21a742b385652cee158ca67888106dd011e339856316ae011c5bd86cb0e862dfc44087971a8634d42b884cf1a6501a603586730e020a5c5ab86cb110a1d0a033d6ef06d5003609b81f1001a01b40348009001600146ae85a90b5610a46d9806705721aa410c9437027e33e40c3911b05862c2a09bc00b001201a4036800d000a35745ab82930852019e2b18db11b6636bcb5f86f50d16197c35f89a91316054c38e93371b550036033806d001200146ae8b57052600346d88121884a3682006c00900ce2d5c0fe80051aba0a4c418806d00d2159c2b181371012003468b8d1d106a3432006c8310ac6159c4048121034a2d8c5b587db05b200346d24137801601a4b5f80051aba00240338b57052617cc03686030ac621b444587d506b204dc6868da31b2236746bd81a503c62d8c5b38a250f7e266c28c8b650f8618449b441378be6180c03680051aba00240338b570526222c1ac886d001601a4b5f808d0c02158c09b84251a1e36bc6bf88331c46268441b81e308e626d4871895309d236ac4ce842f097215bc23a899b18721f144558c3717aa107c4f84137884a36ca033c06d0016019c2af8db280cf06ec036806703e207dc0348009001600146ae86030aca15a42d585ad0be607e45c1888b06b20e4410d80230106079409b87912a0d04de212813683f306ec03681f91062159c2b1886d101247220ddc1f100d200146ae81bb223e09aa09bc08d0c02158c2f9813719aa4bbc87180ff1576139a0ddc06d00ce002400581bb03cb34346d18cd11b2233dc6d0802d034a1e4407f82c3225e440c18141bb8b5a167c0c481f11062181404685ad03620e8c08a81ba827f34346d18d9119ee06941618b6e80cf07c40fc883100d2002c0028d5d0ace158c2d485ab05721aa4969943700ce220440440678c0a01b4034800b000a357430185ab0b5a0da41df88a7037204842128d0d1b2a069403341219b5e364441a8db480db01a400580051aba18142d485ab0b5a167c147835f00da048409f82b90d5250dc0c483b503c904fe09f8dd883cb06e450641218b3e01a41af85ab109a00242d681210312595458441e19a3237842b88dca824301b41af80051aba0ee414780690012002c19281e11bb234646ef8d891bc2368409087c10cc215b44d389ad11ea2484466830f09360dc46ab911f1a02337c0bf8e0c83c307e42cf806906be16ac42680051aba0a3c005808d0c0a16a42d6870105721aa4a1b818907ce0ed4542874903724d440818a8e827f378441a8da080db01a40028d5d051e002c04686010ac617cc387806d25de438c27396bf02062aea036c70f0b3e01a41af85ab109a00146ae83b9051e0024005808d0c0217cc274806d027e12e41ae8dcd1b92360c6e78d990dea1a2c32f81e30f8220d452892a8827f167c2d5884d0ac6314c62b84b1027e378c6ee8dcf0f221a2c95e847919c104fe41a81e080db02342f9860109d2167c2d5884d1a2e0d4c68e8d0d106a315a034c009001600146ae808d064a18042d685f30b3e01a415d84e903ca0a3c1dc835f031204fc5ab826104ee346c6608d1306a61e4437a820d00d909de2d585ad072209dc66c8d831b322c346a842778ac612e46298b0f0ae212c40bf8ce0827f167c2d68189011a0aec2b18d1919be372c6c48de11b4200b42b8817f027e2c14471826128ae355a0f2c08d00d20aec004800b04ee0c440f28353034a0d541ae8cdf030e4c646d0435d89721e446e6435596ce07c45bf41e58016002403481e50623023415d8136861b0af418841e5811a17cc0348601057613a400481a103c909de04685f300d2180415d84e90012002c09b82771982336466f81a50972079213bc78b011a01a415d82770c860c343de8dc6861b023415d864309721ef46e94277811a17cc0348601057613a4004800b03ca069468d8d19041a344c3348152841b009c07f89b11372231c47a88d7123e494404883031a0e01cc15782610d3a441467841e596be07c45bb41379b6233546878db31b5603fc01386690972054c4da89b912a6232c46b899d0122025c003813700c901a600480051aba0ae414980690d962d5a034c0051aba50142578a8505721a74004800b0ac6221444081e51a9a33546878db31b6a03fc0139251009223dc47d8951119a445403441e5800a357414987010012159c2b2856316ae1b740c390e303ca4d5468641e58ac606945bd95eb02fa12c2023c6730f6e1d12004c009047e08f46684009841a) (q (ReplayFast.packedGroup 6 0x535c426919b0db23044b758c130e5e062c0c1816923e92ade0ce88a905fa4a7c40f856b10ce102cabf877d002a07540df800d0856108c5fd8ab718121f9481f884718ab09ac136821705aa53cc1eb83cd224a07cc1f64ab78bb6207cabf877d002a1dcc38e919929ae21348cd887b156e19cca228b56833b06745464c4f8cae1e0a0cec1d50339142e00781f326a50676506881f0c6a15ac433840d115246bc92b819d032e42240da85ad0a1506760e68c4f16462c641f88b3305ee103450b923f014231540ce8e8698ab07342068197036a032c84485a7189e2c8c58c83f111522cdc1ef8c5718aa487a62bc56b02aa2c741ca8ef498ab207c8d7840d07ca0dac31f8f01217a594c34b884c98a7032c89f4c518d721e9a627c41302e64222285c6290a15312e3a994d098830f6c1ef8c829873466452a94090cb930de17b85350f4d30ce29a87a4985b1c643d14c1f8efa55fa390c3e7258a5674390909881af4ca406b802298371dac2a680cb277d301639b87be97ff07546584bfd83aa06fc60b8a25242222da5e7c207244a18c25b1c8172c5d2d060618058966b0fa4433840b213a066438b4b0d84f613bc1f28b0c9663216c45c4b2987d22a3a592c40d2761289651281cd165d129e253870c951f2a3c84c4b2182ca4fa258fd5c502392c560f88a769623003cb5a4b0f8c0e18241e84b0d83e24cecb014b0b815e5442531c759016a298a584c7931fad2c160ec8aee960717dc30384e2816f02dc409472f813612940cd80bf2a011c8e391872e95ff0294a904abb87d218f255ac737156a530c05183b52b95225e44b85990bd613f255bc6790d0621320ffc1ff1b2652da55ad4c3220229a254ac71d2c0e579439e872b22452a3e86782a4950b207c4534a6581364872528c5b90b4e1b844264a4d8b6e06da521c4d1055928960e781d515dd28665e781d519411fbe2068867032e16dc2da85a92ce606da0ffc8230bb605ac430831307ce1fec457839106d20d9c426869d029219e48f987ef03fe1ca4141888b0bf2527a50ac2dd2209142602985a90c1a142460d49f1a65a29923b3c767251926e601c964487fb0ff44dc49cf874e0e5458149b39a92449c4d949bf85620ad475143fd87fa0e9c1d28b088a27032c2a6851313661824b0249b987fa30b458f49ad8bf20f524d5c81922d5268645289518f8e20ba496c0490d1a4e7a494cfb105863a92492c86107a9248e2fa85f90115143e21a84370a1e005248dc45d182124265c88b4d016e2f6247dc619137d02ee37c80ba8edf1dbc00a94a691c71cd49e548db8d06080413093812752433c4f18eb70721234e46d88d31db5236eaaa88d391a60cf41958fb491a73b741938ed8919b158cb5748c58aaa313a45ec38907061f4c6b248b1802e179a444c019001e0562439c0cf216521be01b80391d891fae2ea87ea906f152c6274835906a05ec0be8e26906b38140c08ed49067172431548098942506a3f5c62524ea2a2cb7847ab8f563b547d683391f411eae3d58ed706563e923d5c345065a3b4a162c6fb0f560b123f4c82307251f9e3f387e91db60cd47d947e986820ca476c47e79e6a508476047c580224faa3e1c32d1a4d1d26b19860c8e8f043407a8e5e8e8b192495847438cf21ba238ec779105255fa373d0a90ddd15be2b7838a8d2346fcad383130adf1a8c2b7468f905605cc1c98661ad9229140db46458ca64482321cab515621c6455b4641879a4e441e9463d90c217be31393468b8b172498b456f845608b441595ce8adb21841f387168acb188c2e991a08abf154439f84e489d713ac12782551e7913ae7e4824b1ea912c6311931c8937176493041178142151c0658116887b0fd4b1a437390ce0f5a0e9c1d303ae0dca20fc04d169910060aa8afd06cd0d4e1a98f030801106e59a81cd17d910061d6839916490f1e0ea81db15290e8e39c84e8873f0e7c1d18fbf06523d0a1d1c343065a3cca1cfcfcf1e6a0cdc7d94379874a0dde177842c86eb16ac38291b886e7074c0ec81c515590dae2068e6686bf0d64a95435d8cd200c421e4355810603821a9c3531e062c221a9c39b1e0630c2188c66504a64212187caf10a6a2bca185caf315c61d4c57642d997a2076457542c18c6a18cc1e742bf8fd61f4a15cc62709cd0ace33b90bf0b761b9c146c5d308ad09de31191fe84e3174c2dd420f8c46496a106cb3126f216fc2e28b3483f30b4c08a41e7827624b20f2c0a309cd078e00892b28377059c956925882a7071c5a9413f8cee19d48d0413783822bfa092c1cb1681048e0ea81bf181101c65a081d5181101b60df81d5183d01a609c8af080cf44048d04047807a5912006c1d5037e3082005c403230d002620480d4800b048c0028d5d076a002c0338123064a00240068271008e079c479898711d224840028d5d07720f9403485ab0c06229c19286050b5a0dac1598125223e06e40368c5117fe0fd4602406d9b7e34446e08dbd1b023654335868b222e0e7418540698b5616b41c7406782460c94004800d04e2011c0f388eb123623a447a800b000a357430185ab0b3e1c04442829716ae0ed445383b900ce020ca1b828d055e01a4458806d28121d0a034c78b0f760c0c0838dbb1baa354c6c2837900d1019e0028d5d02460a5c1dc800d04e20c94004804703ce23c446b83b516ae) (ReplayFast.packedGroup 6 0x1ce46578cb90eb219644fa89f913fa1b0c4b7894b06f2311463083e9193610e42bc85750faa164431e8a5109f9326e9c594c319364bfc6534c7183aa002c638806d0016102466ed215083533460f88cf72b3a1b2c1364c6598ca0d9a62cc28305021974011882d28c529fe40290ac94a3127c65347ff8e9a144a0ffc1d50016074456a806d0836059c8ba8a7f09de065c091d2ad001b57e4011400b80161ffc66e81ff024606fc00648bd8e6a58da006c00d24d622f2006c8af001922f60ea8c09122a0f82005c7ff024607fc66e81bf00150d8606293b929fa07eca39400b915e364c2ed861d14a2208c0b5800b062652dc1c8836115a222f43ea81d5001a464c8548c1107be04d42e08a5a917b05ac41183130722461c00585db0c060c4c411884d0da61b1c3d887b7117a52941da828318b1330e3ac8c1494a322bc27785db0c3a0754006946f122a292c60583df0cb6500c3ea89f513fa45ec4a588790e1e29445fd8399085a0bbc90b8c0707ca33449d04a5194a2063261cc52f24191ffe0df819d03fe34621b0c16b10460c4c1c884ef0bb61b84661821b043a45444269125004630e41b087ff051642da68cc1d518453456410881d2a3d33760ff8a0c98d30f9466e4abd87f20fec603491587ea0fec605491187f20fd4634489787f20fd455e434f98e631ec6338d1510361d641a789151222244c46491bb13f2225c1c04d1598f6319c3ac834f059d344e2f9860109d1344640d86589a070bec17a8c2883ff5ab409188af03fd25d66338c7b0eb225d2680c893284a336e3a68513165907fe0ff81cd03aa31568bc8b228bd3075459c41ff83fe06740e681d516722cdc0108b1c83ff048c0ce91890eea07340ea8b1916722c8c59b83f907be500c4fe894b0bd210b40ff892a8bd307540e682ef160e07fe90f86e103e209b20d0c27b07ca07ec1524123824607fc0d04309819658a20ffd6ad06a106865998123833a17a40d081ff024634040ea81bf18120f6c184873987f20bdc39c412383fe048c0ea8c548e7344c41ca923483ff5ab42f441a183aa17a42ed812319b606740df81a12d5a07fa393c8232cfd07fe6038d930bb607fc20b8c0b226227d43618739030604d439347399816301c1fc8bfb07323654aaf94008e4f292c3fd85db0e4e1a5460991411a051c9e67d87fb0c4e4bdc39c908d0e4e46e4367884c8bd328342f48123033a07340ea917916722c6458e8b23162e261417b913107b648d22f4c12319b606740e681d5167207340ea8b190ea20bdc1fc856b03d62c8c89889f713f246ec4898d11084e487c2f48b07040e24c4167815d015e4a42688c1cd03aa2c64591913113fa252c1fc856b2df62c1c90f85e98ff607c42f493f926a533e635090b88247048c67c8c0306a307541a84cf982462cce0e681d516651dd692b8a8c83433df4611412399c21dd41ed8c03024633843ba8c030bb613bc0ea81bf28de109c21481a1242e292c6688e828eeb33849358ce118061dd4a37819d0ad607540df8c091816308c09d881b07ea0e5467c8bfb2df625044a1918d0d86193c44a8c150e9a03349b695851826340ea148c1099f3292c0c1818d0f8a05a40b2802327d200f408a8263019a0b748478c150e9e40f23bacce1180651bc66d8cfb0ff6338427783e7033a300c68081d5037e292c6058d0319f203342ed95f9031a1a542db8169109a008c43d87752145340e1fa881b1496305432789fd12965bec5fd95f9031a1a5494593b902d2450408e8a650aad34060ea949899f7218440e831b057d33e66058bfb05fa0e647e04cf787d652ba679c6272349338654692571419337e41194a899bb07c4a588c6598ca0d92005c16b00152b462dd86a715a1035604e80a5252e035266dc19d1169335e8b4837899a35b64a7e43e187be18743f295d907c1333e8bc8a0c962f0fe41fa8b1694b7490c2bb444f8c4e423422784e0862b1f9465d4221a58a216c0b5882b0822564c3be91670726296c8608221062932fe39e9440833b067465f806c998f1fcca6b42e7ac260b9a65fd211197d330e0a48188816f149405b4cbf833a106a658c82b082652ca641c41511ce06cc00a887291cf105447380db190532a644288b8994720ac2098b30990f321c8d74b319662229a650cea723623e7a643c40d190716e40db4c5f881a065c1eb441b83aa106a62bc4c509aa1832627c2a513720aa2620c01902ca4c9a58ac2a52af60aa255bd0b1270913c634584f092eb31ec63b897518f1261658e839516450676456819c92572c1c1cc8b228ee74ddc63a47158ca6313a105c77d002a466a0cec20b033a1c46908946e84170754105819d24220d460df8c1c841707543b9819d1152315c55b820a869f559c639420b9882187490881bf001a30246038a470276082c184d26b1815082e3f283f1072a10b43c3894112861c6438a8711125e24ac361834f06a215dcb698579061200d4912820b13092ade454819d2d5a2adc0ce877318ae06fc908874b1816176c90b83e5162a3f041cc8bfa98af1dcc0ce82f72d5a31560df8c06956f0f7c006477383aa2adc0ce926b037e4a7c60588a9001a207c31a856b10ce102cabf871d0ee6302409d83950fca292c2ed8d631f9e3b6c4238c5517f659248688e1c8ee74a7c40f957f0efa30543b9874d0e3a292c2ed84ef2332)))) (q (q (ReplayFast.packedGroup 6 0x2c649d8830504de0bdc1f880af06fe0b344898932965f255c3c5811b11710b0e16192fe92af07545468a0d1666285c59c840d247e26bc04f87b5023d193e1fa864e84f3255c13c4b2d875e0bbc91a9294965718c486196fa96270e745894b2787de4852589d23d2b212bee3618c68959f101c8b3413b8c3a04ecb4a4ab58d6e0bf45894a7f85ee58bc1fc923494f74d941e94a7992de492a528c6932d09143e28793c090d721acae347ef8c6a1fba4d0c69f13411a3e209868e8747189c1d1455f8146157a447c88f001528de2e1936a935b091c9ea431190ce317a014c02906210d7625c835c930b21a466442bf903a0afa4b2c3592a7924ae2ea8a36859300ec16447658a9229ea08dc83102351d7e3b2875f0ed6005432e491b8c925a2a458c4072ccd1ff62e88a78886710cc9f2476f8b6647023b3c6332a9d0b0e16182028ec344cc24c472180fe578a32dc9670b1d15e60b485ba8893059c8f84447a02223ca004d297001106f63ac81bd0cb10c6618c9282883705149b841638a1a06da036c313248d002e0ea811b00da058c005811b09f632ca1f0c633105a427a1bbc54914f6111c32e4375a7764f641534203893e29420dac3e7062629fc2a692c518b254c4a4f93c10ece17e43b08720829f05342ea814e82c7046c20d414f831207c4afd411b829e06fc0ea800b02365ab460b81d5037e492460488ad1846176c4578c2102c6301c0da9311181506d61ed85db0cb606d43ea8bfb0dc21a54426416383aa06fc52588af184251bc0b18c0b10461ff44d6416383aa06fc9248c09115a308c1fa839506e251bc0e8886d0c42500c32d89f513ee27e449f917b237625bc567870f0406485ca789269182a292c92487d506ea502c13d83711812158c2ed93b922c630441bb820506f658e4182833702c6112463a83e1229911262f885fd0bfe46841eb843922022ad4b3182a719ea348c6098d41011a02ec85243e1a4923054525940b2772458c60883770ac6176c458957486ef09ec17282e9156a1d3497f8c1286eb176c2dc816502d253f4ada91010b1a0d460a587fd0401080e3b785b9031906d61f881b48237053c0ea81cd00162cbc6708203039a07545068c5503aa07345068b19115a2ce431083df10a20fe45468d0113ea45ec8b287d5159e1c3c4fe894b0ba6285c1b8881b06a20ddc37087bf0e9a487c08d8b2b06ea2cb424f8c71164e458c9e480af08b657fa1bac0cb0239046e0cb85d30ac618dc4f58623234e46ac2b280a30af20dd401f811b252e494a1bbc92b06ee2c1a1a8c5530aaa15345958b2715f62cb2101c8af166d053e005814e836b335ca01414f837e07540a781b524d606fc27d81d51816080c611924918120d441ed8739180e292ca37818d030605940b4814b27723ac490b420389f60d440ea81bf04062fec17e92490c6a302460583950ac6176c1f08c072abe48ba1f0c20303aa06fc27d88a91842207c31a8a4b28de0d442b185db2afe102c38e964907c2485cb16926927710f863be8c1514965a9c3a685db02960f842c68c130872112448d8964840713ec0ea81bf149651bc0c681652492060c0a585e702d222a46048c0b072a0d441018c0705ee0fc47e192171d6203044519265182913ee0b389ca836b5ab460b414f83aa07345068b2f22f22ccc0ea81cd1646053c59c84fb036a2c7227dca0d03aa07341ed87390eea2c620dac14f141a13ec45a414f839a075459185d30ac6283431b8a8d029e24ac58392571632557c10383f1081a3e1a0a7c1cd03aa2c8c2e98a17151a283459981b516320bdc1f8814f130a10347e1414f839a07545068a8d142e174c0da8b1905ee207c400940911522134b598b370d562c9c0a78b2b0e3214c43d489c329ae46bc4b5874d0ee24bfc596414f83aa073450b8a0d151a5adc0a7840d247d06d60648415036a17e4b5c4d1b82ea086c1c84cfb87d209ec58a4a8b87d648cc2f749ad880605ac1c7831d28164ee467d4289851233da3b7c5d30ac61b84136826b0ffa213410b82190fda1dbc68d90b50cba0a244d681f32a3e51943df94130e1a15542558c41004526b61f690f1135a2a2a68dc0150a9a143a67dc393071e088c18f8cfa9a331c34ad785f5233e46a23fec5d30ffa567a67dc76f23010b9e13d82e694a3146c955492b94a224aa51bc14b146d33de1e6939307a532ee31195af197e2a2a101c81f2afe1df400a871d081618d42e985632d4e4504a048c41040653dc2c6855725b232ec8478118840700542b1814b277233dc63a826304060b9267bc169022a1084a7e83ec99bb1d4caed4cbd8f424a6c4e285eb236d32ee8a090e504c532e6105957e995f0b543c4465b8c42196a653c5d310025ac2004c1970011326e8da820a991342d49514c33a3fe21ac85a91b9213d13ee27d83e71002065c2b1863710c230cc312941d22224262638c759037a5092630c7590b265a92622c5632c1e43f2619c6370c4a065c2b191bd283a00fc3fc85d319f64bdc99590fb2c1e46e432e8c2f8d9a213256ac14502652ade288801494a30e6c1d68c2e8c7b1c646194579814602f42528281214d0f8622696a70ac907fe00a93b8833b4f249c586e3156d002e0ea800b00da002c0ff8c81033a32f463883f907c232ec1ed813b055e18740e8841b19ba45e456a816728e2322418480af1036) (ReplayFast.packedGroup 6 0xebc42d9513183a1adc17e95930ef202b209fc00d031e05ac09f91e9181104fe0068c071156307417b800b031e20ac0b583a9027e305c0f39223060a25fc1c7894b2d4104feade818e808706fc0a781d1001a063c6118aad008604fc0a48a4b05872c346004149801a2fec005818f029e04fc61181d1155a010c605839d1496046c205871d11560fac35b81488513292c387908d0f52304c298851f1822537c60a414987ce13bc81886e90dde455c33c966b06de05242b6413f829e003461181d1155a010c09f8c090016302c1ce881910b6292c0c7840b0e3a04ec60b85d50c4a0a24b7891a9007e3004b80827b07d22cd4a5095948513200c3f888830512197209fc00d181200345fd814f1846074455680430016302c1ce8819031e046c38e88ab0a120fac35b813b182e02b62ea8625027e3f22021c00b001a302c1ce8043180e0f9c0568fc0808700346038043015b0bdc1a74043801a302c161818f001a302460383f100160e7440c885b0c6a292c09d842d182e25044a285630c4a25ac4b388ab183a473460882cb0086304c2c380ad106e04545858c148b0f189402192690ac60fa47e88f8d18de449401190c71d610b0e0068c0b180e2fec1f8800b073a10b44a08945125e259c5e7834e829f0b0c0a781bf031e00343a58c22829f06fc0a745098e3a102c5fd858705fa1db460e414f801a308c0a782c30236478c005800d18160e7440c85b9001600346108621031e046c8a691f1026a305c508956e829f0b0c284814f0e96063a0a7c2c30bd206fc006818f0016046c6108c0718161884177881918022fec0f8814f04da305c50886ab14e604d41f290c88bd306fc161800d031e002c6108c0718160fc440c839d085a25144b393572492305a161c1d1058614222c3c2e718010b0e0df800b0236219c16191f910a600340c78c091816206409d91e3182e16e44e542c3837e0b0c006818f0016046c6048aad1842301c1d487dd0b0e0bdc60e8c012622060c9ae95d70baa1af46088c13182e20347f14587823622e40069217001600346048c210fba0ea4525882b0c6a063c08d95a92b4e161c4068fce8b0f05ac2b185d5083616ec08e850d00a656da161c635001a063c0058853037e292c6048aad1842301c6058621103204ec60b858705ee0bbc60e8c0117f649a4aeb8c130b2a30541618c11274a4f1c63794fc858717348ea89d512d60b0a2cac54d023e585408e458790320fc43ee8a49148e10b45898941128616542e6892f22f630441c09161040e304ca8785e88a130034a4c43eb98460d3e4558c1c83471754aaf400d83aa00320cec6270e664d6496d93212602222a091c3e90e6a4262006c18f1806003206bc8571335003641e818f22f206740e88167032e13bc0068a29157e45d4091400d833a13bc0cb816701ae45d418492ad002a003206bc19d09de07440b3800b15722824561839d03464a44afc90a923e2035c562953b15462b34447937d15ae1ad41f58ad28347002c0e88ac3073a067455c83e5140e28142778911064a205c0b3820d1566081c94880af1a4248e41ef81a3033e2b5c8e78aa30b8655bc3eb87df0a1258bc1a78ad28a13081c40b89f713f2259c8dd89132452474c16786b1124e1d54323434f95722b5c39a878b140e2824502881702ce3af432c87550eae2b344cf80d7136a052438d8ed0833b45e4005881702ce214c0ce8c67027631b20cec00b10a6065c0e8881702ce06745278c4d157204ec8ba92ad142e316a0cec34f03a224cc0058853032e205c0b3811b0b0e0bdc0ce813b21124a44057850922ea0c249568015142e32ac5fe87590cb2575c4fc8a1912de06f424f84fd192e116c2ec93c88a1302bc1f48861032e22340b3863715a62a8c39a85630baa18943068509213212742dd87f127ce26843df85190ece2b343ac92b70cb106760cb81671582297c63f917506124ab4aeb8c7b142e31e40de819d18ed161e0e88933032e0d3c0058853111a059c08d885507b6067c5608a5f22ea0c249568a1718fa22dcaeb8975033b17640ce434f83a224cc0058853102e059c2c39291015e0d3c1778c2b139604ec61e434f92660fa400588531222255c1ed8ac106120d3a1f5c3eb03e24e0c1418cd1077e4852512c21109521d6a50bd40b241d255ead58fc0907b20f40c74875a6560ab241ec1d103aa059c908929115062b6406180bd107a13bc006483d83aa48440e88ad902ce4a448bc80c3150620f242ac3e91f81079e30e800b0b860ea40f3413f827e1ba2429c3a9073a31ca41ec00b19160e74557816722ea321409d8cb70baa502c8fd9172841b340c1068abe8bd325144b3894322f6250449787dd10ee583443a883b10aa214c2e692250cbe1a34953420d85ea0bbc55941e78fc2079a0c7d21f023617a40c7878b111a22da0c7c00b0bd2046c0ea8a8d141a2ccc8bc8a1724ae065c58b818f1632255c43083e90e6a2cbc4fb8967237620f4900820d267e1f5451281f127060ab404f923f077e52c2512cb1916462c1c10382ef12623dcc0ae8d21036120f6591800b031e205c58e83db02763f0451282ef0c4a2c1c84c87d5107a20ec91286ab26952cbe40b8ebd0cb2336a4abc5e91267223408d88b28bd3255c00585e9165e0fa40ea8a8d141a45e44d791d1031e2c8c92b840d06d618fc3a6815d1032)) (q (ReplayFast.packedGroup 6 0x5b447c248c3918608e4abc8f4e9187385c11b8e4286ab01441aa4855894250ca41bc83710aa40c411b8f5c911f223c831847b1c9d223e23a84771ca521e643b8f4706563b1a43bc32906823baa42ad3f5106d214e4298f5d1c2e096c7a7485390a6093c1288e5290a740c41298e42907b1a3433286bf276a50ba014c66504a6527401442718ac609c241bcf971e3609447c247d788ca59623aec1d915ed1d5607b8ea68e9757845c94721ab420bd41778a928c8f1c8432347398cf2230a399c6372d8d06e694b81b88e43043407f8e9a8a13142472880fb1bf91c6e38386a3195d1af659f80b1152d1a4e436871a812f1a4c51240938072010427440038126000c04b462181be188488546b1800a33aa323cded020e3912280c6330a020f12318c8c10aed188602780de8c3b36d46d585711a1d17a62f48e5304aa40c22f4c25904ae390a2c3c1092dc90ad649482b7056a3aea2bbc2bd288d15b634586931f2d115623984548a13043407a8eb881bb03a406e44a98d261d74a2e44338dee0ac49ad88fc84230ac410843eb920630d21f0c48b21c90f7e51a8aca87b70ac434686c1130e23f21c6d25109522942035c0f500d50de60188107096a4cc404b4377806212e41ae90db012d0d8633e92d880bf2a4c56f805f16b90d3e34e924085970e3443b42c388e61562145d1e115450a26282930c816702cc577422191ea43ca0f7c5d7134507560ea874f0ea22e3a0f3cc8f192614c464e40b395ea2be451b8af6816302c40598b8e83ab2fd45cc875317c1074630f8878839b2fbcadd8bd0837f160c87d41b599a62b420d1c82d14ad068609593e8833f0214466418f86720d141bf401b834e006a0a7c5630e4105262198492827f42d453d413b824e4f3a08dc9612bb904463ac8521016a53a206bc0af0221002e0e6800a815b20640af80ac8177086c13340ad87e20dfa005c1d50015010e40c839d107d003620183e904f6468c84e831f21162c54918400b837e02b40c7800b01ae003452582c328dd002e021888d023622dc06b80ad001a010c604813f031e002c1d488170276305c5258c0110c218942ea83e911c61cd40f996370ede062a056c0d7001a292c0058043031e2fec1d780bb015a052460b888f23ee30820a4c0ad017631740c740ad801600345fd83af01ae010c40b888d0236302409d8c17015a24ca05dc00b001a2fec06b8043111a063c08d8915181605240a783d907be3084600946f116e5c0460984ef14960d848e78c1704f61cd4471963703424bbc04c94fd008a03a405d85190a9a155460a8c1112ba060a05dc3af2cae304497d843b13aa3e9c7599041231a02ec75e414f8016035c006818f029e074455691cf182e170c5958c1d075e292c60083e709de473cb8083610e6a238c9778e431f823abc819902d04b2233c81887bd205d053e005800d1496010c0c7811b184218848bf940328de1f5450889f713fa40340a689671296188c97d96fb182230749d288c52b7249a4a7e4149801a302c021800b17f60ebc06b8817111a046c604813b182e052461080ad8c4a300405688b682930f6c00586210fba45fa06bc149001a053c610819f18120f9c06b818f06264fcc43092c50086292c44684ef06264c44afc94c72a4e08740cd865d0516527a0cfc0d7031e010c006800b102e0ea409d95bd182d053e06b818f02d6010c0068abd0016205c31083df23c245dc60b87dd23e230220a4c00d00862af46038bfb0292308400583af031e035c40b814f1812473c60b85c3033e55ac60e419f9842473c60b85c3075e05ac40b946f033e27dc4b3883f0d7642a4608419f98023084277886102d6301c5258817111a196460a95f90369053e0068043157a301c0a48c2100160ebc0c780d702d6292c40b83db02760de453f8c171282251460e85630baa299c8c689670cb229ac60a8c1107c20dda0a4c00b07be2cb206bc043111a003420b80d7027e0f9c21040d7808600346058149027e002c1ce8817031e30241ed813b182e1754600862510c2302c6038c090e723074436839d111a105c55e8a4b1492291c1f4873502461cb482f8fd10faa1fc417a8cf7155a0a0c32e86cb20ba035c4fb8967267e173460884672791035e8c280d71d7905260068043031e04fc0a491cf00162af46038c0b17f6305c2e1819f183a0bbc446841703a2053c556419f902e4d3c8ee8630829f301c6058bfb040e3ddc6a48d211366330c7f24149801a2fec0058c0b073a010c4468417180e2af440b818f181204eca008d971b2a068c60b413f9266010e0df804307b60f7c1ec81d1001a063c0058a4b18462ab46108c091802473c3a58cc7182e302c2e1861d10320e744558c1d027e2c340f893532a0a09b4603821f0d560fc417b908b107e3f0c15289d7077e2bea09fc00b18460f7c61083db181230044558c1d182e170c6058cc707b2046c5fd82fd0c621adc4ee89c9027e1c74916827b279a0a24547413f97f6002c2e18c2307be30841ed88ab183a302c31889dd1202275c36189d5125e1adc17e839d103218745238c0707e2081c0cf837b04be09742bb85750f8200ac33781ef22ba474a021c1bf008502b639a8cfb0245010e0c78043029e0744006800b0236292c6118aad10b604fca899277183a2fec35b83af015a305c8f38c0904423002056d27717f6) (q (ReplayFast.packedGroup 6 0x20b42dd846f107a19545a582ad054a01f420d80229697158c2ea816b0d4e1a6c8e7862504d6019a3c9c7931fde3fdc3c78ff88f272d2c3cc87931ff92d2e5a58ff098df41e43cb879d210130be3ca879f20f920f639f8735105a31b40b585d50c4a158c41e8299110210fc6179594907b220439f8735105a05ac2ea86250ac6162c21f883d185f56b461796ce98db05aca054c6983fe0baa050c5630c460284ae44c67973a2e9c2188ba8980b154c6024c659f223f3c11f8e4a98bf066c140892498a3188c21f42f385e6314223fc06308fd316eb238e1c83ff03340ff4c5590965aa243bc6cf2a591af6367826a816b3ba443b833d064e3b0a058c6bd016202d45a44c5380162eb2033c5d500cd31369ec93bb055931060058ae68b1f163c8d34c3d864e3eda607c5370a7a303a18accb519020c546594c338ca61b3c410967c98571e647eb4bf9961e2fe41e646418c8242d4892802307a20c8409f4c238fca5b4a610c36f02560d9a4f3c5d713cd2f7ea8896c12d21019e5ef8066983b168caf647db902e1f6cb0092949723184c9b442f1872e2a8a12fc20705e2097a2e7cb9116c9172e2e585cf17d92e465f88bef176e2e441ff8af0982f18242fc84e3053e138260acb43040e2cfa609c12f064520f601f883c98232e443a88bea981754e417582e50d465204b2480192d99302640b93609487133c5214c0780720802320c19b003a1902114c22b0452194c00c832287ff53e41ff93632525007e00f8017002241da600c3231e9929864118a6107252fee422869d0462015402b82708feb1fd4a6b4bf989c246442714bcf8a5e45aa420c53b1081036606c8bce97bf43440c1414988ca534c0a44bcf88da4c9257fc28b15fd2d06011913316812e4e8e3853b0d72588a0e1c0cb0385179e00780190bcd2d2e3c68ff293cf208493146418502190213bc56304ed21d629d86b522d520f687288748e1310140cb828b1666480c189870885f30be44f3423b847620f2560c5c12b3510d621a93c29423002c5604275847209d20f3c1e714212d160748a8c90ef0cec43b49c182ea270259cc28b2ac92cde14595568cc3104c330435585a60d523f5d1cf0fd52cd6145920096670a2c8cb4b2f851643b21b6c28b06d90da6145836886df0a2c1b7436785160d9a1b2c28b06c90fb614583ec86c313741b042bf90ba0afa596c28b20f52cae14591de9647194465d4b1d8c6630ca2f3c5e702a12c1e3258d18889f1924227441f8016107a56bc28b18c92b362b48c40925b091c49641ed856e07b251fc205147d0f9e4c2887b1099033e06d8015019d0a2e1f3828a8cc305cc3304aaf8942151c9d591ff032a064c08b8022947b0e745b949e7816a57d2145c28b15ad24de0058a3c9203002c5db428b8516240244bc9e7131d0f960058b5485170a2c58343a182d6461a145c3a10516002c1f2428b926e2abcb56917907b2076c6018449112e0a2a557ca8d126f0e841ec8acd13da48541848c0322f20fbcb5684490016214430a89370b8e2abc21e852317ba47845eb4aaf80162abc5dc428b80160a2c5534b19813e4e92171c2e30f7d2c5e0058b4c962717e48fe4b0d80162fe21f2c3e517092c2e0ec8af895a7002c0e58b548743002c1d08ad3160f0f940058afb83962cf2566c00b03b22b3256cc1d915e91a46203869094c3158c2e98ad0839f14a43a98a6082a720042e989f2826f054c09b8af682a7073c0a9490180160e861f28b7c84bf0e8497d86bb00c22774480825e95af0f945c14ad383b2002c9088acd87ca2b82565cbed03962d42562d17928dd29360658a4d18a52b0e324938680bb017402f806115d12b065608ae5072a2b9a560c39b074e2e6a02ec17900ba017a55fc00b17bd2af60058bf29573002c5a94ab78d722b7a559cfc320761e6c81c4aaf80162eec8f08bb48267050c0994a97a7720472548c00b16952a3e0058a909507002c5a24a7b80162a72076ca7b01da5a3a53dc10901f2040c6f24a7381060b4c69d4a6b9c9604247e74873836621ca435c71d081655fc1738825197e21ac65f865d03ea56d2533c00b2c55297e00583fb07ea2d0a4f3c93f22f6279a0e8c71903a1296e064811494af4c445a14a4f88160dca082ca1d1c6a04146f442cb90a2205c16591d48c3f187c8bf4a4b8b861f6c30d8a5a949303ec0838de48203040472d4a4787f62cfa49bc00b126e2e2a51acb9517ee1d645ee493780162f2c5e38bc9126e2f02514c06f167927a630d87db0b8627a2502c11f28dd1bb623986ec911f223c5024a2587be2b4a511c197141928466488c99194a146c6564a09881a2832503c00b17d928168338e5108f2418221bd2330fa6422a0f3cc8d03cd10d621a8437156d1ac63588d668c8f191c7178e8502023f524e5c7c72a311d5635182d522bd0ad615a8ca08bd317a47eb8fc104b638ba284c5090eaa38ba4dac889261126b632f89ad0dee4aea072c44301c9029e03e8291014d161e2c396e68eab1d547ea45878b0e03cc75349b380162a5a13ac27511d2288a4d1c5f92bed2686880880725dd267e2e985d721c525fe2fb910e92eb17dc96a4961836228324aec00b15e5255e0c18a0c92671a5c85e49298bf24c0a493c00b16cd24560058bea9223002c5c848e38cf22742467d11b1b211c0e3818780918b0d0c83548c39186) (ReplayFast.packedGroup 6 0x1972011c0150045273e00a85530c46158cb0b492780162baa462c1652251230633b8a5890d30b4411647e782a2055401f96f08e7f1cfc14342ad855a0a1a3e0c7c1118a3d6a3e0c33b067e3daa375c3a5139d19b60058b468af3002c0e6428185020a1a1f6c4730dd50c3600a85b30b5a013c89290c7004509e63368ca90ba6005413c867b0cda05dc1f6829d0fda0c3437d941f2372197430b86970d4622d4a348e1d04ca219c65c8869124e1fac1dd82f70fcd0c3613c866d02ee0fb414e87c107661f9c45a87ed0cf6158c1f6829d103e32e4ad388470af209b418648698ac644442bf954c8f8322d440f931484f319b40bb83ed053a3b3465494f70ba6163433e82788cdb19b40bb81828cdb283400a866d116a0fb414b828b081a0c440df8ca9103e21348d786730d2e1bec9c7865d151a103492b8a4d29b119b645a85a714a6160e8e88a0c8adf2d942b2c1d915bd06fe33d92fc82ef0a2c0bb815514a606fc45a881f195106fe145817702aa22240df83ed053a0a5c45a886711722134596867b25fa0c442b288a722ce09b4a408e1d28d51596203840b04da15e4a35417782ee18d445a4177995206fc0bb8373903e22d20bbc0150ba6158c1f68297109a1fb42c188b50cda219c65f8177076e103430684a50ac60a2c1b98565028a28321b9c14b141905de14588670ac6229c35186a10b76049c2b7908706220dcc0cd8565001e052c0bb456f996229c4506438b871608742b7466d8c6a545c1db8c448af308cc62d4565802a0544011846f0af1130e083935e837f22d46548015037e1a5c14586730df61974412941f216a512c6af83ed053a211c52a91b50776212c8888565111219b460f87c109a6130cb4947c185160554444884b0d2e1f04375847104c616ec8478167023a51ba3e0d30b09251bce1d2839516b519b6a2591110d2e19cc38a935323fe1bac26989e4837f06fc42388b8885f072c54841bf837e22d44348825236a0ecc45341bf802a0fb414e828b170a421c0df8cbf0d3a2cbc1cf88b50e3a22e4367830d147e3e0412482551c1d0c36493800b05ee2d620dfc673037e09e645a938f047b207c45c41bf8ce61d04379828b170a421c1f6829d052e0a841db88b50c6a102c0df839f0f8643ec3148581085e08f45bd8329068609247d290172052077403a82b704f108f61868f4b1e4a0adc1398907118222e45fd8f17047a5174709430d865a39dc7988f7100ea30d448388c111722fec1868f22885f0e7c5638f271eb239bc7a88f451eae01d43e0842f0cda30d44868ef311722fec78c4ac7873e2df45d38337158e402c8018075186a241c47688b917f6077411a8f80974f0e7c7d6905b208e01d461a890711da22e45fd8c6503b91f0e3e18d2b1b4a0cdc6bd47c3974e1f0c6a14ba786520d0c6c641bf85162cb40df9552970b569c45a4b8382d628325c0c5db10990c56145831496ff06cc8bc832306212df65bd8e99066e3a425bdc32906863a525bccd6b248a3422564cac71f5a0ca47d24ac786860cdc7d04a2580162f0a0c0c17b1cc905f60be81811bcd14e629c8a2520120ce482c4a258a720d1419590268a733c4c777832d1df914ae0058ae487bf14e41ef8a250a4214ac6524a25944a14e629c8ac70a5214b45644ac78a722b1c2a08c9c87bf32b41ef8537193d1cd639a828696ef18542e482ca924b24941f4c3e9050d2dd617b83f9246a256a43cc48308e102d605a88788c3f0f7430f42a5854a0a1a55dcabb050d2dce0058ba696e31c145834b6f83b22b9252cc5f72765282e00a934c824b002c09245e78bce060a127ce251f1e093c7904a0180162e922f3c015002e179a4bbc97714b124de1fc9294802b002c00a94fe91230fe44484015926e005400581db03b228041848a0a96af2d5c214842b20652d5e7ec84271f952d2eb3a8286967b171c9ef4b279c560adc72c42a985520a1a57dc7fb15752b86148829b07990aae1558286947b128c87d84e0945307fc08a483d902e4792143c00b107a2b841439488878f2ccc18982d507150a1e1e3828722f22dcc1f894e2907b525459383c796fa0f1c5c081d903962b84b568b3c878f0f1c51e83c717062bec0e58b3d169622ac5bf43c7878e2e14514921125cd0f1e0ec81cb15c22cf460184fb16de0f1c41e4b4b850e14a429a853b16f22ddc8e28b7495f707645a58b8515c2484457d4a3d947a0a1a5a5cafb1696205c5c096ad25cd2d2e5ab870903b217245a58ae096af22348b7828696975ab45c04a3da2de2bea384c6152a390f1e2e1861b05962dc415783f90e1228f451b4287878e2df20ddc1bb035a48fa004c287001120f60058b7a905b20648e54655985e31ba2fec00b17a10df60058bcc80cf026c25282b880b7016c0b585d5239e18942b185fd0d4e087434e806706fa19523f5c00b16b119561f48b568bfb016c0b5841b905a088e1c983b30721016e0b585d50ac6106c3f582230bfa1a6c02d45fd82d6158c2ea82230c6a33145ab805b0d9e1b2c45b4223905a088c10e81b516ad106e312883d213220f441686550ca61924636816b239e17f41c8821d162a106c62c45fd969617f432a86510c9231b46398383003e3aaa639cb4b0ff220f4b67882d02d6473c1c98c730d960efc6274c73905a05ac1c9883d239e0efc1358b14969731b42b185d502d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dba038c28b00e10f8e00583e28eff1d1c72f80eb1d151af65c782f717b507de7ff8ff50f323fea0cac3f50d7904e60cb84092729019e0ca8cfb116a019c0208793007233cc01e8627116e454c09c83d90516221400584e509d2146424e8af3143607dc5f88bd91786026c5788ba508ba0e9c27a8973129610b41fa855fa2f224020fbc00b0abe34540fb8d188abf52ac58241f7801626344b594d10e9e2c2a09cc00b13ce33ec45a8067008200e46798793032a00f4579855f116e454c50d8be90272076455b8ae88273010401c8cf319f62bccb5681f7160a14ec3bf94ab131e1b0c4c6896b0c4e1e9438784e912ea127444587d526ea32ac5748139173932aea688d1497d333ec0338af313ce06545e186b91955279e67d88b500ce010401c8cf30f26065401e8af30abe14ec5f489e6995707cc5b24be999f62bcc50dc03905ee0bf439f81f319ae1faa4f3c8b50c4e2bcc45b8cf30f521e9c387809b12ea222c42491730eff2c2c3a78d148abf14ec4e1896b231a157c5f88bd917861174b278a1b015e1af690189008abf27344ca89c312d652ac5f48bd717821d3c8e385e129a114ee29d8bd90a4a2f0a29dc53b0a522efa0caccfb116a019c020855e81372fc43a78bd880cf33ec45a809b116e15443138cfb0c6e1cfc2af845f03ca019c3428af30c02128c63d8c8b13ce42fc3bf86548137065467d86370c4e22dc39f80a3013613a44ba86010946129463d83e9111654ac4248ac70d4e1af204dc62705161fec445923114b225d4089809b191b31ec0d84c6f801624041cd8af0966b167c2b38caa8f27507445b419599f618dc87185630c4622d43c984a5032a183443f8c6f00cd1e4e67d90e3116e22d43c98c6f133e1fe4311873f014632344bf8b352201323600c81f12d5a4f3a637c563098253323c9d0e319f622d445b87f929ee267c31185630d0a18dc64680230402064c09582bf17f632aa32ac7930caa1e6c6374bfb8ca2128c5fd4d318f7e1b844594d2b98f64742690c6cb2aed347e5858bf09a3307645744d1583b22bb2532c637273a008c532804109c5273e33184750d164bb2496c66308f224b2225c66d039617f2050c6230896153425093ab283618cc52989cf014256fa410c2431ee9207640e882116b22794445440f881e21ca579c91515c3002c0ec8caf15e50a1e570828695f72bec1434c5f98be0a1a0f2c1e5050d313662682868a17142c1434c9f993e0a1a602cc05050d340eac182868c8319041434c17982e0a1a680d397050d1ace359828695ff2bfc1434a4394860a1a00fc01f050d325e64b828696332c64143486b90d60a1a21bc437050d003600682868b2b1654143413f827e0a1a67dd5d7050d048e0918286917b22f41434b3996720a1a173c2e7050d33d6ada828686eb0dd41434a8b95160a1a649cc93050d2cde59b8286992332441434c8f991e0a1a06ac0d5050d2ca65948286989f313c1434b15962a0a1a54aca95050d117e22f82868abf157c1434c8199020a1a675d4c3050d12fe25f828699b74be41434c7998f20a1a66bd637050d31de63b828694d329a41434cd1a7420a1a664d3cb050d331ea3982869987468c1434cbfa45a0a1a65dd5cd050d30be6178286996f519c1434bffa13a0a1a4f2c9e5050d1cae39582868e531ca4143429d853a0a1a14fc29f050d07ce0f9828683f707ec14342a185420a1a14dc29b050d0a461488286852b0a54143429985320a1a052c0a5050d0a5e14b828685270a4c143428f851e0a1a13fc27f050d0a0e141828684fb09f41434285850a0a1a04ec09d050d07c60f882868e4b1c9414347378e6e0a1a153c2a7050d1cf639e82868e771cec14341f583ea0a1a398c731050d07f60fe828685470a8c143427b84f60a1a04cc099050d027e04f82868bdf17bc1434be597fe2f92051c0a3050d32d61fa93a69967100caa14caf922a072c5fac00b195e2fd49088b4e92f321441ee8978995f22340058b4f2d5a22da656d5df00452fae00581db17d532ae43d8ca999162132034c0691749329e34e874295932b247928f31065a3c9a652c8231943278c1c9401586260da2004c015001106ee00a81ba814300540504c9f802a4d92320c0150c81034e00a80d28d6700543594c9d802a4f7264cc0152b812d0600a8b40992f0054a974aaf802a2aba1f3c01507cd21ae00a886a90e700544394a97802a2a5a21bc015086d1cce00a8732837300540dc400d802a00322cac0150b2904fe00a813e942f005450b4c89802a3222591c01516452a2e00a8a8a99270054758444f802a113a648c0151a29323e00a8cbe81ab005406a4c8d802a329a58ec0151639299600a8a648e4700543914a95802a2a52645c0152371321600a8eb699030054a8f4c7f802a54c263ec0152b3931ee00a92968edf00543b74c79802a59da458c01511611c5e00a871698ef0054b134c73802a51fa636c01521ed316e00a958898b300548e141e9802a07a2622c0151d5530be00a94fc93c700544f1487b802a21ea5fdc01525992f4600a9416979b00548924ba7802a4c6a5c2c015247d2dee00a90b28dbb005436e4771802a1dc25acc01524652cbe00a9198958f00548b64147802a051a4ecc01513b129c600a91d890c700544314a53802a42d23e6c0150f99293600a90b693cb0054845465d802a) (ReplayFast.packedGroup 6 0x39dc34590af1ce2198c35f89a7120609ca1bcc1ed04ba1e2c6cf42658f1618d43198ce519a6348c8628d4109861eec69b410786f2041c794935f1ec907b600080fb04ba1cdc3c5829d054201c473587bb0f6e1eb479d8f3d1e823cd41cf90af1e7200c425a89cf075613c2001c003000209743c58297053a0a843c38f3d1e3e39cc79682b1020618e448189191c3a0c0a001c1ed00060974648909b199d08ee43188a683db000c355800104ba0a5c14e82a10516099401781ed02d60ff20f6c25d0722106c4138c8080071aac000825d052e0a74150807100060994017800b0de500be39a8f271e6a39bc3d688b300ea3d5c44681ec80070a2c07d86ab005e15cc001402f853a38743ea825d0e6e1cd414e8071115a0994005861e8007097435587310e4a32a2000c00107d6199414b829d054201c41cf8b7d15920934017942f00ea23c446b800301d20836005808e80070a741f586ab04da0a2c150829d0e5e097407d83eb000201c41cf8b7d052e2b2403a8665049a50bc4748903186a000c47989870e6e1cd43c5820d0f761eb445991b519021a24360823b20fe406c196904c8477041c2978ab080071994126942f11e6261c35587310e6e1e2c4188c91109a2e04933823b0d7e174c8c5868924ba000c014c26d045900061f586ab01f609743c5807111fe00043dd87ad0f5e20c431d87e51062097439b90af0cca1e2c39782a1051623d449586890d7e00a44d488eb285e37c2495cc81045a1fb492e48f584ba1cdc857878b0e5e0a5c47a926b045523d6418868900521fac5938e328fcb0a74136463b8cca077447989870c761afc23a868b0fc91ebe12e8001051603ec59683eb0d561cd4397829d263e22cc31a826d110a08b2000c8ff04ba03ec39b90af07d619943c582970542000447a88310d7e1ebc88c868d00071eec3d68f9d1cfa000c7cd48f5853a0fac355826504ba1cd447f829711660c44a354211ab4e22ca000c665134e26a447a88eb03ba50bc842892b1cf63a04000868d04211ebe3c586bf0c761a2c3468f7f1ef21ebc23a8f7a92570774a178e8891ff50e41f5c29d0f0e0fac2758e470cdf092471b43eb8f0e01c41f588ff0cde0cdc82a466f87d61e1c12e82970542408c7498fb91f4619bc0178075210a23a44818c350f5a408247fc3290686408a1f5c78701f6097439b8297054201c4857892b06523a4c80a8fb91f4623fc03a81dd0f5e23a41f5902092573f248218e971f56077403a800311d2412448187af186a414a47fd0191d2640540018fb8910b1cd402a826d02ae1a9c56887c71901055e00c800f0afa20342ed81568007041c25a81dd11e2002c46b800286f311d433183788eff005c02b87328c3f2dac5af8b6d0c3e2d6a07dc0fb12ae454c07d825d110a255c3bf88ad0faa002c12e87370e6a0b640388d1f11fe2edc30f8bee91ff347c038875d03b2187c573477f82e61014b4040fb92ae097439a8297062222ca078c0fb01e237a207bc0f70efd040672f810d0201236605b8c0e910b0a74762807090d701449e2434d9c2a38241a68e4a84a713ac12c82531e690256018911512b2236400580948a0718cc28147e5a09a0ca480d47a389a643aa1a0c3411d923dac1a28f5286830d0478483431df10d061a0834d209d1e1e3db825c8e5f09743dd872e84e718e413986f91ce91cbe0e682a1140915ce2e985db02a9096612c84ea839b495406481cc8a77180ca9c83d68a3f02dc5a4437bab4e21aa1b8c0b7151d0d4639a8af284f309e429a852906f909e62fe800b0a3e2f6212ec885041f09e403841d1816e2ab20e6cc03151905de1ca83a9181902de00581cb016e27a45f640b7816e49acae8416182d6208c1c985db13e629848c9888928f902de05b81cb120102de0e580b700e20e540b083f300160f645f883e917de07148c1806f00422bc44fa89f713fa51b45f68be322f646ec4a59639085a08140bb8915039a2d9410281cd05161a540c18351147d0736370826a82ef176c1ec8b7503a224442fe872f1256060cb6c8149828a008a05bc00b03965744a3689e917da02dc456891502ee05245ec41778016072c1f98071072a5744a3689e917da0fa405b820f02ee2d943a683d90f160bf4b7d8947139232ec0e694dd0bf905de03888ad03061b9448a817711462aca107c0b70016072cae8946d13d22fb41f48bef103e0fcc03888ad2afe245448882f72cda25044b5814917b2560465d85fc8293176c2a58148816f002c0e595d128da27a45f683e917de207c4338071072a0fcc1b883d9178622b4657820f047a55fc1db891105ee59b44a08943128a24bc4b586c311fe02dc5ec850b16ca1ae4103825d06f60cd419b96d30f0e2f8c13b81cc8a17176c0c696d90a16059463f8c92841f22b465785db00e20e541b8800b0e9a228c1078b65031a5b640b28fc3185e324c17b908f1222098c0f98a28841f002c5e1807107b20bf4b7d86b91286251c36189c9185a1e9c3d185fd0a3214ec38784a10146079410784e50c1e2f8c21c87e50ae527a60e5800b00de0fa45f7423d847a4c524f3c649186501c61458a010516002c4f38ba9143601c24f3c28b024a002c14583e91756299c1ec89e718a627a40ec852b09f62e8a533c28b14ce45e4038c1cb00e1286e005828b03b25ab457249e780160a2c3c9c40d242a)) (q (ReplayFast.packedGroup 6 0x311a0c3c64305fa2b6a09bc1e10c0a16a42d6859f092e124c3c381130af2061c0d881368fcb1d1c97147b982820d2c14f829103e207f430285630b5216b42cf849709261e1c3d78aa30f67044c0c389608f5f0bec1808c3e8737002c5f34141869611cc005814116f21ebc0028cee82831ac40a08005084a33a20a0c563064a339c6bc8d091ad600cc016894f12aa24844728a81028235841898d6307362ed2358c28b0d611ebe5bc800519c615c4676434b8e5e061c2cf85a9092e19e42498567069600041478787141a0fa42ca88b48697167c2d484970cf2159c2b187b30e5e061c3d7834b00cd1ece423880e86970d2c68e833d1b490d2e19f834b1a191ebe2b1861d119e1cc23c9c6050c06159c2b483d307aa1014191474b85fa1d2a3c3c7b30d9252923a3c7470e5e1de62d6875b8b3e061439d47478c0217cc3ad84e90526000439f87470a9e16b497088b922a21cea3adc5690d6659ac39d47478c0217cc270829f09c51cee30286030c0216b42f98a8d141a15448ba81b101862992398c00b15dd1cbe01e945a8df3002c5fb46f3899630840958f4d00cd14de29b8bbd0a7a2a7a29bc5370a5e2a7212dc25b1405132e1b7859b00cd0f0e1e183c109951b061928f4d2272166a345c56902524442344d2d703a50ff62d685a90ad20ff2332c5a30b4e0162331cea101e63842327c037030518ee3dc82ac8b7f147492f412581124ef41524117880654fa033c00b174a04940058ba516de065c0059179173618ec5d6881b022e2dcc5d285bf00e2596c1848b8717425a940338b9e8c77002c3c98ba48b7f002c33241178016045c31d41c39036193a08bc00b174a002c3448bad10ce059c3318a9922ea300c5c382f70b7e2e8408b80cb0386263c4c981b1173a1b0c4e485f90c0a18243458aaf0e9a2e7c28b8c4908da04d450b9429174516fe005816718062e1c17b89ed0d81073e2df86112956073c4c786ab0d86565a360c753173a1a2c35fc9c3139a25ac4ca8c4b0bc2471a345c78b031a319a344c00b0cc62a646018b8702ce45e45cd913113f227ec4b78995022e2e846318529173e4a44a5580af174614948b08b9c822f059c00581c3174a045c5ce46638016198a332ca990cc7076c5d2463b95ca07645d24117a652002c0ed8b3d15322e7c06585470942489c9d58117004518e65e18be324f22fba317c5c71871187e3258bfa87171de41c54595881a2dfa058c0e901610ade1d482b6805700ac496417582ea32ca1e3c403078d14962928812889f1934227458f806a57a22b9c3e918bd0f6e3e5865c836b08cc0da424184820f6a21bc73b086d155e1d78ab483ab0754579450bab4a4bbc98282ac89e347b452584191811130e0058bbe896b34843c4429d814a0a7202ec0e90016017220dc00b178d0ff602c802280cf019c53443eb9daa4fb47d6437992ee4a52080c00b0202291c5cc429d83e60ab2080c3f707f20f9207bc00b0c5d03c607b8e4501e20a746fd40f781ee04021a1c73f09c90cde03c805100450b2e5e683d4856f002c1ca8bb88543002c5c6429d8e8e2922059caf1016622ac57b40b3816645e457340b3915a2bd414e88ad15ea002c1508ae500de2b7415b80b32a362bb2059c6150b920e74418886d00162be442883f5280610f405989f70a4614744b38ae90b1e2baa15bc40d135e2e143d6809f03f60ab2150c00b00de2b7430a85c905962be42068420853b002c0378add0c2a172440c839d00e20b2cae18af90a461034574829796322e12139c00b07520e9c57a4265864a0ff212ec42b073d096612c83430652363a12ccd45065a34a2114cda7066e34b2083c107141a22b42ed884728de0634988826d02ca33ec14d81f31452165400580b70a3e2c5c59f8b4307ca318c3364107908e00041458a0d28de176cb6c8183031a4c44136810702ca0a6c0f98b0102b2008c514811f0962142c2ab41ed87d222d2083d0a902ca44a49d740fb81f6041c7e58fbb06563b8a083c10702ae0cac772878d1dc1055e7e4878d1f99041e7de878d1f7103ee07d87910f363c34810832b20a503ee82880fb06563c2c3ca8f1081f7407c3ca9024800729dc506400180021e1c3f2400180061e1c000825d0e621c9439a872f053a0a2c07d81070016055c11492150b9e38742b24157a2f2041e12e87250e62000c07d872f28d601c400580b7074a2cfc1f282ef07f23f0a07dca712b6500be2ea843f231646a2014c9b311b22442001c3b3000309743db810705420a7414b872f04ba1cd4000800303da099407d828b115a00bc5968885263e00a2017c2a1053a0a5c12e800103da041c0ab88ad005e22343c58071159246d412c8689190100be0178f5484b3096415b86f90eb626f44828c3500ea39b41968e7684b33d2c1968f7082af1eb412e410784ba055c3d6810682af0a74397825d0e6a000400181ed01f61cc4392815704b2386412b8e1482af08cc1458d6528fa524c2b38055190a29540ab81b4820f000407d825d0e6e1cd414b829d054201c40838e6915923cbc8578f2900621eec3db88b31e563cb441884b509e1041e14e82a1000209cc73a80fb04ba1cdc7a580711eae0cb47b890af03da1e2c14b87bb0f6e3da47b6800b020d09ce0f6800101f6097439b87350f160a741508071056e0de47378e6d0f6e22cc1968e731062) (q (ReplayFast.packedGroup 6 0x3fc87f80911dee12bc25b83e11df1019603880010a720a3c3d5829b038201d43218065065a381c013822880cb28ac01380ff012212bc25b84b9145e0f84783402d80e20a3c3d5829b038201d400085390516274c016822f0c860d141958e41202e095407f817f2202019413080491f0508be038829b038200b40008539051e1eac03a822f14563f3c82380ff012212bc25b83e1145d08be016807500e20ce47d98e3f045303fc10641c18c3a289a0dac259045100a601486770cea19cc33c822f1096211436d86d30db20a5400582e928be01c40da839f0e96100c3938a0c836b0a2c0e083b307720ef40b58393054e0684595941d087e06d445a85f1228a31d2174c28b0d1e22d4a0e96ad02a90a568bc8235a32628320e0c28b038108be0148235045e22da11ac0290f620fa4108422fab4e074e3d881d283830ee489c82a682c702dc5fa405d80161122014c0710cea19e4145864d00ba421c32480291096211436d825d038208bc0b14229845235f2117c7c3073e08d47c08cd32cb90706038839f04ba1f0c69696491f0228fc0b1c4250016517c7be85648053074c33c86750516193402e90870cee19cc32586490f7a1ec43698c730dae00a400c822f00e209940938129026a0fa4459858315aa48440b18c65062a30640e0844882c702dc59d4029805201c4132828b0c9a421c324811f226e4fa414a85d51efa10fcb7885f91166293c115873a80531924145864d210e00a40b1427587d222ca0b1c071073e33d40058720805301c4132839f051644dc9f482950baa314456496f11622420c459822f137e321c174802904e9017633b86750cf21934325828b00e23b1436e832302c61ec43698c730dae01c4762812f003a0a2ca9c83bb077a09941f488b30c6a4c542d284ad031201741a644ad8b4a163467586290c1a12b4a8d914d1419058e0b181d387d222e20b1c64d0cf219d436e828b00e23b14a9c832302c619cc097867710962114870915100e23b141dc82a7051654e41f48013003a028c50688b50c521fbc39941638cf201c433a8ec5025e0fa445a88b90c6a08f442588450db206242dd816303a51cee7c086fba8d61bae00580b718291b7676680708d632954111865d0b5a2902346c00b172e0bdc5f946899f8a3f2423c8e2c8ccf587480942759c8a3ea47c58f531d6a09d4825417580463bb441181748c87190c1a2832b1f7d190e773832d1db1187630e8e9506563a6230ec34506723a42301c3b3047915e60418079054d021e04390ca8a1f0b5c16d8b3080b7200c3f8805b0cb9112605b839780e22c5c5488b51072e2d0a212c00b16c9050602b80552dbe557a031c1db0281017e6f58de7068a37da02ec05d030e29ec005806300bd0e6e069850e86cb02d41b2806686ef016c407435d8de63004033434b8b4a16d4249924e82832aa40a08aaa866b17d4b6d42bb86ce019a132c3a507520e5461841818dd609940b987e882fb05f40c08dea816b02d477441a5834a0aec68583471a4d0aee198832f1a090ac679a92191ee5079671788211f81078638386fb054906966bf8d2f066a343a0c3c00b150d05060e58a8d151e059c8bc814100ce2ddc005818d154d05060a08449154505060058a9b07ea5ab4553839d146d04f66458b808243002cb128a8280ef0ac411f87ea800b15a42b18077051600140208159024104de32f868d086501de03b8563000a4bbc2d6813706c61d6a09bc0050ad244a409e41218ac61de497740778c0617cc09b807711164b2c09040778ac6001497787370c0617bc2cf81370b5601da09bc187026e0014245856325de18042b385f3062644040a086dd0f261cac0f28688830f04dca9c8357027b16b4855813c82830a4414982ba827b158c002873b25dd04de3028603027a04da090c563000a4bbc30085ab0be6167c09041378c0617cc4458563000a4bbc30085ab0b3e0504090c2bb1a0601de42688b8800b1814301874706960a2c002836306ae048403b81371ad65af40d284b9030e339a0d2c00b17a5061e14883d4826f11cc3a3834b051600141b1835703e2048403b842b026d050614891d6826f36446b18d991b4a21c409b8d5d052233a425c8c3b00160bec1bb41218c0618141a5800506ae0a2c1b185f3027a222a03bc34b000a0d5c14586050c060f541a5828b052636c40908d74800b0d2c03b8359051618143018005027b0a4c1ea4005800a0d2c03b835905160c943a3847303e2359c0a08d5d0fca358c6848d6b1ac235d467381a5005a12e41ae8b5f12aa0eb4472813c82830d2c145807706b204de3028603241100161a58005026e1f9467484250d6104de3018605069601dc1ac828b07a901de03b8d7906960a2c6da84251b4901de0a0834b00ee2de41458d670c06158c2f9829f111635d4438839a80ef05043f28d5d00720d2c14587470c0616a42f9859f030e36ac14f81f103fa222c6e5866710e21ee409b9515212a26c4481807719fa124c2b485a90b3e0cdc24b8cd91aa21e1c2bc418782820d2c14586050b5a061c30e81e10f6616a42cf849283c316a42cf84930ac62a8c3f2834b0ac616a42cf829f03e207f43d78787092d061e0a087e500720d2c14587470c0617cc14f81f103fa1ee444581e10ae221c409b85690b52167c24b849319821e1c0c380f519e20cdc6838579847e) (ReplayFast.packedGroup 6 0x288450f8819055e537c5a485290142260454840a18a5217642e480e910324584336861327c24fdc24f89ab131a263c3ea87d90d5a25ac49f96f1087216fc25e878d130613d427c88dd08c201cc05c4095801602540268b52812b20641ca800b07ba1f740378095169e2c5cae185c90c2a17149d189d713be1b0c4ca80a9150614bc2918b4716920284960842f0b4616dc91b8c228153002c0548cfb168d02a62e4800b2a6612cc9c48b49085e49a43fe40959062023e3c588b8800722e44438883087e10e42c581352b7a052c0a285d5000201c41ec800b016e05dc0b18b5116862c5c40c85c9011e2a0c24d93ad0006147c336861327c2263c4cc893f129616fc3cd842c811f02dc00583d9108221d44a28613085a2d1c17b80a314522cfa045c1d9120101de2b1937e80eb0064434909280cb052c0a4402984723922013c0652201007650e8e4480070e5c58b8b4316a2469c02f8b470c2626aa000c01d0006009c014828b07d222e445983bd07720eec1d980010f7a1ec415395a7114e16942dc8825105229c4a72908710ca0cd425184ab0032004c6359109015201d4131834a80eb08c40c48c77141900761f4801c80bb04a49f4401d800600a445c88b30f62219c00e8283076a29c4453401d800622cc45c87b110ce0004013802906220a9c03a9315076e0074506828b101a2b54a3785e7185d007618895a700e23b144378135003a28342ea805c803b01c43e191e30622569c31a801d0dc60994b2e873a80eb228453883d70c12219200ec0711d8a46d418895a70516219c31a800123c60074365869d04ca1cea00ec17f0cb9000e0138029051601c4423884b108a000c3d887b70dbe1b1c529801d1d8a06d4983865d193e05fc01b82a6803b000c36387b70f622114425802700520ee41d994a5054e007403a9089141901d61dc82a7076601d431b81b70b7615e40298189025600dc0114075851651bc2f39151006704ac617401d825e00740b38169185e51ba00ec12f141a2a340b88c2e80070fa403b8003025e00743728845108e009c10788b5077200cc153946f185e01541314033825e0a2c0b98171064600cc60f9352806708441d983bb29b233d406a81e70115000e03b801d0dca1b3c422884b108e009c014828b012a523c10788b507720ecc1088003036e14342dd85672a7232e43b890f500ea4edc15340038422083c372808f006617cc0018a5504461dc463a4003842217cc2dd850d019e0ecc1dc8002819f16ec02b93c5183e31d2001c2e5000500ce1d983bb07721b94367828b006654e4b4985bb0e0a141c286878318ea0b92019c3b914aa21ec0198a40812b01dc425884707664224047828b025606343f34077803a21144258847004e00a41f486cf116a01dc8da83111972000a047d151141900ce59582a6803b07b44228847004e01c400e8211235e569cabf94930df609747c0401d915221144258847004e00a445180330d1e27440cb828b0d2e01dc29d81ef041e023c28c831105160a9c00e8c2f0d664ec43eb83de803b007419090931972197403a9090811f065c145853b062218d403882a7011604ac09793770681022e0388c2f0d664ec495c9083068101de64f83b9236901d606590bd0e2a1652019c8a3005222a410788451096211c013803280bf2c5c29a866c806718d4145803314aa32e40b08a0c8067274414588670066562ca3789d10516017c1dc9539054e01d41908715185e5a7c0b48a0c80eb0a2c1919087025e42ac506405f80e20e7c12e8f81147e51aa019c63519ea09ec1058c1f1936302c2b383210af246746178620804f0a2c0459645007a060c04580270066017c45b87390421017e546829b298900ce423828b01164404b22803d21c22a340748025001e009c14d828f00e21aac08f87bd141a296ca3e803307660602019c07500be00cc0058e4b18ca28b456f405f9db63b3c03b8e0880670004038800b0066017a03ac83507d61cc202fc05f02fa08a4741823f15bd00ce03a808f11aa23444a98903006641147e296e91f1100ce2b88095006657bc5f18be5133a22fa045c08b04ea022c37081ec811707cc130802705360a3c145802903821ec434b889f1146074c423884b0dca0eec06780d12a7208bc19081ff0a06141427f808b004605a40dc811501da061c0ec81d083ff1c542ae81ff05c908bea9c86350ee20c8c00c812f264d03461308cb117060e4a067c63504b2033c18f8cb11932329435887711246047c07140cf825e16dc2d6828b064608bc39980d10e2a033c172422f8b6e08bc027802328de52b40ff871484b30a2c11195390b7614340db822f823203c41b841d383a6070601381c1042108a673f8e61068a39e2108c3e90c0507061458027115a22ac10883b3262a16942dc882529ca421c0c48090804f0fa401388b911661ef41478311053628120bfc335038205fa013c28b004e00f4b2283e9291e00a4000828f108e212c42286cf0dca1b8463687d3116a21ec11485f9066a228c1eb4229851631b4a2d800102fe070438296d91799070658384a7159a05620bfd45b2c662dc40aa409183662832032c6e521c500b61308ca6804f0a3c1f48027108e22cc1888956804f0a6c000828f00e2070429c87ab00ea1bdcb2f89071216243448189531196235c463802d00ca382477f8edb004e)))) (q (q (ReplayFast.packedGroup 6 0x2db43e087eb0fae2d846308cfb16bd1f5e005842503b6546c54947c3801615945b68817084a076c54987c10fd60fe45b18659112a2d9c3ff8b608f830734a354565a8d6002c21292110ac91ee621583b28f6724ec1f144b98a7612e41dd46a9ab460e5a237c46f044a1aa23d7c3db0b191eae16a8258864705ac0b283228f33072c5f64793a75222bc408478782d2441a153c68f210e0c520c4d0bd054d04f643d813c800300040c44181800206023bcc001111d02de00080b68eeb00043c941a580020692379c0010de50d96000836486bb00041ae41e18002078231dc0010c750a76000829c824b0004092450b8002142a284c0010a111b0600086c085970004165475b8002207209cc00102711d1e0008cda8bdf00042f7473b80021f0239cc00118991cc6000920a8c830004320472d80022fe2393c0011a011c860008a42803f000400f47178002325a2f4c0010bd11c460008852856b000415a46478002191a2c3c0010b0d15b6000856c833b00040ce46fb800248c209fc001027d1bde0008cf68dd7000458746dd8002313a358c00116291ab600088d288030004200468f80023d321b5c00106d519360008ef08c870004705463f80025af225fc001097d18f600088b08c63000438b46218002426230ec00114e918560008cd082b700040ad461180023322301c001198d02d600080b48be3000439645e7800253d2210c0010841177e00093428b9f00047af45c580024ffa2dfc0011ad116f60008cb68b470004613459b800247ba2cac0011d9516360008a4c8b1700046d7458380023e5a2bcc0011eb915be000905c8abb0004816453b8002393a29cc0011fa5147e00090628a1b00047c945078002222a27fc00120c9132e0009068896f00047ed44ad80023952255c00120d9129e0009034893700047cc445f800234ba224c0011e9d10fe000900e885f00046b3442d800233521e9c00107a50f4600083d0883f000483344098002394a1f5c0011fad0fa6000906e87bf000481843d9800240da1ebc0011ee90f560008f36879b00047ea43bd80023e521ddc0011bd90ee60008f5a876f000472843b5800238821d9c001205d0e7e0008e84872f0004717439380020f521c7c00107990dde0008fae86e300047cf435b800238a21a6c0011bf90d2e0008eae868300047e043398002390a19ac00120550cb6000819708120f4a15dc20b05750a960b280228547000415184d705490cae00082a28637000431f431783660cdc5bd43158002166a188c0a315190c0e324865306ed0bbe37a844685d34134829879920ad0aee5388b30855b00041f783cc855756bc32e42a98e7e096214dcb5910c622ca0f2c00103c90a560008836851f0004461428b93c60e3a13ac001050609041b5426588e6157212ec0010d46398c14482aa84b30004152425388e62c02120c67507b508e64ae83a700cd001e15e942b0606001c318891c845f00045ab41bf86b606fa114cf3b065e3eda111c001099508460008f4d0575083e00082ac8413000415441ff8baa4eec3b741ef849628fc78c40d184a603420f6c7111519079e888820883a74bfc0e8d2eb1679070663d9290837305446288158836b16bc35089d88357033c16c41898ca619345ac85ee830f2cbc18b836683033f545848fda82ff1b6c343417d97fa2a440e58be282ef0c8c14081fb0045058e00594fa82c3261432e414bad3e180495741498946024a083d5072d7e35c43c68d7681ab1fc4401865c816f02dc3ce8c2a816f419c3cd8fd481530d5c0d540a18b7a0192001cfe100061e6c3c890728007028483840018002000c50640718dee0902000c0a900060fa400080b700161dd40388a8d22f2546c0678cfb05b1033e0ec8d1f15c62bb46318c4080e31dd4005807117de2bc44888bf1074e0fe48bc89010b9e057ca0189f723764d2cb1c40b78152000c20691d1135e06cc0b887b5151a30bc08f40a987d222d4592800b07d222d445c881f000600040548173235e2a34847828b0192032c38a8595051e3874133856e81530fa4019d1d11169000e0058149016e00041f4800324d62d0c5a68ab90c2a0f640198b5522fe1f540544033829251bc00083e9000649ac2ed80b7169a2ae430a83d9115a207c5a780d528be0bf40198c1f2afe147c3a6814b1726033c65d8b470e3218f4083929880670bf403880b716860e545a683d9167e1bac1f8842d128225244978995244a471c31580cf0a52126c28f400387d205244598033000651ba019c071016e0fa40a48b51075222cc45c8b4d1056101cac395a92b622cfc28f946f0066517c1778fc702971474291844b1976033a019c18321ea047c98880332a8d0526b56816707d2474445941078c2a116c2c884970c5610e444b40d5820e2e02068ce4728723852045c08b1881000e038800b016e2d0c0018b50819f02dc54140b980162cfa054c695170102863ca9074812b07c414581e106d609b418d887a800720641ca800b012a22ac20f85c903962d3c0018a83239621d44ea85df0bc2184c308896b168e2a442ea80a1167e54945a4932323b502860058c4b08be2d22001c00b012a22ac20f81cb169e172440c883110ce0e542ec80a1167e0fc491d8a910c4a4584001805f0cda184c9f093f71356263c3ea86ab127e5bc4445926108721c3c2df8b488143) (ReplayFast.packedGroup 6 0x165798425012208bc00281b1109601d411f828f141a49acb6c944c847f238c1a781e50f2212b411f849a80eb28340c6966b00e906c600286ab15e61094048956902da1bbc0a58a0d116e22e442d81b10a0e1f5447c867514e22cc41f78a6e8363013458b860f0c4e017c00583af1356295a0a5c5d9141901d60b28c2e800b01d4377863715e61094048822f029600e43a1802d000a026434c8c7b26ee07943ce8248829701d421280910296169c45b88b9051e1a7433091572c221bec0d8414b884a092c12885b902960a3a128c425049601d44ff809104b20a3cb32814b036e0e2445093e68497117c216824b085d052e31b965d02e6590c5684075908e2114425863715e61094048822f1efa01d401c8679170a026463d814b03ca1e741248113244e0ff45a08c5484930ecc12a8e4482970d3c34e8a15029600143b9811c80eb109412c828f0d82599434e8075049244dc321852a84930dbc1b38037077e0c5a048c70b04a2024431b8425051e520c4258847108a3df4360806706de0d9c01b8401062e158c1c1965c812302442c3802f023a094416482490e16109414794830d3a212c8d98a0d262259acb2543b788f214e2048c70b012210945468711051e0144a26926b29050d861e6810b072d043e0878109076d0246124870b0226024409083610ef246cc34e857881231c2c04884490af30a3c212444982261254028944d290651f4935964314190246385803b04a210941478051289a520c34e8337142a49ac04842518e160936388842484931edc12682490849093638583d507d61094128834084931edc12487b70e1615e412b844884931094124824d07bd1f5e25684ff08f212aa2c1c3b50a1a11e42c147c1892a1de4090465b8aaa048232cd227195914de23c812088cb05a401141ed841e552c195406388ca0482017c1ed00162a94017806285e322bc579402fa8de2a340b3818d005e07b445b402f82da00bc546800b05e226cc5528ac51536072c1ce8a8f0cb22a840b384ef252257e464e42f180160bc4552402f951a002c552802f05e3072c0e68a8e805f2b140f6800b02da019c1d489b30cb22a84555881710c22a940e58a8f032e056c1788a9f024214dc9028b9115461f54312802e8cb307b40058aab102e2a942e4886118c2196454f89f70cb61cc2178c00b154a05b454d81cb151e059c03390ab265259ac09a806505e113c628c853109e11eb6141828118891e6616d832a8e371c6c60283548ebb002c5a44297812a103414b8af287cf2cbc1f3474b80162f823a0c68104451c5e135878508491be670e826708491afe0a2862300ca1acc86f428d8bae0a322f8c87d1165178e2b1800521c5159603b88af2c6100be2f8802e889f1854abd861084ab090c12a8f7a868b12540904335a85223ec1a28c2482db05b435f800b140e076c0e581d9154e2d441848af482db05b419a800b0aca2d44276844f146915960058b510aca281c19a800b172a048404a85230b8e1be41fc85e329a217ac2f0918e8bc725ac4b7898d13f250642f194248def132c213904c8d7f002c5ee40b38eda219ca89871d081609ec17380b30ded13ee25084f1a626048219ac00b0669130e433840b04f60f4c0cc8727114e539454a82e78e3a102cad382e6866b0734565416d80161e62059c1f119020962056c505036d025605988ab081a485404a800b02da45e45db839d0242245440c91cd13aa24bc059836b060a2bc4056817196962442059c16d001602cc5f7416d82da002c05992110eb902b61d880ac82db22ac19a9211081a0254005812124ae4ec40658ae103b22b8c57680f78d6a0bdc35f8cdc81670cd4059886d012a20c450780951062002c436840d10ce244445c91d10b7205c40b9816d235e2edc3d680f707ba30bc38b806703f707ec10740b3816621b4aea8094816702cc19ac197081a49bc54640b38016484419a81d901650cd6908800b081a306c68a40f7a42203dc20683f1066905de104832b0cfe1d0204ac40d276245e422784c3081a207c98a88ad0636032406590bd0d2e0daca6c908f0186219c0d985a302ee025470e84248987113cb568a8c84bb4ccc12e444f80162fb49088ad8883710340cb88672dc2128459285ab0ad2159c5988c9d0ee2141422741398e961092090c12100162f2c51281cb0f822a0a090c12109e204e4b56841a8273002c51281db153a28940e584f100162a0c09c84fb2c520c245e080af235a130a278c4f1144904e6005813917891f0e0f8826c827328940e58a25150604e43e0c00b03b2484457441399062002c512813903b62a7209cca25083604e43e0830909e3002c68c4139944a106c2e4800b09861f040d384f10f86205c5e487d7177a3184a998b8b131a300cb218139125e539c07b8baf060a05741fa837e8faf218400587310faa1f5c8bc8bae8faf205c51285c9001656444ea918d039a19645c547c380162f2a3e0c01b150513c60058bc3150634640058bc324221f045d7800b17962ddc0338c5d03062f0409a84f08f83002c9088bcb073a0fd451b84fb178115960058bed03b2072c57a89ed16a110c635c853f25b91096a35800b084a076456f96ad00162da421887d716cd10c63e189f91392109400581d915be059c3e087eb0aca2db43a882f7086242a45ae47d7801610940ed8a930aca)) (q (ReplayFast.packedGroup 6 0x5bc3df8af282df16bc5e68704829f174424c85af00fe1d84a9a917d163608540b787050326053c073811c82df1efc32a8238825b082438380918f7e075202ac3bb134209ac43e888125de201c342804127f643942e883b5033e178c24183e700aa0edc58d821d0436035409685bb249a17ecb67870d0aaa0a441aa8090825b16cc4f1816f00fe0e3202ac8810d461ed406a96cf0e0e1c14895820900f604b402a8022876f22040ab83b715e510064558af287cf09ac44088070ba20ed435280d507ce22ac44f882b16362bcc0abd05102ae1e443cd905287cf09ac2d8887d1102174445b87650aaa053c08a835504110eee34292ef00824fec87285d1076a0eec1f3850716b21a9438b43e78e521cd41e3ca71116d0eee02092ef21ca1a149fd819f044e0eec43f85d1076a1cd4b6783c70ba244ec21b835727a103c60788119823200ba1e3c73525de010434293fb044e43942e883b5090644ac09383c7009e021401143c7853e04521ddc5d1076a141c42d8b59227622dc1dbc55515190ed63fc875b1099067e0cf8182871b08245058114871718d441485ba810b2f440428382833f4bbc87285d12db2067a1c4c109020637d21c1d6cf1199067e977806521ca42a42d9838310c20454040819e8707010434293fb215e0a7c31040cf8016033a09dc13b23510dde09d822686cf21fc4bf43618c02178c27041b1892a04841b08367036238d21b3c47508f638ca1b0c49502423fbc71b84771fd10d6e457816c862714f429985fc86133a746f98e9f092a14da0e7c407039d02560058094839f20acad38313166622e438383c70716551c1f38690812b02545f740f78c5a29e42ce409583b2072c0ed8af7157200bc04a8bd301ee2e5c9088309161a318455f40f783962ae40ec8c0315ed02560e58ab903b22bdc60181cb1572076457b81db005e02541848abe812b02545cb8abd03962ae40ec8af7039e048407b834fad5a05b20e7c095157a14a43468b9703b600bc0e58ab903b22bdc93691610aa204d40e78be6812b076c0178cfb03962ae40ec8af703b600bca8d8abf17a60d3c04a8b0d18c2300c5cb434f83962ae40ec89ed15ed092e13f824a869b5bb4650431789e60822163cb31116d03e6331810901f237e2079c2c7021203cc75642c79c0603e471e42bb834e0a5e074946e84ab176409042518cf21b1c0b0cb2f19160582125c25504a2092c064895684a309440f0828f88160baa12dd2691419095612c86fd065600dc12a801902560b2a12ac32b006e092c0f08c690816094612c86570ca2279445a872504b1092e12c86fd065a51ba124c27f04b108fe136842501a3034412d84eb0cde3862110c00b168507e60058adc83df07bc15841d58caa2bca0b1c47302c6146c05541b19fce11e47f7413780162e3a087c9ff116e55a415d410d8016075207ec497024102ae0058bd8814f2d64313850680e3072c33640498a9e0482015c89b1169001e42d8506800b1e2c08687b5000e012407481130aa61554002812104ce43942c187d70ada00ac1cb90f906990126003804904ce043a024c007005e012403881370212029c1ad40718092043401780070f7608bc3da878b015603f4239810900e10126086802f000e1eec11787b50f160e5c1f583d7096e06c40558371058e01220d8c4d1036106ee1cb83b707d504de003810d09a2153c09085830f6a1f5c15e856d095e1eec117878b04de10cc0fc80490cd2147a038c397076a10241ad865f00e103f609090e50ab2160c3eb84ed0dea15b407e839706b60af4528898911f903f6254838d058e0dc2003c10d0f7608bc3da820f000e00bc09b8097821203f41cf40498dea197c02489971d7e025c47b888d1062262c34988b2826f00bc018c39702060eea003c78b01d2154c2aa90e50242160c3eb802b072e0eec29d84b90062001a015c049026e0fac0158538826f0af41108576821b043408f826b000904363e0802f0a12191c0dd93db0c8e0a7c117878b095e0a440fc810d07d60f5c1e689ad06e1043608683bd083e04dc1bb41f9872e0ed4204813706b506ee133802f000a191a075ce311d0e03ac754414d8f7622d20a5ca851169045608a809081db07e4169809181da00ba03ac5a713c65972026c04d0f3a1e3c25b404d809a0f32029ca71116501363c884ca807324440e580b8800b10942f480750122001408784250496526c01c823f0f7a1b7458f811d014613bc0dd802318fe0cdc0b48053031a05b4026875d02961764a77814d2b71052e33681210a36092203ac0910c22043c05184250072024411f8005052201d43de86dd24562a5c910816d009a19b4a7885ed24d21d740a5850b1522177c090410f805e001403a87bd021d08fe11f8a8c821f043c1b0423f800a109411f87bd0bd108fe21285e9062208fc971842500720264002878b0f6226e408e8a0d170a144c06181ad185e15a412a829706320d5c12842558dbe1b1c425884508e21cca128c9251165093663d8a0c847f001412687bd084a024412c823f051d00e600280910072092e388828f04b21ef411fd665023906c61cb853902160f342a787bd024211e41f5400583620014546946f02ce063437341b1800a00bc048822f084a2fac01782ff0b0e0fac3c681b1148a12da002c00500e906c63cd8397048e0f5a03ac5e90849) (q (ReplayFast.packedGroup 6 0x15940aa965303421b0405483232dda13a415486010bf612841df944f114e49ac45b456587462aec313873f0aca1fdc36886012a7213a4052849b0eea255a368cabb07461cfcb70826501461b4410446d584f60f3a368c9570f961b361df85a28d7b1cfc2c5c0a3041d15960338af315765b3c0b693a91586433c35a82410d9a345c2c583471a710e8e32a8abb09721af42b186010aca54e41d181a122e22d1235ec7b5115e12e455d873f02da016c867820f18ae18dc0a8c01b28b1016e3e586270e7e200c2c487390256594c0a8830300b6327cad7465595761f2c28c86270b3e1684424887d0da2203c2ea8655026243a430f96e1093a19741858b4509710c2e033827302da1f5457988b70d6a20ec4ea896b09ea1c7418544f581560764193430b80162bcc22e84f506161d4c0ec89108cab002c55d88490f961b44407857b00ce1754139816d10fa16842cf87d50a32189c77686d518ae5b845a284b90caa2bcc45b86b52b4e20ec3a689d513ba25ac4e487a713b61af236acabb1dda21243e586d1101e15ec2d286270e7e18241e483c109d20aa405286b321ea54aa368cabb10fa16842cf868305520f24366c73f18ae083a2cac6b90d760d6e1ad8af287d316541f48f0f068e3dba364c40b0e4d1b065ff80730806594a352d0af03050136026822e8d27119c3e141fb813e07ea229d2ef08a6027c10746918bae114a346cc9d058519be0b78b808cc705a40c64661a442197eafc80228cb7028c08c446588ca062a32cc5f50c0e141a28fc1690a3d195639f80a319ad191e22d80fc8c87032492a463b88ee14ea316c21b196114f629e80aa8c3b0ddc0904611807618c2307c6250a0e1fc464f45e9899e11522efc69707d9081e4888207120117761ee80668bb311542ebc09f005d1746065811c8b87096426e832a8b63119c5794105820a00ba03ec07d28a512a62548af28b4f083c31d867307d9167641191431381166e22f8af288631e2c17f86b90862099497887a68b0f012439b87be8b071cdc4bf441393c6147a109c7510f4e1e9432f87131126215c16789bb042502b60b98413015a5b220a7cebd2a16053a161c4a1058515de05183428adb0324a70455b849607c4ab441b7819206dc20a92a08ab30ddc2dd455594c634422a9c4432839154604f8114866b1464a55898f13321b0c4a584a908ea2bcc17b83348a9f13ac1a2454d8baa01948b8454b9e763f1c19d83cc8a9313ac57945478752205c3099697240a04d428d45438132008a29dc0a3005d14de06586588a671cdc579452b817a1962294c68108ad147e1da85ba8a3709540c2451584aa3df20dbc415019206da289c0630a29144605781148a1705bc284c35500c60482279c3b708861622276c12129da1222161c0630a2103a607482c284cb03a4132411f81d2156a06fc0e901bd038607480e081c703a4071402f823e00ba08ec11d005d11de23b802e88eb11d401744eb8cb600ba051c0a3005d12e62a9802e895b151c01744a98a9a00ba089c113005d0336066802e8193032401740c3818600ba062c0c5005d031e063802e8197032c01740bd817a00ba04cc099005d027e04f802e8183030401740bf817e00ba24dc3bf0f5912662d78cf8892f38041a2422984520f3213ac275063512560058d1e80d3002c03440a78e7e029a181c303263d124e2e1883c8013002419644918b861f6a247c73f0c390d862f9836085731cfc15c447388e61772228c47308a1115e239845688a711cc229448d88e61bba090c4990241122e24881208913124c09044878a860482242c5490241120e24581208887110c0904445888a048223bc551024111d62a5812088e31234090446b890a0482234c4830241119e371812088bf1b7c09044498da2048221bc6c9024110ce36a8120885b1b3409044098db204821f3c48f02410f1e24381208777122409043b78ba204821dac46902410dde233812086ab175c090432780162bb2130c00b1765093e0058af8849b002c5dd42438016287a11cc00b146108de0058a20845b002c51942278cae2c8a10ac2c124fd08362cd872c83bf11ac3bd407384f60e4a025c04b03be01cc45d88d1041907567a983271e91067e2f6802283272ce4212418990da1c7a0b7c6e5024100a612780291c36090c7ab4029846e00a20a0c1410459053e1ad809481ff006c0b640f5815e321a075d2070311001e313873f000d02de07580b701ea03fc72e40b79bde03bc6ff408596b22794283407f816e08ba02ac04121ca015404289a10dc6098436892ef0fe22794342865d100e1fe45d3814f05224fec0cf848500fe17442f196cf0b7605bc492914707a505be3048bcd03321c3458894bf113e31fc06283ce80ff1a145d385e32d9e01fc020824c829f4bbc04290e500aa268434286d10fe2279464f8208810b0154020868527f643940429101259e1b8c3688b590a0e1ca41e3804122024b3c87286e30d0a4bbcb6793fb033e17442f18377217d021697780410d0a4fec113805507c243942e885e306ae053c283829f01e202143ad86cd086d0216283873503e2364c4f0804f010a051a0a7d0e500aa1a1442f885b10ba2d6463986cd116d04b63ce878f1f99015634292ef00824fec87285d1076a067c2f183bb1342201c440887d04d6015489d84992a6a0354096814f2176) (ReplayFast.packedGroup 6 0x46a05dc42500ce016c4548af30c4e1cfc05d834306ce496c880864d05521b541d2827b021a0ba205dc05b0e7e024cabd910114b217ba049c06700b622a439f82a9062a211c04887550df1016e39f805b028a2aec3ea80670176109407c8af301ae434404988a9108e03ec3aa8784812702ec212814515761f5403380f901ae0a44579816d07561adc313873f2a56024c25081490022003c868868300b622dc538838308ee123419840d78e7e083c55d80bb084a0d3435e817502da2bcc03383ab0faa56644ee86f111c2272406b96cf10fa016c31380a5098a0694306805d025258cc0ff857d0d66099445b83b50716455c11f40d795e60bfc28c848700c205f42e6808d01ae10c20bac6bd017610940338abb028a016c4548af305fe211c08d84870b2a171208dc27b04fd03e602484b90a8a22bc0b6811b06e902ee3138175064612e4390836501765bcc5a240bb86ca016c0ba873f06460a740d287bd157621f4390854509720ab40a28b450afa15ac39f820f013a0a7431388ab046612bc3b7806504ce563405d871b043e015c4a880f9252251c42dd89f1020236e21b2c05b02ea1cfc14e81a5157621f4107836500ba16fc62b41a580ce516c0d242f99076275448781db01560be4488434d80ce016c05a41e9a4d207a2191c2ad157605d402d86270e7e083c14e809d098a5b3c43e8067016a516c306805d014258ca156cabb02ea211c136427f821a0f3c2e7417d8c4e1cfc1328253268905d60338abb028a016c313873f05221a0c0ba81f3055a11dc25684b915e605f43fc845709d24c742fd84a31092211c563826b2182087c35380fb024e008a0bec51915761f54033814505220ab423b84ad09720c8c579816d0d6a016c45b817d10762b3c15b417d855a12e445b805b06d62aec0a282910d060ab423b85190faa019c25684b9064622dc1a6811504fe02bc4ef899513aa25acb6781750c4e21f404381f30e7e039c8a185d5044e13a424e817d255652ac055434d8c4e1cfc8a68a7104a65b7213fc27f14e2143a191caf302da1ad42e686270e7e09cc41d89d513ba25ac37884f508ba11f421c84e9093a144495542ad8e7e05141488627055a13a425184a10bf64c740ba8abb0d062d141a6804904aa0c8c563865d116e1f1c28f8383822a143c070434d828a0a44156873f0c4e13a4250834d0d56099445581150e3609aa1bac1db01550d360a28291055a1cfc31384e9094209943de833387123a32156c1f3028a0a4455d86830e7e0ab41a684570af607cc148873f06650d361dd8333968a0c2e987818502ca0e32156c4c1028a0a440ba8abb0c4e1614129912902aa01241dd8469024e04a444c818d116d089e12a85d508ad086e50985ba808f086c34780470d5905160a28aba84370fac7fd83331f71051639f86b107060c2c5a2834d00ce0aa4341821b15862d6440787c700ee089c18581f30faa051402d8519098a0ab42a283751a360b2a1bac16d0b9a076c055890108ba13dca668b16855b0aa40f9862716b21dbc033830b0436051402d873f15e65b3c78a8265055a315a1a6c22705521a0c10d814503e6115c185805b0c4e1cfc43e8847115e210c1328af3094213a40338b45136a1dbc359856923fe0ab6281805d01f5089e18582270bb62d12113c2a904361a0c5618b59043605142d0859f0e7e082462b805d030611ca10dc21b0baa0d3210dc73f04365bc426882088437189c2b181450552016c34187f9069a0e0c04e84d10b1201940b4821b07461ef478a96cf0d35086e43e80650e7e189c1ba80670ff20aa4a9587f10ac6087c10d80d5056e089c3c382ad0b7a365a1d1c2a90e7e189c1ba826b2a55089e417889f044d0e0e39f8208869b2d1418543319df6401c19883de86171cfc0518208828b11dc024830b0aa622dcb678b45076e110cb78887d0552189c27990d10ac61cfc0a2832301aa089c251889f09d2147c359432386ee112407e431d800e22da185c30b08ee0aa402d86270e7e15cc49286090332024c0ac8023261e2d12083c12702b1016e02d8107061709545a28476820f2aec43e805b0092041c1548323069a0c2c2df8c572a72029418e86b3076a126c33a80fc869b041c39f820e825f04bc4f18eec8647041c1548abb00b6012424387cb0886111434084c108d2203c4218323093654e2191c8a905520a043138733256a09ec1df82c1020204346e1410780b62aec313873f020e05d41a6809309d20c8ca95844308d217fc09890cf1dda16745e6434d820e05d455d868300b601243e586270982128c252865d06ee0d3442380fc869b22dc867838b27b216244f19652864705d455d887d00b6121c313873f012613a4306952b090618dc39f820904d629cc08a41758c4e1cfc30085e309d1041e55d887d00b6012457984870e7e027405284c506160c8c86788a9108e16fc62b8569020e05d41e7430b814a027430285ff02623bb435996ed0825016e55d86270e7e0c2c30481311dda066c1e483c10552024ca958bcd04360d341858abb07920aa430586550e7e22bc3da90cf0412134402d430b90c22aec18584c104a60e0c466863712ad0e0e55d868108ae010439043238ff20e0a185c3a30caa2aec3e585190c4e0c8c2b187f91006162413b96cf2ca62334ade8c89093a0c2a191c3a30caa2aec3e586270e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x26a0c5c00b0b9505f60058c1082eb002c187415b80160b620a8c00b1711052e0058bd68293002c5f1414580162b8a09ec00b15e104ee0058bf0825f002c51d412d801628e208fc181083e1e542654007823e001c02d8372816302249de8208810b052c45c407f88be121428440079172001c08f40778f760014169820880e707d4107405d80b601cc579809500ce01dc98f805d0d9e0f7403f407780e62bcc0428a591346139403b8067014a01fc0588291072642ec19f833d2ae6046e09581b8810b021403bc69700ed035603383dd01290216048807300b6192406a805d03e6046c35083610ca6194445c88b5027a02141c584570c4604ea08dc99f117102c602d809500ce083c03f80a3060202c40fb40d580ba019c1348653043a0a9a02ec05d0c920294100842500ee1a5c3518e1c816321c41a48f3e80ef016c04a806700e62bcc1ee804c80e7194c324805b00e602443af87690d3e1a84459807709ca083c02e899f00820d8404284570c46139c2fd84a50b761ccc4f1841718261baa03bc64900ce202403980910ed21a8c03b86530ebe194425a408580b60d54245844313cd01de02d8c07012a10941ee829480e7194c02d86c70d961ec498f88b300ba26e4ad3835c80bb046c272405b800e0174039805b0d9604b202dc05b0e7e0244003805b00ba01cc457873f0572196456183430af6123c22684a50c021a7c350873312ad01ce02d800700ba202445786270e7e01cc03b84e108862b0c310407780ba016c003880900e60ddc21b88af0e7e19642648ac3076e122a039c00700b6017439f80a5014619244578627115604a455d8ac300ee17c45a2876f0baa01cc04886cb0d3a1a6c4dc8cc5084901ce3b4869f0d4201cc2dd405d9576016c39f808500ba0d0c15c84a301aa14a4020820e80bb021400388af0c4e016c39f805d0c96128c03b84e104a653344ab4073801618dc07180b119fd017639f805b00e6024405280a3010a189c00388ab01aa14a402e93590f11017643e8091115e09ec5948b4507260e3c165805d05c60b7c332930e80e70294042800700b61cfc33a8b590f6204bc0a2824101aa115c4d18072828b1cfcae3412f825e001c457816d02a2028a097c67516b2001c4578077014a027405180850c4e019c02d873f0c6e31ec0cb90890382187c8ff87af077e0384307829111123254094c5270a7903ee0558555120102160038627010a10cc2338b59025a028c0528b4504aa03963b7818a8127334c8aa4085800e016c39f808501221d8c06a873f00b6024404982a905aa1be2049c093014a028c39f805b10fa189c1b08b4504aa1dbc1a28121099216bc306805d0309024e003805b0e7e0c5c0784085800e1cfc02d80930122189c4558789010a4c82049c00700b6189c39f812f0f250216052800702b64d645e68197088622244ab400780b61cfc579809302da02ec07d830101ca0244b46831d010a001c154820f217a457c04e82c30836037442a86f8810b1cfc02d80e501221a84579809302da02ec180968d0c4e2b0c22184f30afa122a003c73f00b6039404880fb025200063138001000e4004042412980b62bcc049816d01760394180968d0c4e1cfc09480d5025f110c96341298e7e016c072809101f6024c31393a9219e1e0c3c0925b11460a1a083c255031503960a28af301760c04033805b0e7e04bc07284490d2e14fc0268c3d01ad03960338145020e2bcc05d80fb060204bc35681f500b61cfc1b0829d0126189c0538b5901ca4ea40ac87c50252236c8ff82b70f06035a097c145020e07d405d809315e6016c097853f0892029c07290ce825f041c57980bb0602019c049805b079a3f1c13982b7067e3fd4867830301c9041e39f8145053a2bcc05d830100ce024c02d8627041e041c04e853f0c4235b41148d6f079a3cec33a87cb025e0d1c78a880f0d3615f476f4107812603ec313873f0c4219d403b87d5055209bc0a2829d0d5602ec033805b08925b3c07293a9101e0f6c3e3814908d60acc08380b4829305b457984e113460834250821507de0be415b95a704fd0396313873f01aa03949634145812605b40338af300b6189c39f84250756188447c80d6825b016c39f83430237440410740fb81260c7439f844f012605b403383a90e7e02ec049816d15e6016c31380fb09c21284251811b01ae19d434b897107b61b2208dcaf3068a0c04b4640fb8e7e2bcc02d90bb0e7e0a74049868100ee02ec0338af300b61cfc06b86971e2a0394b67847108d64ea440783db0f8e16ec08383010d59035eaa8812d2aba3f1a05dc05b0a75024e02d80bb01ae46f455d87f7012603ec5a2863a81f72d1439f8577053a115a049c0bb01ae2aec3fb91bd00b622a4313873f136a176c08d86010bf6181c30484a1094612943268c8b0126189c39f81f30046059407d411b857203e6b4e86b281af189c39f862101ae0294a2d805b1152189c39f87f910fa2124421884700ba041c8ff80f909c217ec07dc5bb0932024207cc4c904a618342d7812081af016c39f848f06860ae43e28155111200fc30085fb094619642ed8023158e210c12981650ab102ee033805b1152189c39f80bb01ae123c1a1925b0f8a2224880803f00460aa4095811a81af189c39f862101760294a2d80671152189c3fc887d2af6068402e82a923fe) (ReplayFast.packedGroup 6 0x86421240ed87de01ac05a802704961974212821704f60e3c52983210c220caa06aca71047502d633e8677012101ee01d945300f6579a054c3bf04b1021e2bf85810445020e1c2821080ff096422c832a80fb03b4195406b8026120c02bc027047d004e01387210026009c02b803b0f76083a005c00b02b602ac48881bd0275015e03e80270e821152009c01302da01f40138af30d6a015c03f845524f61a040354057804e1c8401d802700ae083a035c3e9010d015ea3a803b00d6004c03e80270cfa114402b81150ac618942828501110218948d485a5058d01ae013808300d5021e1b780668027009c009808700d701ac12c40878026009c041c03b0655004e03e802700fe021c340845508a2004c40087ed01060f2c77686cd0469021e03e80270445020e05a806710020db203fc0270e4101f6013807d059208fa03ec03f00d601de013820e80d719f42f4405d841e096401d807c80af115401d81ec8083047c0c0879f0f2e12aa013c05d168a0174035802700fe44040e788b5010e34c403b86e104d6020c0208685051a178c05192ef08aa04842db85b50b5e015c13f857f179a06d2043c06b00ba021a013c0410d0a01dc035805d00fe4404456881f15e6009c42380f9142242ec043c29f01072d14017402780ee0104342828d00fe440440f88670c6a01ac02e884d259e009c31194f7168a4f3c9e880a30d1646d4156407780fe01740e78685116601dc877820080ef019c139816d012a019c3ee829480d701fc0e7809500ce01740418a1100d605b445c88b30fba1ed414a8867039e272c50488a680d7178c03f910100ba0104342828d00d6211c506863710862d14135877f00ee31ec39986a70a6e21e203bc099017a0452035c05d141a0104342828d00ba01fc0e791010bc618dc03588b510ce207c42692cf02de13342608749010d01ae31b805d00fe020c50881c100821a141468831039e025403391010466178c3c587bd0f6a09ac42685b901aa0f7c1a083d9094e1f8c88c8987123e01ac1a58a7d00ee21aa043c0410d0a11548d5845681070104342807f039e0174054828d2202178c5068173010e18dc04185bb08aa11a207cc63d0502126c203828a815322e445987b510ce4b445064087904620ac459408382e618dc5a28477097212b445c88b52dda0a3443b862d0435017602e807f01060634462818280bb01fc880808304e2017426884cf0d0a0104113808700921b841048457195253dc14280a0810f01fc880808304e2017426684d1099e073c2f182a7004e0824a7b88b5291e219c04380a0810701fc0e788b900fe073c04a806702da1f74138805d09a2133c3428041044e12e40248457061616147478109020637da02ec2710d0a010402e845701f2020c8f586bf044e5b6202ec07f039e079c880805d08ce22e202ec07f04e2110c0f380f900ba020c3428041044e073c09083b51172161c459875f236a228c05491710c81079e04186850082089c03f910103ce05bc33785b50241079e13880f901061a14020822708ae47acb6c86be81f3020c138807f0d0a010411381cf2202178c14f87370e56136426380f908ae47ac45c8c8b054e523c45a80f12286219c5e8860c81f322e4645866e81071a14020822700fe073c2f18083053e03e44068457004e26d4ab081210f9203c42d78c4917a2079a07cc2710106131c26c8737008201fc0e785e30b0a03e498488b528d2219c5e6860c81f301fc0e788b8810701fc0e780f922b620344b282710d0a0104113930f010602740f440839252020c12040f980fe09c40208685043a115c12986230fda4c2407c82ac843b01fc88086850082089c0b7821c855b017427384a30cb90a9e8a588b484e301fc88086850082089c22a9311039e0254033827102da0adc3ee8183215e0a561ee83d884e305bc34a86a51701073e02d805482a71214579407f83ee4bbc92481f703e20a542128153168a01fa0a9c0550d0a010422a92ef075a0e64620815308be073c45a407f941a07dc02a81f1052a1a1402092ef08aa01fc13883e1116a07dc97788010d0a010422a83b7229109c60f8815b00fe2bcc21282fd04e2223445a427195e609c429a8fc684e3364c09d881f1f8e09e403180cb086a09c203fc45f02a622b424a8425141a22b4275809501160a7403f81d907fe244203fc13d00fe002a14ec0c902390a560fb92ef0d0a015445c88b30fea1d7c4d78a0c802f005c2954287a1a20d64941427f909a11ac2dd42699fee0fac4388ffa84cf31f4398424195aa008a114c3b5033d0876af6812080a7322c02940838412020c07841f7843a13bc2f18d9303ee08a40cd809d0502444410442298d0a01041138464843b2d1410e81f71b26010434285e30cb611dc26684c108ae18340cb8bcd141a0104342822702d2428210ec1f7043a14ec27786850082089c23b84cd08ae0c34850421d83ee364c2f1853b099a1304511860c84030dac50641f78d0a294c100837710c2219c020821d03ee10dc459828d0241087e2a0852d01550876100886110ce012445a42018bee07c4020868508ae10940fb820100c2087440081c1075e05b210ed00d168908563548e388403028c25c858283ef218443388b4838338b4214833883570ea4033400b801606aa0d2c00b121104e600581388343002c31c409b8016)) (q (ReplayFast.packedGroup 6 0x38c20691af047a001c4028746806701ac018873d162600cc00c4097900a016a019cb450bca0a5a018c0330032025c0184033824e00cc2128019168a0a5c087809502661cdc076820e8267099428a412780322d1414b8167021e15140c688b880fb349432f403380322d1414b8167021e01f4024803280fb043c03e8545116a006408fcb4524220a5a03ec019052e043c03e806b04ca1cdc589811f115a25340b681db1222097c480411f968a0a5c0b3818d1165043e03580190e7e016c08780bb00921ef410781f1084a1654199410f80b601ac3a387f30e7e2c4c6c98d130c3e19744ba96e10c4e4c7400c88ab14e209941bb8b4515fe09543998296809f4744592804f01c1036e14b801881ab036c14b40bb916a22dc02d87fb0e8d028e9108b3704fa008a042c01101c101fe13d82a280fb006403bc1cd052d00f61538b448033006429d84b915e611dc01e80bb0e7e189c051806b162613a498e8747094620143fd87f318fa05b445b86b500ee083c0f88139010901de414820b03f6083c237802303e201da01ec07f0146035429d84b9007a043c45c403d81aa01fc0db8a0d0146035403f80190a7612e403e803d117101f603e86f8821f04540648799007a283206ac53b097222d203fc53b097222d403f853b095a12e415180190146045437c825d135e29ca03fc0190a7612e4579847700fe04e421286b9010b0fac2138fc880ff14ec25c88b903e200f429d84b9095a219c03f80a30412021438a8a0d081a168a042c867010a0efc100408190ce2bcc1358a7321824b44508815680ff14ec26b81150cfe219c01e863503e61cac03f853b003212e459a826b0f464ccc50681ad010901fe29d872b09a6133c4338635003212b425c96310f460204b19880b0ca61c5406a81ad28a209aa01ec81f0c6a006429d8477031a2e0496b85db2db2060c0b28253007a0d8c35981590046219c08a84b101021e8a00cc11f0032028c29d8477012a01fc34b810f0546169c16a8262821f047c04a807f0e9a028c355853b09722bcc25684770a3219e42ef81f100ce049c104870f0f4227344ca941501560f7422e810f2535049e08f809500fe006405182db0229047e29d806b014612e423b874701761cfc3fd820f03e2123203fc019014601fc30a40f58cc6198203fc86d0a76053400c80a306f5006629d84b900321cfc45c853b095a12e400c870f15e61aac28c84770e7e025403f80f5012650544c989c90f42043431a81390e5619cc64586cf10f6159c06a8863108e1e8c1e087d281eb02543d489c3139a25ac8c68995282a2444055960b12b6149458b80f50275011e1b480668033006429d806b014625d425684b908ee083c1048933008e07c424688470bde0da41df8084808f14ec25c84ad01460824499820f0cf2006403589750d5611dc05d80671172185c08f813907da194cab08085077e011a08fc20f041224cc33c86cf116a021442383bf236a327a00cc53b0972047c2c58133117200f4b22872f0a7601ac25684770d9e211c4258845291e06e400c8127043504ce29d84b9095a028c08f858b041224cc01e867908ee07c424683ed0d3214ec0518209097222d414091af141a13bc3318022823f14ec03580a30e8e02ec1b1820e821f178465e41038e6e01d2076c1f10bb9024e17b891080ff1a5c903407b84aa122203bc359050e04cc506407580ee139202cc4fb015500a603d823300d602d4013824b020601fc02c910908aa158c01480ed0cba03c404985b300ea09f4a4182588127158c119809281db08cc2358471004e092c662915904b2197414d827d01da16ec02987c727f6141a076ccc50b72278c076851f054903b6119835303de0702014c10300d602d402c91090ac6115403f807b0466009c34e8437198a2bcc45b891b021e22e444e959301da4fec0ff83531e3a00a43cb82b080b301fc03d823300d602d401380590dda123434e88090e6e083c051808782523c7202cc0270b8609f403f810300f608cc03580b5049611c42358059010e1ba432e8737041e028c26484db05362d143b7811f0c6e0a5a08fc5bb0c1a014c3e386fa810f11ac23880270b8601fc081807b046601ac05a869d086e2bcc45b810f117222740768627010d016611985ad0ad2159c011865d044a016421b82d7021d01fe013807f020601ac05a828d00f6009c125910908aa158c216811f191619743f68223085a08cc013824b19a609fcb2e8075030e05ac0f1411f820601ac05a845508be2bcc8848563051a01ec0138cc5108a211c78e827f0446049c1cd8278820701ec119806b016a009c01d803f041e03b43db810f108e088a07cc43715e5021e208827d05ae021c1fe838b0ede0d4c06b407b80f6009c131842481e31f1c3e7821081db01ac013820f010e0caa05bd2690045021e14c82d701e101fe13d85c280f7009c035808700fe01ec16e806b004e021c168806b004e0cac05b8297013102de2e194850655021e01d832b05a603c203fc07b004e021c13d807f05d6096c19b4087804e180a03dc0ed00d602d4013824b084a086432e80b705a20cac2e180f9013201ec3e4810280f70b74168832b007602d42e184550a2601fc10c865d0ace18dc043807a8207086432e87d1042103e601d806b28a60a7205bc06b004e21cc01d832b05a602dc08c40ed81da) (q (ReplayFast.packedGroup 6 0x8ec17f821f00b60c9439f8007095e3d8c79d932f1fcd00ce003805b0e7e00c4313800100521384251865918fa1fec0b68045003208cc224853f0602001c39f8f6300b60c9443684af04e63fc47f98f3b0dea111c0ee40018062001c39f805b064a21b400c83010066000434b804d15761fec0b6804507c624e4476803d0466112429f8ff103223cea01ecabb00b6001c39f80310066000434b87fb007a05b2022c1f1007b10941d780d680031cfc31386210062001c00c8301000200cc02d83250ff6025c104823d046607c427d810f043e0a5c5a28f3b1c6a085c0bc901d008a4d4a000c0330062016c00087fb041231f40f881e0806700c439f862700b6001c0488033000231f425181e103ee1382019c73f000e02440188019060200f40db803311525a340b6403d80621cfc313805b0eee18843fd810e80671a8434f80070e7e01d401880190602027402d8aff043e0a5c6b68b4504aa1cca018c73f00b62bfc313801900620bec21281f10c4200cc1364031800e1cfc02d8031007a0124124807f04be23045ac407f800e00640b9869d01f20904039c08708490126003873f00ea016c57f862703ee07c41488c1709c2296432c835f072500f601880070e7e01d4200805b15fe364c3138019007a07dc0f88c17168a0d842708a5903c61dbc51e865918fa0d7c34c869d01f20e44069403d80621cfc200862700b600643108199100e21f40ce803d18fa03e414b81eb01a500f614182a88067025c02d88070e7e189c00381730b6231f422b92c68063016c3e1842500b6001c0d881f701a1001e00c807f084a0bec0188049000e0bc42ca816d075e067c7e440078032001c03f8033084900c603f8425017600f4018808e807b006403f8425007a02ec03981270c6a09ac12b825500d603f42db85b50b522b443c24073800e02ec04a801900fe109417d84d7090e018435c80731c6d02ee03f805b0176121c06f8afb0475037e003807f084a02ec24386b900320bec2628d71299a0a5a05dc019000e01fc212826b09aa029412b8255017603b4087885b01c901fe03f80df011e006414b80192d5a2d1206fc00700fe029404e8019037203ec1388067012a060c050888927d205940c6816d101a1f7453580f3056e038420780de80ff062400c807f05ea076c4884189800e016c26b81f109aa18843fd80970fe60c94436823300d600642578267021e09a412b877104e609f47a083d51e7e1bd433481890f6626da13ec67103ba23bc479893b118e08bc38f86f507c612da139cfeb1e723fb40c8866b05dd09a600384d709aa188443e80a504d20f9c07282718622001a135cb45003109a63e1805a84cf016c07dc1f1033e09b2069c1db027603ec488407f80fe067c134407f800e135c02d81f10492034c03f826684d3001c26b805b03e2092403592f318fa1a1c5454267800e135c02d81f104924bcc069407f80fe1122069c78b01a501ce3c5807280631e2c01840818f160202081c10315e503ae3c580ea80571e2c01542658f160a9a12fc26715e509763c582c6829f053c57940018f16000212dc78b0ab5095e3c5826484a31e2ca3a424b8d262bca120c80915e504363c5810c847b1e2c78a423b8f16123211ac43315e501260248af28453153c579422784a22bca0bbc78b02ed00160028af2844b1e2c38140b381662bca016c78b0059048e0918af2843b34c4579421b917a2bca0bec78b02f908663c58c42833b067457942178f16328a105c72315e505d63c5817484131e2c8ab42018f1640020ffc78b0c8907f63c582c083f7563c57941ef8f165a6a0f6d2bf15e507a63c5954883cf1e2c9c741e3a12e2bca0e7c78b217906e62a28af2836f1e2c1e741b5915a2bca0cfc7bd15e506663d88af2830f1db457941818ed62bca0bfc6e115e505ce3658af282b31b1c57941578f161e020a6c6d715e504e63698af282671edc57941278f1622d2087c78b116d03560c696d9054901fe01e87bd084a0064132807f0db600645a28007007a109405284d5013a03642ed80230ad205940cc8b1c80ff001c3de801904ca131406a8f150cf201fa06ac0d503bd034e02d81f1000e135c0358c7d063a05fc053407390da01cc45c403d807a02ec3de803d0176016c6c98019000e2d1411980a515e60bfc087806104ca123466585db108a17b435980d302d21e1cabe410f807a001c00c8b4504aa016c2f696d90d6503b602d87fb085a102405340bb80b600645a2806b01762bcc07686b90d6e095407e816d0b6a1fec5c040ed8032001c5a280a5013a01ac9728255045203f205dc019009201842ca82fb1c6d00f600c800700672d1426b80a5013a0254019804900c200f435586bb02da02ec12b81c08177176c1198ccd19960854421823f0f0a55ec3c3819e807b018417d87bd1c6d00ce45c8019000e2d1411980a5013a00c401985db047e4344abd930f033d00ce018803d003100c600c8007168a176c57982ff012a135c05284d500e6018420483c7085a211c45a88630ede00cc0184073908e0852019c63f1ae900c631a94c8800f0064003804900621cf4039842500c2083c0fe868300b6025417d8214800f00c400c8af3000e0c0439e820f03ea19e40fe8683084a016c35c82690129001e01980310e7a192400382890411001e03580bb090e00cc01880190986) (ReplayFast.packedGroup 6 0x24dc04a835101221aac41c883f00861f540d582210df601f2007c00b001e072c3ae400b8c8600cc005800f026e1d2c1fc8035007a01e406181d9064e059c28d8135006e0194011814b0286019c4bc854706b6025201ac00f0e9604dc00580352406003c00581370e9600d49488167019d00d60008b3d131a46341fc807903b20c9c8bc8261006a500c2fa86090112049404a8123124a009c17896532de6433a005d1790002003c00580cb0e9604dc1fc80bd0162098401a8549005d00d640d8239045a18dc309852f0b8e2cf421e937b0e12263c4c885eb109e215c0cb8095127e259c46682f1029605b421d8043133612ea005c001001e046425485490e96480c13092911036059c005400f801e076450681cd0055003e28e8613009202bc01a8549005e0234029862b0b221724942816d12da003c49f92de80a700d428e8613131a263c4b5893f250a429422d843900f5012628e8613007a2cf44c7893f0092429421d8115039658a454892690baa027c04c8464809b0bc4935809528060882024c08d022900f62a4811c806b0744101403389521742015c14518c2093a00cc59b00ae003e2cd82288013000405c8b170cda003c259852f001216c40138578801f0ef426582bd0799002627f850d057a14e2003c18701662094abf400181b600f400480350002001c0138b0306590026000803d0c0500060008007007a040a000c019052e0004004808f024e207c8d740098012003c0008019011e2d148a98296801300240038019004e00ca007c03d00120004003800f011e0d54284861d01d5003e000808f001e0134000802b024e011444f805300320c040244053807a0024003803f08ae19f449483d117022bf2026c03d0002001c12984e5037e0114106400f803214fc01e8001000e158c311805913d6174c039805b0fda094c15684e3009a1cac64784a50942038c00780530d421cca039c62300325aac5a2405b80320024000826516890166000808e809b00f400480070032125c18480ef0361012600480070361003e0078084807b002401e809d014a006414b8c7b009209b437c8a4525210126026800700320a5c0248533014a10140cb8027052229641c9805906ae594c08d4059809a006414b8b45013a029463d803d114600048a888b280930124026c09d014a036c63d9088809300f400080459146049a01ec009000e0064048853309ba00ce18081b080630794212402983ae04f200ec635024d002600c8297003a14cc014801d000e0024120867914a6065c0229289009211b40fd86b3052200cc1908392805300740cc8009003a14cc1078001000e4a242da846d235e22cc42386f30d65002600e80450012012400080070a66040c52c802905220c6cad7821d1166089c4dc40298062007400c8045001204a4299800104b200a41418067007a05640b04049832e18dc0008007004e040c2e184c909b60a0c62c8159007900260228031032e00740038679027219d4339814d0cee0844379822314b2139401b80090002001c00c80a91166199c0394045803a0662018c01d006206642fb801d046a03e4022820b0065011600e82350b36000432b803d9166014c8d74031803a066400e82350b3603e40008031116500ce64f82aa8063065c31b91af0b562094644401d806600c400e803d0002049a01ec0190efa087a018c019003a14fc00380310586087a018c0330062006401e81b70636038a01ec019006600c400e853f0a82001c01e8045058a268c01385c2808b066c00c819701ba181401981fd003a14fc21088a522860954506403d80c602bc0fe86970e9a001c01e820102ae0b140ff82250b1a04fc13b80450e0a0d8412c404587de00641808001012a1aac2f98911029204ec4ad849113f205b4489816f06aa0b3c2128385040d00f600c831b052d00ce019801c806b001c013829309c900c601880190602001c082403184f60a041418019003a14fc0008007014a0a641488095060200cc34b8157039e0b0c01880dd00a2098c47c810b042900c600c801d0a7e001c018868c8067006429f852d0a82001c02c403186d609d4095822280530004003832500520ecc1dc873b065219d442390ef087d00a61928001000e00c47a98349065e413c014900480630c94000800706761cec0ea80298cea00c200ec007003200a400e83010a950076014801d000e006414f80270522305c33c8a590726391408483250002001c1e68fc7067e3fd4018c84721dd00a6000801d012a0294003801900ce00a414f80270522305c0f88a59072610941af82ff1fea0f344388ff0805300743558019005200c412c83010e1e019c6c98001012a001c2578d6d079a3cec7e38fe70f5219c42c78035265e271447886c309be110420c861b0b823f7c1e18ad68063000404a8007003212bc14c8f6306020f3479d8ff11fce21c42c78035265e3fd447888470cea137c11e84410ad61d12014c01d00ce364c003801909b613242e183011ada0f347e383c508323f7a00ec007003a0062000c73f0c4e016c003800100520244018850714b207dc3d586f880631cfc003802901220004018805b0ff6316c0874029800200c402d80290d2e00cc3fd825b18f900ce39f8627000e141c46080a68053000401880070e7e016c31380190052138432c84a10ff605b40228033084a)))) (q (q (ReplayFast.packedGroup 6 0x12046c1a900090226a308004810f39340024085800a00040f44083800a00040f3407f800a00049a4407d94da001203cd511000901de90d800480eb53540024073a2620012038c0050002510a037d0d3000901a60db800480c31adc002405d85fa001202dc751000901663a7800480af1c640024053800244b4002405180022862027c001124d01362988004809314d4002403d800218a201dc6af000900d635c800480531ad40024027811e0012011c7530009007e3d3800480330bdc002400f824e0012005c10f0009001e00085fc800b0004002800f0626008c00582f5000e006400f842502fe05b4099819911663fc47f9886d004e3cec86a8e34804f07c403383a91f8d007e0008005001e0c4c011800b05ea00140308e34803300640338001000a003c189802300160bd41e681b107ba009c04a835100b900660008005001e0c4c01187c3084a0184722400f8002008c00f85fd000a003c29080ab00c600a40908001003e17f4002800f0a4202ac031802303da08d407c865d0052159c319801903922c5c0b385bb0912009c0784029803e001412a8028801f007c00780ab00c6008c0f68005052e18dc00582f5055e35b45a2825502ce04842dd85b1046a03e464284250456081c7bd400f8002002c00f800702760fe42fe800f0009008e000800b003e001c09d83f90bfa001428c802302a602ac007c7590222165c0074023800a2d140118005069e0a5a019c18d02d9008e000800501d2002c00f800702760fe42e680230292158c019929511220254427862503922c5c5a28167242a1d9c94840338002002c00f800702760fe42fe800513ee259c03580190baa0a5c0b38033267e1f54b789373012a53ac0334033875247c403340238046000400f8007027617f400583f906f210ec30c8519025e04b400282f51122053c2f5885910ae1d5c01988fb24e625ec4cd8968806701ac3ef87e1134a24f41f185388047000400f8007027617f400289f513ee1b0c4b3895f11f650a424984810faa04d4010c19300cd004e01a83cc8017002c00f8910801701dc0024007800e004c005401f83b6001200ccb450009004e00289af03021034433801f009d002e14b8004801310342104005800a1524017809f023a01e40058d2b000a1524004859b02da00bc046811d015e004c000801b162e2834225875d0b92014ca994013800a152401b811c8013001402b8228800b00240028019002614e4215855c8027000400940198002001435580090032004e00986770bb10066214841d00163f7445181b5004205b2002c0050852109c344800b004e006437c40058012001429c83eb072e004c23d83cc800b10ac2118009001606d40b680230d7600142ae80198026006408e802f05c2423c0c0807900a245e407340238bce15bc00988a30031002621c8009004606ec21583df08f20702011c009087210a4213868880131aac00581b5033e04cc0cc816d023a006c010822f0016569c4d78007229e0022010c0010036109cad389af044219b458b88190c262f3a005c03b0016283200cc001016a1762005c00b00762c5c07f800b007a00cc09d803b162e0fec00c80491222013406380c1004649a40a482f124d6198404a89010042019a026c0010bfa02ac0b1845d0eb2003a024c001007a006400585fd006602bc06680bf018a02ac0b18023093e080c0b2926912da052449f86c30c3250a421d8135097a061404685db043622ca01ec0010032002c09d803b162e17f401980af0bae12a408980ab1512080c4b789f9038a04f410d809500de500c0244037806e283200cc00b00762c5c00d801902d900ee000800b0bfa04ec01980af019602f406480c30156244424f83f90eb2053c4fc896f09f21464017809f004606cc005803b007a019c1d38395075204f4024c90124d605b201ec001007600cc06180bd0016008c09d80c912220fe406580ab0eb2053c4fc80af0bfa25bc10183190496050c21283ad027900ee0008033018602f40058023035e04ec064891107f2032c0558759029e27dc4fc80af0bfa25bc101849f09f2146427e85990b22116c8dd89f50d8600ec01e8319028e052427686190aea0d5421c816d04521aac9be403d8002002c01980c9027624441fc80cb01561d640a789f7237602bc2fe89f912de080c24f84fd08b616640d780c3017a008c2b484f90a3206b401e804909da09540aa4049800218dc1db87330912048434c8677004e1604857859b024a020c3e6403da5060c1465a855e807715a431b813b026a146c18c928300d20c140a48cb5076e0e144804033801604ec005803b24aa000401980ab032a17f44888049012a2144638803c809300042fe82f102da205c01e81bd006602aa01dc00b162e574400d816d031a04540b281690c9e150a007d6bb029d002e000800b08960004005815b2c520004005800f06fa2f54057803b017a032406182a107f21d640a789f913f625bc4ca815b02ce0124032851b0a464a1a024c0012c9a506428a403b8002002c038400f8002002c00780cb0895003e254811c8017003c254800b023900d62138fc68017002c569800b001e033408080c7018212a40e58a0d007200dc59e898d231a00d201bc001018e0304031825500f600bc090803b016e0e1a01ac14f0e9a26444b38035009a05b201ac5c9102e) (ReplayFast.packedGroup 6 0x1f5400880b90202026402d803500410046002800d00022c5c041898d12d60f9401b875d001201aca0e8a9100a61f540178135125e011c0668039002210941108a5f1672454440d806702ba063a006c001162e003c02f804704aa006c3ae8013003a00b41f2808700b202e4a078071112a036c1f780fb07420032016c00511520076023801b0eba003c0b68833131a263c4c9896b127e272400e83e5005a02e400c8023003e015c355845b009d00b60028013001e218413d8051081632fc0328131005a02bc06280310c621d340f982e6805b001402a840b04f60284172874d005a191c02b401d801e20cc4c6918d0026021c05e80b301b602e40578425003a0882000c04702ce4a44a7392110196145406f806901da000437b4039800a00240358027010626444af8967001e01742ca80d1017e02147f4874d0e1e116c0448516803711d40044017802e006cae881cb122200e44808403084100e607f85db0156037c1f9809d0276026c03c881b011a018c4e1845b009e1aac0b7801f00ba109200dc01707ee006415781a7003610940e581a501560104011804912e61aac909934b059d006e1fb81a70396006415781a5015601fc0118049048a091c0e04017aba2029400b82af003605b42ed81a72622105c2104035806a035c4e189cd231a258c44a859700f9005e002800900d6011c23a801b02da50740d38039039605240138017084a017429c84271f89005e0028047019a0024035941d01b206344ab8115002e2c82052c0050036028e454816c814309ec147409d91520012015c96b015e0102003c02b000d026619a8006812b03dc0034005800a0252047c0050341021e6308006810b18bc0034083967a001a03fc0d3000d01f605b800680f702c40034079814e001a03ac09d000d01c62c9800680df074c0034065897e001a031c087000d015e974800680a71b14003404daa46001a024c07d000d010603c8006807b492c003403ba7c6001a01bc06f000d00c69cc8006805f4a7400340278876001a009c49f000d003e30980068013011c08e8009015e032c06680c1018e00dc05c800f000e1aac0268019002605b42e68a0d162e184c59e807513221c3c4b380430442153407496a31521004e00280070d56025458b8b3d1152264c1f289c900b602c2007c005000e013405c8019046e090c04a8fef005200ec0b68b17167a22a44c6899302020f94487918d139238d403980f0801303fc00280070026109402e82bb001e027c04a81a7141a00242ed863300c601ec09080eb0cee10b42b186250ff22d643ad876f04fd007613d81168027004c28580fe8027001c15d800f0132069c0268a0d023a060c0e580cd0142052404980ef2d45003e15d802e801301340094005800e015c00e822f10da00c404786ff0ce601c40028009001d0016004801d10da00140418009003a009c3dc800700320174026804902de30a2018c86d00120074002c041000a1082007c3cd01ca037a004c047000e020c004806500ae0074117886d010a009c0078635109600f405d842f028200c201ec007004e019400e886d00ae08bc042803d00a61c0400780830dfe01c4119816f0002028c0528397096e0dc4ad39353046201fc1eb8f67073d029604180090125020e4368082801321b400480838842102c0074009800e015c00e822f10da00f40428027001e02940418009084a285402e81e48013001c02b822f10da00f4029870100ca0294089832b004e212c00481f302de000406080d514190296003886d003a015c117803d00a61c0403882b5004e01944258009022a026404f80b901aa071c0a24065804e00240328355141a30740274065800e21b402b801d045e00f402986ff00e2009c00480010146283407c87d5014a27bc4ca897d167a23ec0a48957183a019406096508147031ca94403d800e015c1178027001221b433d867301f2283200ec42710da028c1ee8067008e00740138009141a10a407a92491ac60a040cd8099007a43ec07140a3800e015c117400990da00240074083903e22a4041405190ce09ec20583d2801b100c0b58cdf03460034007404f824201ac07e4033806a11fa008c40310c22ffc661827b0bf2182418f81df13ca141c0058a5d158d001e02380e10146013c0b38011020e030c50b80e1020e032c06f80a3009e04140738167000e0144a55899112ce0374019410781c2028cb14804e81bb0e7406e8106820b45e407040a383b2001a00bc0f52bf2026405140118022059c00b402790da009a081c6ab052608fa07dca5f0499022632c87d5108e02240b64047852e2d14b56811f001501161828046800b0114002401d803a0012040c0810009024e049800481f3099400240f384ba0012078c21300090006002800104a10106020800481df000434840ed821a0012075c00109d90156000805481d3000422940e780022ec2072c4f10009038e000817700090386000844a81bf00140008278805b00b4002405f800a000402f40dd905a001206dc1c30009026e04d800481af0bcc00240d397be0012068cb930009033e0be8004817f556400240bdac9e001205dc219000902de5608004816b29fc00240b38aae0012058cc37000902a610b8004814f503400240a5aa1a001204ec1750009025e23180048123245c002408f800207bc00240038006)) (q (ReplayFast.packedGroup 5 0x32458b400f801200640098015013a05b400d8029003e001c014874d0762003c4d5806f02a21df4130401b800e1d340098015013a05b41d8801b003a007c00789ab22d601c4130401f800e0024009809d02da0ec40c589010126057c40c801700862754497837f060a1b2200ec007001201742128013013a05b41d886ab001a24040af8819002e0074b2089d5125e395a00ec007001a004c4808017003602ac04e816d1032057c004809300ba1094355874d07621f5400e893506fe0e041828205193607d437c401d800200544648031141a02bc2a88872802f0fcc00e8b168013001c0ec8007002602740b683b11202057c40c8011003a0024b2089d5125e0dfc182836a8013004c4808011003a005400f801700d600fc0048fdf190602ac451891100463fca00bc005000e007c04e8013120205b40c587d5103200541d8885b0042052400b8fc48043001c00283b10c4a468428383b70e1e00a403b4017800e000404e818b002624040b68011002a15842b5802702aa4fe400d80ab002e244406484150366582408a4017800e20640af82af0046025400b84610d56018421281f10df24a0471d88df1e81007e003809d002624040b68011003a007c1d88eda803f001c3ea8901002a05b409a817b003e24bc4ea8097011e38d42b8806b1c65007e00381350faa05b440c815f07620dfc0c78044803b00141f88170802700045068013001a15b40494013800e076400980ad0011004e0038005013a05b40c5801510b64b443a680ab002e004c081831a8027001400380010026109404e816d0316005442d92d10e9a02ac00b86ab105601b490180810635005e00383b1003e270c4e3896b12ce49c401e4013800a00040038015013a05b41d8818b10b60174506806100264b4200ac5190012037a009c74d003e270c4e689c712d626544b18967007620fc2cb8033007a006c055401180022832006c1d9000f0004023800d0036004409e8327000e05140078075002e07e4009816d10662c94015898c80270014000813d008e003400d8327002222a40034011800a000400b8b4b03f100360028001002e07e40068001002e07e4023813d010626344b58011049e00dc19380cb231a01cc9018c40802300140518001027a020c4c989c91322259c2e3801703f220c401480431882004412780a90e9a01bc03d832711ce0512008c005000201d400b81f9012200365a581448003005c0008b17001a020c2e3899112ce00440b6802900860884ade8a91005e014c02681350faa00540334011800a22a40028001162e0034041898d12d6017c02383e5006e1d74004806b283a2a440178053026a) (q (ReplayFast.packedGroup 2 0x81421282bf0ae624941378283059a31e40578067191a0cbc1838025013e07cc0258e6a8017000c0054009a2f20042001c00703ae00040048003001a024c20a8a0c8007001c0ec8005000e027400780f3104a20a440a8009002605b41d88901012627940af801700061aaca8489d5125e0e0410282ed038a) (ReplayFast.packedGroup 1 0x1c0eb8001000e00140ec800b0012000c5068495011604bc6378ce1032e033c0af881b07ea024c4888895016a27dc4fc91bb122632d41c08931060a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33624 : (runProg 6 (evenMask 217) (s33624,get4 s33624 0) p33624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h32 h68 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s33624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2988,(R Z7688 u92 92),(R u1 Z3 1)⟩,⟨(R Z933 u81 81),(R Z3980 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1591,(R (R Z5217 u22 22) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R Z6742 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u128 Z3195 128),Z7843,(R u65 Z231 65)⟩,⟨(R u93 Z1076 93),(R Z4704 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5644 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6964,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z3512,Z366,Z366⟩,⟨(R u32 Z1221 32),Z4939,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,Z6154,Z2026,Z2026⟩,⟨(R u113 Z2714 113),Z7257,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3716,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1385,(R (R Z5099 u22 22) u78 78),Z1385,Z1385⟩,⟨Z2199,Z6502,Z2199,Z2199⟩,⟨Z2835,(R Z7512 u92 92),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3033 107),Z7724,(R u65 Z32 65)⟩,⟨Z979,(R Z4123 u78 78),Z979,Z979⟩,⟨(R u32 (R u16 Z1631 16) 32),(R Z5305 u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u45 Z2339 45),(R Z6797 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z286,(R u128 Z3244 128),Z286,Z286⟩,⟨Z1141,(R Z4761 u78 78),Z1141,Z1141⟩,⟨(R u109 Z1918 109),(R Z5823 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R Z7070 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3553,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1299 93),Z4996,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2053,Z6296,Z2053,Z2053⟩,⟨Z2762,Z7408,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z685 16),Z3771,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1422,(R Z5120 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2227 107),(R Z6554 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2861 u64 64),(R Z7578 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3078 u64 64),(R Z7748 u92 92),(R u65 Z71 65)⟩,⟨Z996,(R Z4180 u78 78),Z996,Z996⟩,⟨Z1756,Z5405,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z6837 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z330,Z3322,Z330,Z330⟩,⟨Z1157,(R Z4833 u112 112),Z1157,Z1157⟩,⟨Z1970,(R Z5962 u68 68),Z1970,Z1970⟩,⟨Z2651,(R Z7190 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z485,Z3614,Z485,Z485⟩,⟨Z1321,(R Z5060 u78 78),Z1321,Z1321⟩,⟨Z2069,Z6340,Z2069,Z2069⟩,⟨Z2781,(R Z7431 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z781 16),Z3825,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1504 93),(R Z5159 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2244 43),Z6618,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R (R Z7643 u88 88) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z160,(R u109 (R u93 Z3141 93) 109),Z7776,Z160⟩,⟨Z1019,Z4484,Z1019,Z1019⟩,⟨(R u43 Z1802 43),(R (R Z5500 u22 22) u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),Z6903,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z349,Z3395,Z349,Z349⟩,⟨Z1193,(R (R Z4906 u22 22) u78 78),Z1193,Z1193⟩,⟨Z1990,(R Z6022 u68 68),Z1990,Z1990⟩,⟨Z2672,(R Z7233 u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u43 Z531 43),Z3656,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1352,(R Z5081 u78 78),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6450 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,Z7459,Z2816,Z2816⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3864,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1538,(R Z5177 u78 78),Z1538,Z1538⟩,⟨(R u45 Z2299 45),Z6694,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,(R Z7662 u88 88),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2993,(R Z7693 u92 92),(R u1 Z9 1)⟩,⟨Z953,(R Z4032 u112 112),Z953,Z953⟩,⟨(R u93 Z1612 93),(R Z5242 u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 Z2326 109),(R (R Z6754 u68 68) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3202,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),Z4734,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1874,(R Z5699 u112 112),Z1874,Z1874⟩,⟨Z2575,(R Z6975 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),Z3522,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1258,Z4949,Z1258,Z1258⟩,⟨Z2035,(R Z6186 u88 88),Z2035,Z2035⟩,⟨(R u113 Z2725 113),Z7281,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z3737,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1404,(R Z5103 u78 78),Z1404,Z1404⟩,⟨Z2203,Z6518,Z2203,Z2203⟩,⟨Z2839,(R Z7524 u92 92),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3042 107),Z7730,(R u1 Z38 1)⟩,⟨(R Z983 u81 81),(R Z4136 u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5335 u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6809 u68 68),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R Z295 u78 78),(R u128 Z3291 128),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u88 88),(R Z4766 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1931 109),(R Z5831 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R Z7110 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3560,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1309,Z5030,Z1309,Z1309⟩,⟨Z2057,Z6308,Z2057,Z2057⟩,⟨Z2769,Z7416,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z732 16),Z3794,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1426 32),(R Z5124 u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2232 107),Z6570,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2866 u64 64),(R Z7591 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3090 128),(R Z7754 u92 92),(R u1 Z91 1)⟩,⟨Z1000,(R Z4235 u112 112),Z1000,Z1000⟩,⟨Z1772,(R (R Z5426 u22 22) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R (R Z6845 u68 68) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3337,Z334,Z334⟩,⟨Z1164,(R Z4878 u112 112),Z1164,Z1164⟩,⟨Z1976,(R Z5976 u68 68),Z1976,Z1976⟩,⟨Z2660,Z7196,Z2660,Z2660⟩⟩,⟨⟨Z499,Z3618,Z499,Z499⟩,⟨Z1325,(R Z5066 u78 78),Z1325,Z1325⟩,⟨Z2081,(R Z6356 u88 88),Z2081,Z2081⟩,⟨Z2785,Z7438,Z2785,Z2785⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z3829,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u93 Z1509 93),(R Z5163 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2248 43),Z6634,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2924 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z164,(R u109 (R u93 Z3150 93) 109),Z7784,Z164⟩,⟨(R (R Z1039 u68 68) u92 92),Z4596,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u107 Z1819 107),(R Z5527 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6933,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3488,Z353,Z353⟩,⟨(R Z1197 u88 88),(R Z4912 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1994,(R Z6062 u92 92),Z1994,Z1994⟩,⟨Z2676,(R Z7238 u92 92),Z2676,Z2676⟩⟩,⟨⟨(R u107 Z547 107),Z3675,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1356 u92 92),(R Z5085 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6460 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2820,Z7476,Z2820,Z2820⟩⟩,⟨⟨(R Z905 u22 22),Z3874,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1554 93),(R Z5182 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2308 45),(R (R Z6719 u68 68) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2970,(R Z7668 u88 88),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2997,Z7702,(R u65 Z20 65)⟩,⟨Z959,Z4076,Z959,Z959⟩,⟨Z1616,(R Z5280 u112 112),Z1616,Z1616⟩,⟨(R u45 Z2330 45),(R (R Z6781 u68 68) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3234 u64 64),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1127,(R Z4751 u78 78),Z1127,Z1127⟩,⟨Z1884,Z5792,Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R Z6982 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z376,Z3539,Z376,Z376⟩,⟨(R Z1279 u29 29),(R Z4960 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨Z2736,Z7287,Z2736,Z2736⟩⟩,⟨⟨(R u45 Z633 45),Z3760,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1410 u92 92),(R (R Z5110 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6534 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2844,(R Z7529 u92 92),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3052,(R Z7736 u92 92),(R u1 Z42 1)⟩,⟨(R Z988 u81 81),(R Z4161 u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5360,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6821 u68 68) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z308,(R u128 (R Z3312 u96 96) 128),Z308,Z308⟩,⟨Z1149,Z4791,Z1149,Z1149⟩,⟨Z1950,(R Z5853 u112 112),Z1950,Z1950⟩,⟨Z2637,(R Z7129 u92 92),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z449 65),Z3575,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1313,Z5044,Z1313,Z1313⟩,⟨Z2061,Z6318,Z2061,Z2061⟩,⟨Z2773,Z7421,Z2773,Z2773⟩⟩,⟨⟨(R Z772 u80 80),Z3810,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1432 32),(R Z5130 u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 Z2236 107),Z6586,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z2871 128),Z7602,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 Z3108 45),(R Z7759 u92 92),(R u65 Z126 65)⟩,⟨Z1004,(R Z4359 u22 22),Z1004,Z1004⟩,⟨Z1778,(R Z5453 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6850 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z341,Z3372,Z341,Z341⟩,⟨Z1185,(R Z4889 u112 112),Z1185,Z1185⟩,⟨Z1982,(R (R Z5990 u68 68) u92 92),Z1982,Z1982⟩,⟨Z2664,Z7211,Z2664,Z2664⟩⟩,⟨⟨(R Z506 u78 78),Z3633,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,(R Z5070 u78 78),Z1333,Z1333⟩,⟨Z2088,Z6374,Z2088,Z2088⟩,⟨Z2796,(R Z7446 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z3847,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u93 Z1515 93),(R (R Z5167 u78 78) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2270 107),Z6654,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2937 113),(R Z7652 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z194,Z3176,Z7808,Z194⟩,⟨(R (R Z1063 u22 22) u29 29),Z4624,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1833,(R Z5578 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6939,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3495,Z357,Z357⟩,⟨Z1207,(R (R Z4916 u78 78) u112 112),Z1207,Z1207⟩,⟨Z2006,Z6102,Z2006,Z2006⟩,⟨Z2680,Z7246,Z2680,Z2680⟩⟩,⟨⟨(R u107 Z556 107),Z3686,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R (R Z5089 u22 22) u78 78),Z1360,Z1360⟩,⟨Z2175,(R Z6474 u88 88),Z2175,Z2175⟩,⟨Z2827,Z7486,Z2827,Z2827⟩⟩,⟨⟨Z920,Z3880,Z920,Z920⟩,⟨(R u32 Z1577 32),(R (R Z5186 u78 78) u112 112),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2313 109),(R Z6724 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2978,(R Z7674 u88 88),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3009 43),Z7718,(R u65 Z25 65)⟩,⟨Z969,Z4108,Z969,Z969⟩,⟨(R u32 Z1626 32),Z5300,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u45 Z2334 45),(R Z6788 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z276,(R u128 Z3238 128),Z276,Z276⟩,⟨Z1131,(R Z4755 u78 78),Z1131,Z1131⟩,⟨(R Z1888 u68 68),(R Z5807 u112 112),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨(R u113 Z2603 113),(R Z6999 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3545,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1286 93),(R Z4974 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z6218,Z2049,Z2049⟩,⟨Z2748,(R Z7401 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3764,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1418 32),(R Z5114 u78 78),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2223 43),(R Z6542 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2852,Z7536,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3073 u64 64),(R Z7743 u92 92),(R u65 Z67 65)⟩,⟨Z992,(R (R Z4169 u78 78) u112 112),Z992,Z992⟩,⟨Z1731,Z5393,Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R Z6825 u68 68) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z321,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z321,Z321⟩,⟨Z1153,(R (R Z4808 u22 22) u112 112),Z1153,Z1153⟩,⟨Z1962,(R Z5863 u112 112),Z1962,Z1962⟩,⟨Z2647,Z7139,Z2647,Z2647⟩⟩,⟨⟨Z475,Z3601,Z475,Z475⟩,⟨Z1317,(R Z5050 u112 112),Z1317,Z1317⟩,⟨Z2065,Z6330,Z2065,Z2065⟩,⟨Z2777,(R Z7427 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z776,Z3816,Z776,Z776⟩,⟨(R u93 Z1497 93),(R Z5135 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2240 107),Z6604,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2878,(R Z7638 u88 88),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u45 Z3119 45),(R Z7764 u92 92),(R Z139 u68 68)⟩,⟨Z1008,(R Z4404 u112 112),Z1008,Z1008⟩,⟨Z1782,(R (R Z5489 u22 22) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6866 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z345,Z3380,Z345,Z345⟩,⟨Z1189,(R Z4897 u112 112),Z1189,Z1189⟩,⟨Z1986,(R Z6002 u68 68),Z1986,Z1986⟩,⟨Z2668,(R Z7227 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R Z510 u78 78),Z3641,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R Z5074 u78 78),Z1342,Z1342⟩,⟨(R Z2097 u112 112),Z6390,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2807,(R Z7451 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z3860,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1519,(R (R Z5173 u78 78) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2277 107),Z6674,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2950,(R Z7656 u88 88),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3182 u64 64),Z7833,(R u65 Z221 65)⟩,⟨(R Z1068 u29 29),Z4648,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1853,(R Z5627 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6949 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3501,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1211,(R Z4920 u78 78),Z1211,Z1211⟩,⟨Z2020,Z6134,Z2020,Z2020⟩,⟨(R u49 Z2694 49),(R Z7251 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨Z1371,(R (R Z5095 u22 22) u78 78),Z1371,Z1371⟩,⟨Z2180,(R Z6486 u88 88),Z2180,Z2180⟩,⟨Z2831,(R Z7505 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z924,Z3884,Z924,Z924⟩,⟨(R u32 Z1581 32),(R Z5192 u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2317 109),(R Z6733 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2984,(R Z7679 u88 88),Z2984,Z2984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2989,(R Z7690 u92 92),(R u1 Z4 1)⟩,⟨(R Z934 u81 81),Z3984,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1609 93),(R Z5219 u22 22),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 Z2323 109),(R Z6746 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u128 Z3197 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R Z4708 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z5645 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3517,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1224 u22 22),Z4940,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2028,Z6158,Z2028,Z2028⟩,⟨(R u113 Z2718 113),Z7260,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),Z3719,(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨Z1397,(R (R Z5100 u22 22) u78 78),Z1397,Z1397⟩,⟨Z2200,Z6506,Z2200,Z2200⟩,⟨Z2836,Z7520,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3035 107),Z7725,(R (R u65 Z34 65) u81 81)⟩,⟨Z980,(R Z4124 u78 78),Z980,Z980⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5306 u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u109 Z2360 109),(R Z6801 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z289,(R u128 Z3246 128),Z289,Z289⟩,⟨(R Z1142 u88 88),(R Z4762 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1924 109),Z5826,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z7085 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3555,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1304 u81 81),(R Z4997 u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2054,Z6300,Z2054,Z2054⟩,⟨Z2763,Z7409,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z687 16),Z3773,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1423,(R Z5121 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2228 107),(R Z6558 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2862 u64 64),Z7583,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u128 Z3079 128),(R Z7749 u92 92),(R Z87 u68 68)⟩,⟨Z997,(R Z4184 u78 78),Z997,Z997⟩,⟨Z1768,(R Z5408 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R (R Z6839 u68 68) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,Z3324,Z331,Z331⟩,⟨Z1158,(R Z4844 u112 112),Z1158,Z1158⟩,⟨Z1972,(R Z5970 u68 68),Z1972,Z1972⟩,⟨Z2653,Z7191,Z2653,Z2653⟩⟩,⟨⟨Z488,Z3615,Z488,Z488⟩,⟨Z1322,(R Z5061 u78 78),Z1322,Z1322⟩,⟨Z2076,Z6342,Z2076,Z2076⟩,⟨Z2782,(R Z7432 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z782 16),Z3826,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1505 93),(R (R Z5160 u78 78) u112 112),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u43 Z2245 43),Z6620,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2908 49),(R (R Z7644 u88 88) u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨Z161,(R u109 Z3143 109),Z7777,Z161⟩,⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4496 u112 112),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1807,(R (R Z5501 u22 22) u112 112),Z1807,Z1807⟩,⟨(R u49 Z2525 49),Z6906,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z350,Z3412,Z350,Z350⟩,⟨Z1194,(R Z4907 u78 78),Z1194,Z1194⟩,⟨Z1991,Z6034,Z1991,Z1991⟩,⟨Z2673,(R Z7234 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u43 Z532 43),Z3658,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1353,(R Z5082 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6454 u88 88) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2817,Z7468,Z2817,Z2817⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3866,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1544 u22 22) u29 29),(R (R Z5178 u78 78) u112 112),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u45 Z2300 45),Z6702,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,(R Z7663 u88 88),Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2994,(R Z7694 u92 92),(R u1 Z16 1)⟩,⟨Z954,(R Z4052 u78 78),Z954,Z954⟩,⟨(R u93 Z1613 93),(R Z5253 u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 Z2327 109),(R Z6755 u68 68),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z244,Z3209,Z244,Z244⟩,⟨(R u93 Z1088 93),(R Z4736 u22 22),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1875,(R Z5701 u112 112),Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R Z6976 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3524,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1275 u29 29),(R Z4952 u22 22),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2038,Z6190,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z7283,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u92 92),Z3756,(R (R (R Z616 u68 68) u80 80) u92 92),(R (R (R Z616 u68 68) u80 80) u92 92)⟩,⟨(R Z1407 u92 92),(R Z5106 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2204,Z6522,Z2204,Z2204⟩,⟨Z2840,(R Z7525 u92 92),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3044 107),(R Z7733 u92 92),(R u1 Z39 1)⟩,⟨(R Z984 u81 81),(R Z4144 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5347 u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6811 u68 68),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z296,(R u128 Z3292 128),Z296,Z296⟩,⟨Z1146,(R Z4767 u78 78),Z1146,Z1146⟩,⟨(R u109 Z1936 109),(R Z5838 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2628,(R Z7112 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3564,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,(R Z5031 u112 112),Z1310,Z1310⟩,⟨Z2058,(R Z6310 u92 92),Z2058,Z2058⟩,⟨Z2770,Z7417,Z2770,Z2770⟩⟩,⟨⟨Z750,Z3795,Z750,Z750⟩,⟨Z1428,(R Z5125 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2233 107),Z6574,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,(R Z7592 u92 92),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3095 128),(R Z7755 u92 92),(R u1 Z100 1)⟩,⟨Z1001,(R Z4236 u112 112),Z1001,Z1001⟩,⟨Z1774,(R Z5428 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R (R Z6846 u68 68) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z3353,Z335,Z335⟩,⟨Z1167,Z4879,Z1167,Z1167⟩,⟨Z1979,(R (R Z5982 u68 68) u88 88),Z1979,Z1979⟩,⟨Z2661,Z7197,Z2661,Z2661⟩⟩,⟨⟨Z500,Z3619,Z500,Z500⟩,⟨Z1326,(R Z5067 u78 78),Z1326,Z1326⟩,⟨Z2082,(R Z6362 u92 92),Z2082,Z2082⟩,⟨Z2786,Z7441,Z2786,Z2786⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z3830,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u93 Z1510 93),(R Z5164 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2249 43),Z6638,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2928 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z165,(R u109 (R u93 Z3151 93) 109),Z7785,Z165⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4600,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u107 Z1827 107),(R Z5567 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z6934 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3489,Z354,Z354⟩,⟨(R Z1198 u88 88),(R Z4913 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,Z6066,Z1995,Z1995⟩,⟨Z2677,Z7239,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z548 107),Z3680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1357 u92 92),(R Z5086 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2155,(R Z6466 u88 88),Z2155,Z2155⟩,⟨Z2821,Z7477,Z2821,Z2821⟩⟩,⟨⟨(R Z906 u22 22),Z3875,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1563,(R (R Z5183 u78 78) u112 112),Z1563,Z1563⟩,⟨(R u45 Z2309 45),(R (R Z6721 u68 68) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2973,(R Z7669 u88 88),Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2998,Z7703,(R u65 Z21 65)⟩,⟨Z960,Z4088,Z960,Z960⟩,⟨Z1617,(R Z5287 u112 112),Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R Z6782 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3235 u64 64),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1128,(R Z4752 u78 78),Z1128,Z1128⟩,⟨(R Z1885 u68 68),(R Z5797 u112 112),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u49 Z2588 49),Z6987,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z3540,Z383,Z383⟩,⟨(R u93 Z1281 93),(R (R Z4961 u22 22) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z6206,Z2046,Z2046⟩,⟨Z2737,Z7288,Z2737,Z2737⟩⟩,⟨⟨(R u109 Z657 109),Z3761,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1411 u92 92),(R Z5111 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6536 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2846,Z7532,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3061,(R Z7737 u92 92),(R u1 Z44 1)⟩,⟨Z989,(R Z4163 u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5382,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6822 u68 68) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z309,(R u128 (R (R Z3313 u96 96) u112 112) 128),Z309,Z309⟩,⟨Z1150,(R Z4794 u112 112),Z1150,Z1150⟩,⟨Z1955,(R Z5854 u112 112),Z1955,Z1955⟩,⟨Z2639,(R Z7130 u92 92),Z2639,Z2639⟩⟩,⟨⟨Z455,Z3577,Z455,Z455⟩,⟨Z1314,(R Z5047 u112 112),Z1314,Z1314⟩,⟨Z2062,Z6322,Z2062,Z2062⟩,⟨Z2774,(R Z7423 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z773 u80 80),Z3811,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5131 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2237 107),Z6590,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2872,(R (R Z7633 u88 88) u92 92),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 Z3111 45),(R Z7760 u92 92),(R u65 Z127 65)⟩,⟨Z1005,Z4376,Z1005,Z1005⟩,⟨Z1779,(R Z5482 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6851 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z342,Z3373,Z342,Z342⟩,⟨Z1186,(R Z4894 u112 112),Z1186,Z1186⟩,⟨Z1983,(R (R Z5992 u68 68) u92 92),Z1983,Z1983⟩,⟨Z2665,Z7216,Z2665,Z2665⟩⟩,⟨⟨(R Z507 u78 78),Z3635,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1338,(R Z5071 u78 78),Z1338,Z1338⟩,⟨Z2091,Z6378,Z2091,Z2091⟩,⟨Z2797,(R Z7447 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z792 16),Z3854,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1516 93),(R Z5170 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2271 107),Z6658,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2942,(R Z7653 u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3177,Z7809,(R u1 Z195 1)⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z4632 u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1837,(R Z5593 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6941,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3496,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1208,(R Z4917 u78 78),Z1208,Z1208⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨Z2681,(R Z7248 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3688,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,(R (R Z5090 u22 22) u78 78),Z1361,Z1361⟩,⟨Z2176,(R Z6476 u88 88),Z2176,Z2176⟩,⟨Z2828,(R (R Z7502 u88 88) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z921,Z3881,Z921,Z921⟩,⟨(R u32 Z1578 32),(R Z5188 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2314 109),(R Z6725 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2979,(R Z7675 u88 88),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u43 Z3018 43),Z7720,(R u65 Z27 65)⟩,⟨Z970,Z4116,Z970,Z970⟩,⟨(R u32 Z1627 32),Z5301,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 Z2335 45),(R Z6790 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z277,(R u128 Z3239 128),Z277,Z277⟩,⟨Z1138,(R Z4756 u78 78),Z1138,Z1138⟩,⟨(R Z1889 u68 68),(R Z5808 u112 112),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨(R u113 Z2604 113),Z7003,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3546,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z4979,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z6222,Z2050,Z2050⟩,⟨(R Z2756 u22 22),Z7402,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3765,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 Z1419 32),(R Z5115 u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2224 43),(R Z6546 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2853,Z7549,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3074 u64 64),(R Z7744 u92 92),(R u65 Z68 65)⟩,⟨Z993,(R (R Z4171 u78 78) u112 112),Z993,Z993⟩,⟨Z1742,Z5395,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R (R Z6826 u68 68) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z323,Z3317,Z323,Z323⟩,⟨Z1154,(R Z4809 u22 22),Z1154,Z1154⟩,⟨Z1964,(R Z5866 u112 112),Z1964,Z1964⟩,⟨Z2648,Z7142,Z2648,Z2648⟩⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨Z1318,(R Z5057 u78 78),Z1318,Z1318⟩,⟨Z2066,Z6332,Z2066,Z2066⟩,⟨Z2778,(R Z7428 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z778 16),Z3817,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1498 93),(R Z5137 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2241 107),Z6606,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z2880 128),(R Z7639 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨Z149,(R u109 Z3134 109),(R Z7766 u92 92),Z149⟩,⟨Z1009,Z4408,Z1009,Z1009⟩,⟨Z1784,(R (R Z5494 u22 22) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6889 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z346,Z3382,Z346,Z346⟩,⟨Z1190,Z4899,Z1190,Z1190⟩,⟨Z1987,(R Z6006 u68 68),Z1987,Z1987⟩,⟨Z2669,(R (R Z7228 u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z511 u78 78),Z3651,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,(R Z5076 u78 78),Z1343,Z1343⟩,⟨(R Z2099 u112 112),Z6394,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2809,Z7455,Z2809,Z2809⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z3861,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1531 32),(R Z5174 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u107 Z2278 107),Z6678,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2958,(R Z7657 u88 88),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3184 u64 64),Z7834,(R u65 Z225 65)⟩,⟨(R u93 Z1070 93),(R Z4656 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z5633 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6952,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,Z3505,Z363,Z363⟩,⟨(R u32 Z1218 32),(R Z4922 u22 22),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6138,Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R Z7252 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3712,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1381,(R (R Z5096 u22 22) u78 78),Z1381,Z1381⟩,⟨Z2195,(R Z6494 u92 92),Z2195,Z2195⟩,⟨Z2832,(R Z7506 u88 88),Z2832,Z2832⟩⟩,⟨⟨Z926,Z3885,Z926,Z926⟩,⟨(R u32 Z1582 32),(R Z5203 u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2319 109),(R (R Z6736 u68 68) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2985,(R Z7680 u88 88),Z2985,Z2985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2990,(R Z7691 u92 92),(R u1 Z5 1)⟩,⟨Z936,(R Z4029 u112 112),Z936,Z936⟩,⟨(R u93 Z1610 93),(R Z5221 u22 22),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2324 109),(R Z6751 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 Z3199 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1078,Z4732,Z1078,Z1078⟩,⟨Z1866,(R Z5646 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z6973 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3519,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1254,Z4946,Z1254,Z1254⟩,⟨Z2032,Z6174,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z7263,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3721,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1398,(R (R Z5101 u22 22) u78 78),Z1398,Z1398⟩,⟨Z2201,Z6510,Z2201,Z2201⟩,⟨Z2837,(R Z7522 u92 92),Z2837,Z2837⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3037 107),Z7727,Z35⟩,⟨Z981,(R Z4127 u78 78),Z981,Z981⟩,⟨(R u32 Z1636 32),Z5310,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u109 Z2361 109),(R Z6803 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z292,Z3255,Z292,Z292⟩,⟨(R Z1143 u88 88),(R (R Z4763 u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1925 109),(R Z5828 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z7098,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3557,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,Z4999,Z1307,Z1307⟩,⟨Z2055,(R Z6304 u88 88),Z2055,Z2055⟩,⟨Z2764,Z7412,Z2764,Z2764⟩⟩,⟨⟨Z688,Z3774,Z688,Z688⟩,⟨(R u32 Z1424 32),(R (R Z5122 u78 78) u112 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2229 107),(R Z6562 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2864 u64 64),Z7586,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3083 128),(R Z7750 u92 92),Z88⟩,⟨Z998,(R Z4188 u78 78),Z998,Z998⟩,⟨Z1770,(R Z5409 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2502 49),(R (R Z6842 u68 68) u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z332,Z3325,Z332,Z332⟩,⟨Z1160,(R Z4871 u112 112),Z1160,Z1160⟩,⟨Z1973,(R Z5972 u68 68),Z1973,Z1973⟩,⟨Z2654,(R Z7192 u92 92),Z2654,Z2654⟩⟩,⟨⟨Z489,Z3616,Z489,Z489⟩,⟨Z1323,(R Z5064 u78 78),Z1323,Z1323⟩,⟨Z2078,Z6344,Z2078,Z2078⟩,⟨Z2783,(R Z7434 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z3827,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u93 Z1506 93),(R Z5161 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2246 43),Z6622,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2911 49),(R (R Z7645 u88 88) u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨Z162,(R u109 Z3145 109),Z7779,Z162⟩,⟨(R (R Z1037 u88 88) u92 92),Z4508,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5502 u22 22) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z6907 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z351,Z3417,Z351,Z351⟩,⟨(R Z1195 u88 88),(R Z4908 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1992,Z6044,Z1992,Z1992⟩,⟨Z2674,(R Z7235 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u107 Z542 107),Z3671,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1354 u92 92),(R (R Z5083 u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6456 u88 88) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,Z7471,Z2818,Z2818⟩⟩,⟨⟨Z883,Z3868,Z883,Z883⟩,⟨(R u93 Z1550 93),(R Z5179 u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2306 45),(R Z6713 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2965,(R Z7664 u88 88),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2995,(R Z7695 u92 92),(R u1 Z18 1)⟩,⟨Z957,Z4060,Z957,Z957⟩,⟨(R u93 Z1614 93),Z5255,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2328 109),(R Z6762 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z247,Z3211,Z247,Z247⟩,⟨(R Z1091 u81 81),(R Z4746 u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1877,Z5789,Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z6977 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3525,Z372,Z372⟩,⟨(R Z1276 u29 29),(R Z4954 u22 22),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2041,(R Z6194 u92 92),Z2041,Z2041⟩,⟨Z2731,Z7284,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u92 92),Z3758,(R (R (R Z617 u68 68) u80 80) u92 92),(R (R (R Z617 u68 68) u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R Z5107 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,Z6526,Z2205,Z2205⟩,⟨Z2841,(R Z7526 u92 92),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3045 107),(R Z7734 u92 92),(R u1 Z40 1)⟩,⟨(R Z985 u81 81),(R Z4156 u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u32 Z1647 32) u64 64),Z5349,(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6819 u68 68) u88 88) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),(R u128 Z3295 128),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u88 88),(R Z4779 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1939,(R Z5843 u112 112),Z1939,Z1939⟩,⟨Z2633,(R Z7116 u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z443 65),Z3569,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1311,(R Z5037 u112 112),Z1311,Z1311⟩,⟨Z2059,(R Z6312 u92 92),Z2059,Z2059⟩,⟨Z2771,Z7418,Z2771,Z2771⟩⟩,⟨⟨Z764,Z3799,Z764,Z764⟩,⟨(R u32 Z1430 32),(R Z5126 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2234 107),Z6578,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z2868 128),(R Z7595 u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3102 u92 92),(R Z7756 u92 92),(R u1 Z104 1)⟩,⟨Z1002,(R Z4323 u22 22),Z1002,Z1002⟩,⟨Z1775,(R (R Z5438 u22 22) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z6848 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z336,Z3357,Z336,Z336⟩,⟨Z1172,(R Z4884 u112 112),Z1172,Z1172⟩,⟨Z1980,(R (R Z5984 u68 68) u88 88),Z1980,Z1980⟩,⟨Z2662,Z7200,Z2662,Z2662⟩⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨Z1327,(R (R Z5068 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2085,Z6366,Z2085,Z2085⟩,⟨Z2787,Z7442,Z2787,Z2787⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z3831,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u93 Z1513 93),(R Z5165 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u43 Z2250 43),Z6642,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2930 113),(R (R Z7649 u88 88) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨Z166,Z3158,Z7788,Z166⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4604 u112 112),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u107 Z1828 107),(R Z5572 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),Z6935,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3491,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1199 u88 88),(R Z4914 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6074,Z1996,Z1996⟩,⟨Z2678,Z7242,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z551 107),Z3682,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1358,(R Z5087 u78 78),Z1358,Z1358⟩,⟨Z2169,(R Z6470 u88 88),Z2169,Z2169⟩,⟨Z2822,Z7480,Z2822,Z2822⟩⟩,⟨⟨Z907,Z3876,Z907,Z907⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5184 u78 78) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2311 45),(R Z6722 u68 68),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2975,(R Z7670 u88 88),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2999,Z7713,(R u65 Z23 65)⟩,⟨Z967,Z4092,Z967,Z967⟩,⟨Z1618,(R Z5293 u112 112),Z1618,Z1618⟩,⟨(R u45 Z2332 45),(R (R Z6783 u68 68) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3236 u64 64),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1129,(R (R Z4753 u22 22) u78 78),Z1129,Z1129⟩,⟨(R Z1886 u68 68),Z5798,(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨(R u49 Z2591 49),Z6990,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3542,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1283,(R Z4962 u22 22),Z1283,Z1283⟩,⟨Z2047,Z6210,Z2047,Z2047⟩,⟨Z2745,(R Z7399 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u109 Z659 109),Z3762,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1414 32),(R Z5112 u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u43 Z2214 43),(R Z6538 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2847,Z7533,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3067,(R Z7738 u92 92),(R u1 Z45 1)⟩,⟨Z990,(R Z4164 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5391,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6823 u68 68) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z310,(R u128 (R (R Z3314 u96 96) u112 112) 128),Z310,Z310⟩,⟨Z1151,Z4795,Z1151,Z1151⟩,⟨Z1956,(R Z5855 u112 112),Z1956,Z1956⟩,⟨Z2645,(R Z7131 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨Z1315,(R Z5048 u112 112),Z1315,Z1315⟩,⟨Z2063,Z6326,Z2063,Z2063⟩,⟨Z2775,(R (R Z7424 u88 88) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R Z774 u80 80),Z3813,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5132 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2238 107),Z6594,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z2874 128),(R Z7634 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 Z3113 45),(R Z7761 u92 92),(R u65 Z128 65)⟩,⟨Z1006,Z4388,Z1006,Z1006⟩,⟨Z1780,(R Z5484 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6853 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3375,Z343,Z343⟩,⟨Z1187,(R Z4895 u112 112),Z1187,Z1187⟩,⟨Z1984,(R Z5994 u68 68),Z1984,Z1984⟩,⟨Z2666,(R Z7217 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R Z508 u78 78),Z3637,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R Z5072 u78 78),Z1340,Z1340⟩,⟨Z2094,Z6382,Z2094,Z2094⟩,⟨Z2802,(R Z7448 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z3858,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u93 Z1517 93),(R Z5171 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2272 107),Z6662,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2946,(R Z7654 u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3180 u64 64),Z7812,(R u1 Z200 1)⟩,⟨(R Z1065 u22 22),Z4636,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1849,Z5595,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6943,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3498,Z359,Z359⟩,⟨(R u32 Z1209 32),(R Z4918 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,Z6112,Z2017,Z2017⟩,⟨(R u49 Z2682 49),(R Z7249 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3707,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,(R (R Z5093 u22 22) u78 78),Z1362,Z1362⟩,⟨Z2177,(R Z6478 u88 88),Z2177,Z2177⟩,⟨Z2829,(R Z7503 u88 88),Z2829,Z2829⟩⟩,⟨⟨Z922,Z3882,Z922,Z922⟩,⟨(R u32 Z1579 32),(R Z5189 u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2315 109),(R Z6726 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2982,(R Z7676 u88 88),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3028 107),Z7721,(R u65 Z28 65)⟩,⟨Z971,Z4120,Z971,Z971⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5303 u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u45 Z2336 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,(R u128 Z3241 128),Z283,Z283⟩,⟨Z1139,(R Z4759 u78 78),Z1139,Z1139⟩,⟨Z1890,(R Z5818 u112 112),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z7016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z3547,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z4986 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2051,Z6226,Z2051,Z2051⟩,⟨(R Z2757 u22 22),Z7405,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u16 Z682 16),Z3767,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1420 32),(R Z5118 u78 78),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u43 Z2225 43),(R Z6550 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2856,Z7554,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3075 u64 64),(R Z7745 u92 92),(R u65 Z69 65)⟩,⟨Z994,(R (R Z4172 u78 78) u112 112),Z994,Z994⟩,⟨Z1754,(R Z5403 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R (R Z6827 u68 68) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3318,Z328,Z328⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨Z1965,(R Z5867 u112 112),Z1965,Z1965⟩,⟨Z2649,Z7152,Z2649,Z2649⟩⟩,⟨⟨Z480,Z3604,Z480,Z480⟩,⟨Z1319,(R (R Z5058 u22 22) u78 78),Z1319,Z1319⟩,⟨Z2067,Z6334,Z2067,Z2067⟩,⟨Z2779,(R Z7429 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z779 16),Z3820,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1499 93),(R Z5157 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,⟨(R u128 Z2883 128),(R Z7640 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨Z158,(R u109 Z3137 109),Z7771,Z158⟩,⟨Z1011,Z4416,Z1011,Z1011⟩,⟨(R u43 Z1789 43),(R Z5495 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6893,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z347,Z3384,Z347,Z347⟩,⟨Z1191,(R Z4904 u78 78),Z1191,Z1191⟩,⟨Z1988,(R Z6010 u68 68),Z1988,Z1988⟩,⟨Z2670,(R Z7229 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z512,Z3653,Z512,Z512⟩,⟨Z1350,(R Z5079 u78 78),Z1350,Z1350⟩,⟨(R Z2100 u112 112),(R Z6402 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2810,Z7456,Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3862,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1532 32),(R Z5175 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2294 u112 112),Z6682,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z2959,(R Z7660 u88 88),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u128 Z3185 128),Z7837,(R u65 Z226 65)⟩,⟨Z1071,(R Z4676 u112 112),Z1071,Z1071⟩,⟨Z1858,(R Z5638 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3506,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u32 Z1219 32),(R Z4932 u112 112),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z6142,Z2022,Z2022⟩,⟨(R u113 Z2712 113),(R Z7253 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3713,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1382,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1382,Z1382⟩,⟨Z2197,(R Z6496 u92 92),Z2197,Z2197⟩,⟨Z2833,(R Z7507 u88 88),Z2833,Z2833⟩⟩,⟨⟨Z927,Z3886,Z927,Z927⟩,⟨Z1589,(R Z5208 u22 22),Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R Z6739 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2986,(R Z7682 u88 88),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2991,(R Z7692 u92 92),(R u1 Z8 1)⟩,⟨Z941,(R Z4031 u112 112),Z941,Z941⟩,⟨(R u93 Z1611 93),(R Z5230 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2325 109),(R Z6753 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z237 65),(R u128 Z3200 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1082 93),(R Z4733 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,(R Z5682 u112 112),Z1869,Z1869⟩,⟨Z2574,(R Z6974 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z369,Z3521,Z369,Z369⟩,⟨Z1257,(R Z4947 u112 112),Z1257,Z1257⟩,⟨Z2034,Z6178,Z2034,Z2034⟩,⟨(R u113 Z2720 113),Z7276,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3722,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1399,(R Z5102 u78 78),Z1399,Z1399⟩,⟨Z2202,Z6514,Z2202,Z2202⟩,⟨Z2838,(R Z7523 u92 92),Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3041 107),Z7728,(R u1 Z36 1)⟩,⟨Z982,(R Z4128 u78 78),Z982,Z982⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (R Z5322 u22 22) u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u109 Z2363 109),(R (R Z6808 u68 68) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3263,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),(R Z4765 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1930 109),(R Z5829 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z7109 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3559,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1308,(R Z5024 u112 112),Z1308,Z1308⟩,⟨Z2056,Z6306,Z2056,Z2056⟩,⟨Z2768,(R Z7413 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z724,Z3793,Z724,Z724⟩,⟨(R u32 Z1425 32),(R Z5123 u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2230 107),(R Z6564 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2865 u64 64),(R Z7590 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3089 128),(R Z7752 u92 92),(R u1 Z89 1)⟩,⟨Z999,(R Z4233 u112 112),Z999,Z999⟩,⟨Z1771,Z5413,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (R Z6843 u68 68) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3328,Z333,Z333⟩,⟨Z1161,Z4876,Z1161,Z1161⟩,⟨Z1975,(R Z5974 u68 68),Z1975,Z1975⟩,⟨Z2659,Z7193,Z2659,Z2659⟩⟩,⟨⟨Z495,Z3617,Z495,Z495⟩,⟨Z1324,(R Z5065 u78 78),Z1324,Z1324⟩,⟨Z2079,(R Z6354 u88 88),Z2079,Z2079⟩,⟨Z2784,Z7435,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z784 16),Z3828,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1507 93),(R Z5162 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2247 43),Z6630,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2921 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z163,(R u109 (R u93 Z3147 93) 109),Z7782,Z163⟩,⟨(R (R Z1038 u68 68) u88 88),Z4592,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u107 Z1818 107),(R Z5516 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z6915,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z352,Z3460,Z352,Z352⟩,⟨(R Z1196 u88 88),(R Z4909 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1993,(R Z6054 u88 88),Z1993,Z1993⟩,⟨Z2675,(R Z7236 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u107 Z545 107),Z3672,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1355 u92 92),(R Z5084 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6458 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,Z7475,Z2819,Z2819⟩⟩,⟨⟨(R Z904 u22 22),Z3873,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1552 93),(R Z5181 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2307 45),(R Z6714 u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2968,(R Z7667 u88 88),Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2996,Z7699,(R u65 Z19 65)⟩,⟨Z958,Z4068,Z958,Z958⟩,⟨Z1615,Z5277,Z1615,Z1615⟩,⟨Z2329,(R Z6779 u68 68),Z2329,Z2329⟩⟩,⟨⟨(R Z268 u22 22),(R Z3232 u64 64),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1126,Z4748,Z1126,Z1126⟩,⟨Z1880,(R Z5791 u112 112),Z1880,Z1880⟩,⟨(R u49 Z2586 49),(R Z6980 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3536,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R Z4958 u22 22),Z1278,Z1278⟩,⟨Z2043,Z6198,Z2043,Z2043⟩,⟨Z2734,Z7285,Z2734,Z2734⟩⟩,⟨⟨Z618,Z3759,Z618,Z618⟩,⟨(R Z1409 u92 92),(R Z5108 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2206,Z6528,Z2206,Z2206⟩,⟨Z2843,(R Z7528 u92 92),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3047,(R Z7735 u92 92),(R u1 Z41 1)⟩,⟨(R Z986 u81 81),(R Z4160 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5358 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6820 u68 68) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,(R u128 Z3301 128),Z300,Z300⟩,⟨Z1148,Z4781,Z1148,Z1148⟩,⟨Z1943,(R Z5844 u112 112),Z1943,Z1943⟩,⟨Z2634,(R Z7128 u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z446 65),Z3572,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1312,(R Z5042 u112 112),Z1312,Z1312⟩,⟨Z2060,Z6314,Z2060,Z2060⟩,⟨Z2772,Z7420,Z2772,Z2772⟩⟩,⟨⟨Z767,Z3800,Z767,Z767⟩,⟨(R u32 Z1431 32),(R Z5129 u78 78),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2235 107),Z6582,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2869,Z7599,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3105,(R Z7757 u92 92),(R u65 Z125 65)⟩,⟨Z1003,(R (R Z4352 u22 22) u112 112),Z1003,Z1003⟩,⟨Z1776,(R (R Z5449 u22 22) u112 112),Z1776,Z1776⟩,⟨(R u113 Z2509 113),(R Z6849 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z3359,Z340,Z340⟩,⟨Z1173,Z4885,Z1173,Z1173⟩,⟨Z1981,(R Z5986 u68 68),Z1981,Z1981⟩,⟨Z2663,(R Z7205 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z505,Z3632,Z505,Z505⟩,⟨Z1330,(R Z5069 u78 78),Z1330,Z1330⟩,⟨Z2087,Z6370,Z2087,Z2087⟩,⟨Z2795,(R Z7444 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z790 16),Z3845,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1514 93),(R Z5166 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u43 Z2252 43),Z6646,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2934 113),(R (R Z7650 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z167,Z3165,Z7789,Z167⟩,⟨Z1042,Z4616,Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z5577 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z6936 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3493,Z356,Z356⟩,⟨(R u32 Z1206 32),(R Z4915 u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2003,Z6094,Z2003,Z2003⟩,⟨Z2679,Z7244,Z2679,Z2679⟩⟩,⟨⟨(R u107 Z554 107),Z3684,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1359 u92 92),(R (R Z5088 u22 22) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2173,(R Z6472 u88 88),Z2173,Z2173⟩,⟨Z2823,Z7481,Z2823,Z2823⟩⟩,⟨⟨(R Z908 u22 22),Z3878,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1572,(R (R Z5185 u78 78) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z6723 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2976,(R Z7673 u88 88),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3005 43),Z7716,(R u65 Z24 65)⟩,⟨Z968,(R Z4104 u112 112),Z968,Z968⟩,⟨(R Z1623 u96 96),(R Z5298 u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 Z2333 45),(R Z6784 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z273 u22 22),Z3237,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1130,(R Z4754 u78 78),Z1130,Z1130⟩,⟨(R Z1887 u68 68),(R Z5802 u112 112),(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨(R u113 Z2602 113),(R Z6996 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3543,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1284,Z4967,Z1284,Z1284⟩,⟨Z2048,Z6214,Z2048,Z2048⟩,⟨Z2746,Z7400,Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3763,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1417,(R Z5113 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2222 43),(R Z6540 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2850,Z7534,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3072,(R Z7739 u92 92),(R u65 Z66 65)⟩,⟨Z991,(R Z4168 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5392 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6824 u68 68) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z320,(R u128 (R (R Z3315 u96 96) u112 112) 128),Z320,Z320⟩,⟨Z1152,Z4797,Z1152,Z1152⟩,⟨Z1959,(R Z5856 u112 112),Z1959,Z1959⟩,⟨Z2646,(R Z7134 u92 92),Z2646,Z2646⟩⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨Z1316,(R Z5049 u112 112),Z1316,Z1316⟩,⟨Z2064,Z6328,Z2064,Z2064⟩,⟨Z2776,(R Z7425 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z775 u80 80),Z3814,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2239 107),Z6602,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z2877 128),(R Z7637 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u45 Z3117 45),(R Z7763 u92 92),(R u65 Z130 65)⟩,⟨Z1007,Z4392,Z1007,Z1007⟩,⟨Z1781,(R Z5485 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6861 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z344,Z3378,Z344,Z344⟩,⟨Z1188,(R Z4896 u112 112),Z1188,Z1188⟩,⟨Z1985,(R Z5998 u68 68),Z1985,Z1985⟩,⟨Z2667,Z7225,Z2667,Z2667⟩⟩,⟨⟨Z509,Z3639,Z509,Z509⟩,⟨Z1341,(R (R Z5073 u22 22) u78 78),Z1341,Z1341⟩,⟨(R Z2096 u112 112),Z6386,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2805,(R Z7450 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z3859,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u93 Z1518 93),(R Z5172 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2276 107),Z6666,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2949,(R Z7655 u88 88),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3181 u64 64),Z7819,(R u1 Z206 1)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4644,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1850,(R Z5620 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6944,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3500,Z360,Z360⟩,⟨(R u32 Z1210 32),(R Z4919 u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R Z6130 u92 92),Z2018,Z2018⟩,⟨(R u49 Z2688 49),(R Z7250 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,Z3708,Z559,Z559⟩,⟨Z1365,(R (R Z5094 u22 22) u78 78),Z1365,Z1365⟩,⟨Z2178,(R Z6482 u88 88),Z2178,Z2178⟩,⟨Z2830,(R Z7504 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z923,Z3883,Z923,Z923⟩,⟨(R u32 Z1580 32),(R Z5191 u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2316 109),(R Z6729 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,(R Z7678 u88 88),Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u107 Z3031 107),Z7723,(R u65 Z30 65)⟩,⟨Z972,(R Z4121 u78 78),Z972,Z972⟩,⟨(R u32 Z1630 32),(R Z5304 u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u45 Z2337 45),(R (R Z6796 u68 68) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z285,(R u128 Z3242 128),Z285,Z285⟩,⟨Z1140,(R Z4760 u78 78),Z1140,Z1140⟩,⟨(R u45 Z1892 45),Z5819,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),Z7022,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z3551,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),Z4988,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,Z6294,Z2052,Z2052⟩,⟨(R Z2759 u22 22),Z7406,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u16 Z683 16),Z3769,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1421,(R Z5119 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2226 107),(R Z6552 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2859,(R Z7569 u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3077 u64 64),(R Z7746 u92 92),(R u65 Z70 65)⟩,⟨Z995,(R Z4176 u78 78),Z995,Z995⟩,⟨Z1755,Z5404,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R (R Z6829 u68 68) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z329,Z3321,Z329,Z329⟩,⟨Z1156,(R Z4821 u112 112),Z1156,Z1156⟩,⟨Z1967,(R Z5907 u88 88),Z1967,Z1967⟩,⟨Z2650,Z7158,Z2650,Z2650⟩⟩,⟨⟨Z483,Z3613,Z483,Z483⟩,⟨Z1320,(R Z5059 u78 78),Z1320,Z1320⟩,⟨Z2068,Z6338,Z2068,Z2068⟩,⟨Z2780,(R Z7430 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z3823,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1503 93),(R Z5158 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2243 43),Z6614,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2889 u88 88),(R Z7641 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨Z159,(R u109 Z3139 109),Z7772,Z159⟩,⟨Z1014,(R Z4452 u112 112),Z1014,Z1014⟩,⟨(R u43 Z1801 43),(R Z5496 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),Z6895,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z348,Z3388,Z348,Z348⟩,⟨Z1192,(R Z4905 u78 78),Z1192,Z1192⟩,⟨Z1989,(R Z6014 u68 68),Z1989,Z1989⟩,⟨Z2671,(R Z7232 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u43 Z522 43),Z3654,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1351,(R Z5080 u78 78),Z1351,Z1351⟩,⟨Z2102,(R Z6410 u92 92),Z2102,Z2102⟩,⟨Z2815,Z7458,Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3863,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1535 32),(R Z5176 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2298 45),Z6690,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2960,(R Z7661 u88 88),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u128 Z3186 128),Z7840,(R u65 Z227 65)⟩,⟨Z1072,(R Z4700 u112 112),Z1072,Z1072⟩,⟨Z1862,(R Z5643 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6957,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z3510,Z365,Z365⟩,⟨Z1220,Z4935,Z1220,Z1220⟩,⟨Z2025,Z6148,Z2025,Z2025⟩,⟨(R u113 Z2713 113),(R Z7255 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z579,Z3715,Z579,Z579⟩,⟨Z1383,(R (R Z5098 u22 22) u78 78),Z1383,Z1383⟩,⟨Z2198,Z6498,Z2198,Z2198⟩,⟨Z2834,(R Z7509 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z932 u81 81),Z3976,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1590,(R Z5210 u22 22),Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R Z6740 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2987,(R Z7683 u88 88),Z2987,Z2987⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33624 ok33624)
