import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s34868 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220447) (lf 16245755795536) (lf 3589)) (node (lf 18979) (lf 8876926486720528) (lf 18979) (lf 18979)) (node (lf 60661447) (lf 16522768597032) (lf 60661447) (lf 60661447)) (node (lf 120515) (lf 14525353983012) (lf 120515) (lf 120515))) (node (node (lf 27017941639) (lf 221527) (lf 12116923801638) (lf 27017941639)) (node (lf 50160271) (lf 8880637338491920) (lf 50160271) (lf 50160271)) (node (lf 14918915599) (lf 8881879926227002) (lf 14918915599) (lf 14918915599)) (node (lf 62773995) (lf 29980392508) (lf 62773995) (lf 62773995))) (node (node (lf 28089589385) (lf 13421544225816) (lf 16241447172144) (lf 28089589385)) (node (lf 8470160935) (lf 8458288505067544) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 17344184250440) (lf 124627) (lf 124627)) (node (lf 32409244337) (lf 12112897269768) (lf 32409244337) (lf 32409244337))) (node (node (lf 24870464137) (lf 14182435036224) (lf 24870464137) (lf 24870464137)) (node (lf 17062723131) (lf 14040011151390) (lf 17062723131) (lf 17062723131)) (node (lf 114397) (lf 15347295998984) (lf 114397) (lf 114397)) (node (lf 34023009005) (lf 6204151675507732) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 83595) (lf 201009) (lf 6204153822991396) (lf 83595)) (node (lf 10351222038742022) (lf 14175560028176) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5912387943877871624) (lf 7894517940256822) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62247653) (lf 15349988228134) (lf 62247653) (lf 62247653))) (node (node (lf 44906123) (lf 202089) (lf 16240104994854) (lf 44906123)) (node (lf 16380783056014) (lf 17336668583952) (lf 16380783056014) (lf 16380783056014)) (node (lf 13040393805) (lf 7262025213843520) (lf 13040393805) (lf 13040393805)) (node (lf 34020383467) (lf 16246167885892) (lf 34020383467) (lf 34020383467))) (node (node (lf 47000211) (lf 13426109218846) (lf 16242520913976) (lf 47000211)) (node (lf 33201942183) (lf 8881875362824216) (lf 33201942183) (lf 33201942183)) (node (lf 48729) (lf 8881882342146124) (lf 48729) (lf 48729)) (node (lf 65923827) (lf 14311925774344) (lf 65923827) (lf 65923827))) (node (node (lf 79499) (lf 17344202864712) (lf 79499) (lf 79499)) (node (lf 50165431) (lf 17338547105822) (lf 50165431) (lf 50165431)) (node (lf 25475661) (lf 14522663851022) (lf 25475661) (lf 25475661)) (node (lf 33354353) (lf 13491071125540) (lf 33354353) (lf 33354353)))) (node (node (node (lf 84613) (lf 198981) (lf 8597103459721252) (lf 84613)) (node (lf 7663276581) (lf 8457050480735248) (lf 7663276581) (lf 7663276581)) (node (lf 8177645701663880) (lf 15417623494710) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62771943) (lf 16246161070122) (lf 62771943) (lf 62771943))) (node (node (lf 21378702987) (lf 207221) (lf 6697697913892906) (lf 21378702987)) (node (lf 63267473) (lf 15413589069848) (lf 63267473) (lf 63267473)) (node (lf 13040390673) (lf 8881056097806400) (lf 13040390673) (lf 13040390673)) (node (lf 12886153900119142) (lf 12116138418184) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 40184453) (lf 27700010024) (lf 16244131530812) (lf 40184453)) (node (lf 16257413657) (lf 16513910198302) (lf 16257413657) (lf 16257413657)) (node (lf 126687) (lf 16520354783310) (lf 126687) (lf 126687)) (node (lf 66448101) (lf 6202639041701902) (lf 66448101) (lf 66448101))) (node (node (lf 10069198377858062) (lf 15421668114516) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25954185905) (lf 14044563013672) (lf 25954185905) (lf 25954185905)) (node (lf 49759) (lf 15348104454164) (lf 49759) (lf 49759)) (node (lf 13519336232763456) (lf 14316510158890) (lf 13519336232763456) (lf 13519336232763456)))) (node (node (node (lf 52240007) (lf 210255) (lf 7331428127767588) (lf 52240007)) (node (lf 16015915) (lf 7895062595801104) (lf 16015915) (lf 16015915)) (node (lf 11688645605233732) (lf 7895068232945722) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 6489413298765219880) (lf 16246162642992) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 74257) (lf 13420736819216) (lf 8317003675764778) (lf 74257)) (node (lf 47008405) (lf 7050088977301528) (lf 47008405) (lf 47008405)) (node (lf 32401365705) (lf 14045648296008) (lf 32401365705) (lf 32401365705)) (node (lf 29679209) (lf 8174062599686152) (lf 29679209) (lf 29679209))) (node (node (lf 48053911) (lf 13770116599866) (lf 8601235755161704) (lf 48053911)) (node (lf 33738815147) (lf 12803062133790) (lf 33738815147) (lf 33738815147)) (node (lf 31765017) (lf 16522770702432) (lf 31765017) (lf 31765017)) (node (lf 6777679273082794040) (lf 6908250634084366) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 25946308249) (lf 33865660536) (lf 25946308249) (lf 25946308249)) (node (lf 5840189336398889988) (lf 14183613110312) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 52837) (lf 31197053032) (lf 52837) (lf 52837)) (node (lf 215313) (lf 24738035768) (lf 215313) (lf 215313))))) (node (node (node (node (lf 34323) (lf 204069) (lf 16798732839016) (lf 34323)) (node (lf 84643) (lf 6766276462525456) (lf 84643) (lf 84643)) (node (lf 10890808901) (lf 32243769384) (lf 10890808901) (lf 10890808901)) (node (lf 100003) (lf 15972892200996) (lf 100003) (lf 100003))) (node (node (lf 7047339141565572) (lf 221531) (lf 8174891259944998) (lf 7047339141565572)) (node (lf 44912271) (lf 14587887921168) (lf 44912271) (lf 44912271)) (node (lf 6020685853485732878) (lf 16517672001594) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65920747) (lf 31197024316) (lf 65920747) (lf 65920747))) (node (node (lf 54862473) (lf 14044985595928) (lf 7331842055243824) (lf 54862473)) (node (lf 5588619561984085014) (lf 7473263518194712) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15725791765) (lf 7895482965728332) (lf 15725791765) (lf 15725791765)) (node (lf 32408707761) (lf 8315624722817032) (lf 32408707761) (lf 32408707761))) (node (node (lf 29173826201) (lf 16518487007296) (lf 29173826201) (lf 29173826201)) (node (lf 8471211551) (lf 8458426749328414) (lf 8471211551) (lf 8471211551)) (node (lf 113307) (lf 15349175054344) (lf 113307) (lf 113307)) (node (lf 34022746332) (lf 8315626333429780) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 6836920372497540) (lf 199987) (lf 6907841270010916) (lf 6836920372497540)) (node (lf 31052353159) (lf 19358830608) (lf 31052353159) (lf 31052353159)) (node (lf 31325523593) (lf 8458017653690422) (lf 31325523593) (lf 31325523593)) (node (lf 64346853) (lf 14523744937002) (lf 64346853) (lf 64346853))) (node (node (lf 74373) (lf 200045) (lf 8319477040074790) (lf 74373)) (node (lf 17064489) (lf 7258858749180952) (lf 17064489) (lf 17064489)) (node (lf 15187877449) (lf 14044574554176) (lf 15187877449) (lf 15187877449)) (node (lf 32408718029) (lf 16799283079276) (lf 32408718029) (lf 32408718029))) (node (node (lf 11415071251) (lf 14594742986782) (lf 8316593237949496) (lf 11415071251)) (node (lf 8668024526163094) (lf 16513108598808) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 60999) (lf 16520087920716) (lf 60999) (lf 60999)) (node (lf 65922739) (lf 16785836374024) (lf 65922739) (lf 65922739))) (node (node (lf 49102491) (lf 16520106008652) (lf 49102491) (lf 49102491)) (node (lf 98881) (lf 13218583964712) (lf 98881) (lf 98881)) (node (lf 32815693) (lf 14524542906382) (lf 32815693) (lf 32815693)) (node (lf 33350209) (lf 16377289169956) (lf 33350209) (lf 33350209)))) (node (node (node (lf 51726981) (lf 206149) (lf 6908803342692388) (lf 51726981)) (node (lf 14107824677) (lf 7050087903559696) (lf 14107824677) (lf 14107824677)) (node (lf 28089931) (lf 17341768331318) (lf 28089931) (lf 28089931)) (node (lf 64872167) (lf 16795916888106) (lf 64872167) (lf 64872167))) (node (node (lf 38084231) (lf 214393) (lf 13079533877290) (lf 38084231)) (node (lf 10774259140674578) (lf 20434145304) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6056785156821784592) (lf 8881880731533376) (lf 6056785156821784592) (lf 6056785156821784592)) (node (lf 32409245391) (lf 15964429144072) (lf 32409245391) (lf 32409245391))) (node (node (lf 109205) (lf 32263430184) (lf 16245742149692) (lf 109205)) (node (lf 25952611993) (lf 6556821374921758) (lf 25952611993) (lf 25952611993)) (node (lf 126615) (lf 27681943630) (lf 126615) (lf 126615)) (node (lf 31780407) (lf 13078212672526) (lf 31780407) (lf 31780407))) (node (node (lf 25677872791) (lf 28496952404) (lf 25677872791) (lf 25677872791)) (node (lf 13288408703136) (lf 16518473613352) (lf 13288408703136) (lf 13288408703136)) (node (lf 115423) (lf 29973626916) (lf 115423) (lf 115423)) (node (lf 203659) (lf 12668048011312) (lf 203659) (lf 203659)))) (node (node (node (lf 70153) (lf 221519) (lf 8176265381054500) (lf 70153)) (node (lf 28604971) (lf 13763255767056) (lf 28604971) (lf 28604971)) (node (lf 62233291) (lf 13768892911674) (lf 62233291) (lf 62233291)) (node (lf 6489413298764681256) (lf 16797529073712) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 10884489737) (lf 13216054804496) (lf 8600952555753514) (lf 10884489737)) (node (lf 64320165) (lf 7894513913724952) (lf 64320165) (lf 64320165)) (node (lf 32405562057) (lf 14183087250504) (lf 32405562057) (lf 32405562057)) (node (lf 29679153) (lf 11425702497288) (lf 29679153) (lf 29679153))) (node (node (lf 3361483273) (lf 14594750326842) (lf 3361483273) (lf 3361483273)) (node (lf 17205419664554) (lf 7472302250819614) (lf 17205419664554) (lf 17205419664554)) (node (lf 59093705) (lf 30097862752) (lf 59093705) (lf 59093705)) (node (lf 66451187) (lf 8316175283941390) (lf 66451187) (lf 66451187))) (node (node (lf 30249665183) (lf 33865661564) (lf 30249665183) (lf 30249665183)) (node (lf 28641168005) (lf 17344721098792) (lf 28641168005) (lf 28641168005)) (node (lf 58987) (lf 32807665780) (lf 58987) (lf 58987)) (node (lf 205077) (lf 16792290388024) (lf 205077) (lf 205077))))) (node (node (node (node (lf 75397) (lf 200999) (lf 6485353923890212) (lf 75397)) (node (lf 84517) (lf 8455126335372304) (lf 84517) (lf 84517)) (node (lf 14114132549) (lf 33091624) (lf 14114132549) (lf 14114132549)) (node (lf 30724709) (lf 16385209064484) (lf 30724709) (lf 30724709))) (node (node (lf 13764334260868) (lf 215393) (lf 12666679619622) (lf 13764334260868)) (node (lf 62740111) (lf 15412521648144) (lf 62740111) (lf 62740111)) (node (lf 32132931215) (lf 7191381591232576) (lf 32132931215) (lf 32132931215)) (node (lf 61707947) (lf 31733897276) (lf 61707947) (lf 61707947))) (node (node (lf 23798817417) (lf 16518886776856) (lf 8601228238968880) (lf 23798817417)) (node (lf 25684176535) (lf 14176646372376) (lf 25684176535) (lf 25684176535)) (node (lf 6128982939130169364) (lf 14183625694284) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8495820645179568) (lf 12662653087752) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 7612490269928596) (lf 17343530989632) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 11197297584796726) (lf 14589768542238) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 108235) (lf 15349980363784) (lf 108235) (lf 108235)) (node (lf 33355375) (lf 15962810120212) (lf 33355375) (lf 33355375)))) (node (node (node (lf 18092549) (lf 214327) (lf 6486041118662692) (lf 18092549)) (node (lf 5513169417) (lf 6767925729979408) (lf 5513169417) (lf 5513169417)) (node (lf 31329723081) (lf 14043233949750) (lf 31329723081) (lf 31329723081)) (node (lf 64342693) (lf 29975148586) (lf 64342693) (lf 64342693))) (node (node (lf 27418236036) (lf 205711) (lf 6908254392180778) (lf 27418236036)) (node (lf 29655601) (lf 10878111464472) (lf 29655601) (lf 29655601)) (node (lf 15187877393) (lf 7895481355115584) (lf 15187877393) (lf 15187877393)) (node (lf 17349582640356) (lf 6202225919532040) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 18977855382532) (lf 26213937182) (lf 8601229312710712) (lf 18977855382532)) (node (lf 8739122729) (lf 12528165343262) (lf 8739122729) (lf 8739122729)) (node (lf 114393) (lf 8458845508642894) (lf 114393) (lf 114393)) (node (lf 13097123769017444) (lf 8316999112361992) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 79509) (lf 27431599180) (lf 79509) (lf 79509)) (node (lf 8740696625) (lf 24459111464) (lf 8740696625) (lf 8740696625)) (node (lf 115421) (lf 15349981936654) (lf 115421) (lf 115421)) (node (lf 32830017) (lf 15965240741926) (lf 32830017) (lf 32830017)))) (node (node (node (lf 10231303) (lf 214345) (lf 8386546981433380) (lf 10231303)) (node (lf 14105727497) (lf 7894512839983120) (lf 14105727497) (lf 14105727497)) (node (lf 54367883) (lf 7261199774810170) (lf 54367883) (lf 54367883)) (node (lf 60657319) (lf 29976721456) (lf 60657319) (lf 60657319))) (node (node (lf 41754251) (lf 201607) (lf 16240641865770) (lf 41754251)) (node (lf 63794867) (lf 12527378918424) (lf 63794867) (lf 63794867)) (node (lf 28105874065) (lf 16518477307968) (lf 28105874065) (lf 28105874065)) (node (lf 63299279) (lf 5851894024521736) (lf 63299279) (lf 63299279))) (node (node (lf 14433815) (lf 51182632) (lf 16798721298492) (lf 14433815)) (node (lf 8471737907) (lf 8456777481874462) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 8881883415887956) (lf 23374409) (lf 23374409)) (node (lf 33215335606) (lf 16789064443918) (lf 33215335606) (lf 33215335606))) (node (node (lf 7824008820896910) (lf 17347424090208) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25952346272) (lf 14045636759592) (lf 25952346272) (lf 25952346272)) (node (lf 25475665) (lf 28366159920) (lf 25475665) (lf 25475665)) (node (lf 198921) (lf 14317315465264) (lf 198921) (lf 198921)))) (node (node (node (lf 9804456457) (lf 212309) (lf 8319476771639332) (lf 9804456457)) (node (lf 28604965) (lf 8458287431325712) (lf 28604965) (lf 28604965)) (node (lf 58038981) (lf 8458430507424826) (lf 58038981) (lf 58038981)) (node (lf 32273452260) (lf 28368205880) (lf 32273452260) (lf 32273452260))) (node (node (lf 9575653213215752) (lf 14178127485968) (lf 7331017421516848) (lf 9575653213215752)) (node (lf 32797451428) (lf 13214573690904) (lf 32797451428) (lf 32797451428)) (node (lf 7895689420968080) (lf 14595405686856) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 29678161) (lf 6204150064894984) (lf 29678161) (lf 29678161))) (node (node (lf 9857679021583380) (lf 25007288378) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17070651) (lf 8879677144858654) (lf 17070651) (lf 17070651)) (node (lf 48733) (lf 17349553485936) (lf 48733) (lf 48733)) (node (lf 65918651) (lf 16236883769358) (lf 65918651) (lf 65918651))) (node (node (lf 50676369) (lf 6765864145661968) (lf 50676369) (lf 50676369)) (node (lf 8036082504795268) (lf 16520352668712) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124645) (lf 14523474927652) (lf 124645) (lf 124645)) (node (lf 214297) (lf 31180509244) (lf 214297) (lf 214297))))) (node (node (node (node (lf 75399) (lf 208167) (lf 7329778860313636) (lf 75399)) (node (lf 10347921624810502) (lf 12801165250576) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 14114132489) (lf 8457055581008950) (lf 14114132489) (lf 14114132489)) (node (lf 28625445) (lf 15348109172774) (lf 28625445) (lf 28625445))) (node (node (lf 87691) (lf 202083) (lf 13078997006374) (lf 87691)) (node (lf 62750351) (lf 8882973800718352) (lf 62750351) (lf 62750351)) (node (lf 8389164252630158) (lf 8458018995867712) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32825965) (lf 15352410447934) (lf 32825965) (lf 32825965))) (node (node (lf 7330465535302792) (lf 21917400088) (lf 13081412925496) (lf 7330465535302792)) (node (lf 25683650215) (lf 8881050729097240) (lf 25683650215) (lf 25683650215)) (node (lf 8600134121530564) (lf 8881057708419148) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 124531) (lf 8175436989231112) (lf 124531) (lf 124531))) (node (node (lf 79387) (lf 14183106911304) (lf 79387) (lf 79387)) (node (lf 25954186911) (lf 15414402269214) (lf 25954186911) (lf 25954186911)) (node (lf 104091) (lf 16246152157192) (lf 104091) (lf 104091)) (node (lf 33356409) (lf 12116681580580) (lf 33356409) (lf 33356409)))) (node (node (node (lf 70277) (lf 209815) (lf 7330466055086116) (lf 70277)) (node (lf 14105727527) (lf 12526305176592) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663940) (lf 8458842287417398) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29151847) (lf 14527771484202) (lf 29151847) (lf 29151847))) (node (node (lf 4165213703) (lf 199029) (lf 8597104265027626) (lf 4165213703)) (node (lf 15183667729) (lf 13764315336728) (lf 15183667729) (lf 15183667729)) (node (lf 15192072781) (lf 14182015081536) (lf 15192072781) (lf 15192072781)) (node (lf 17349582637260) (lf 10188751906824) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 55913107) (lf 26886311976) (lf 16243326221372) (lf 55913107)) (node (lf 16255315497) (lf 14039999598622) (lf 16255315497) (lf 16255315497)) (node (lf 108231) (lf 8459670142369870) (lf 108231) (lf 108231)) (node (lf 34021435093) (lf 8599298724896776) (lf 34021435093) (lf 34021435093))) (node (node (lf 29569922196) (lf 27700031566) (lf 29569922196) (lf 29569922196)) (node (lf 17070649) (lf 15418152481832) (lf 17070649) (lf 17070649)) (node (lf 66435789) (lf 16247764342798) (lf 66435789) (lf 66435789)) (node (lf 31777377) (lf 12667242704938) (lf 31777377) (lf 31777377)))) (node (node (node (lf 43848327) (lf 212301) (lf 15964957603876) (lf 43848327)) (node (lf 49108619) (lf 13213499949072) (lf 49108619) (lf 49108619)) (node (lf 5984586550283113540) (lf 8879680902955066) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16270021161) (lf 14527773057072) (lf 16270021161) (lf 16270021161))) (node (node (lf 27824823943) (lf 213375) (lf 8316591358901290) (lf 27824823943)) (node (lf 8527424342803602) (lf 8457051554477080) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32405562063) (lf 7262026287585352) (lf 32405562063) (lf 32405562063)) (node (lf 123505) (lf 11288263542792) (lf 123505) (lf 123505))) (node (node (lf 48050839) (lf 16518894641206) (lf 8319480261300286) (lf 48050839)) (node (lf 8202774059) (lf 7049677465744414) (lf 8202774059) (lf 8202774059)) (node (lf 31769177) (lf 16521161662548) (lf 31769177) (lf 31769177)) (node (lf 31779385) (lf 11426507803662) (lf 31779385) (lf 31779385))) (node (node (lf 42286737) (lf 32263434352) (lf 42286737) (lf 42286737)) (node (lf 104131) (lf 16519547359272) (lf 104131) (lf 104131)) (node (lf 7931769028452512) (lf 55394364) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 208137) (lf 23932729394) (lf 208137) (lf 208137)))) (node (node (node (lf 4758336132710927364) (lf 210263) (lf 6274522836128806) (lf 4758336132710927364)) (node (lf 62743211) (lf 7473262444452880) (lf 62743211) (lf 62743211)) (node (lf 106063) (lf 8458842824288314) (lf 106063) (lf 106063)) (node (lf 32273451208) (lf 14527775154232) (lf 32273451208) (lf 32273451208))) (node (node (lf 46473871) (lf 21915299856) (lf 13080339183664) (lf 46473871)) (node (lf 32797444244) (lf 13764327936024) (lf 32797444244) (lf 32797444244)) (node (lf 8459670569193616) (lf 15420039413832) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 32409246441) (lf 7330049980126216) (lf 32409246441) (lf 32409246441))) (node (node (lf 21649239689) (lf 26221280314) (lf 21649239689) (lf 21649239689)) (node (lf 21732014455354) (lf 8880226900676638) (lf 21732014455354) (lf 21732014455354)) (node (lf 42523) (lf 14521856968712) (lf 42523) (lf 42523)) (node (lf 32828013) (lf 21513664532) (lf 32828013) (lf 32828013))) (node (node (lf 30241272465) (lf 7469551592681488) (lf 30241272465) (lf 30241272465)) (node (lf 20746823) (lf 16521157978152) (lf 20746823) (lf 20746823)) (node (lf 124647) (lf 22033496100) (lf 124647) (lf 124647)) (node (lf 213279) (lf 16243339876414) (lf 213279) (lf 213279)))))) (node (node (node (node (node (lf 9733) (lf 198949) (lf 16383194750032) (lf 9733)) (node (lf 20003) (lf 10464720859152) (lf 20003) (lf 20003)) (node (lf 54365831) (lf 30096277544) (lf 54365831) (lf 54365831)) (node (lf 120483) (lf 15349987703844) (lf 120483) (lf 120483))) (node (node (lf 27017941637) (lf 210267) (lf 6697147621204006) (lf 27017941637)) (node (lf 62750385) (lf 14175572630544) (lf 62750385) (lf 62750385)) (node (lf 14918913551) (lf 15418160365626) (lf 14918913551) (lf 14918913551)) (node (lf 65919723) (lf 28371355708) (lf 65919723) (lf 65919723))) (node (node (lf 23798817423) (lf 13425302336536) (lf 16378886649904) (lf 23798817423)) (node (lf 8470154775) (lf 14039205845016) (lf 8470154775) (lf 8470154775)) (node (lf 108179) (lf 26876637256) (lf 108179) (lf 108179)) (node (lf 32409232049) (lf 6697143594672136) (lf 32409232049) (lf 32409232049))) (node (node (lf 29173822101) (lf 14594751899712) (lf 29173822101) (lf 29173822101)) (node (lf 8740695583) (lf 8880501778585630) (lf 8740695583) (lf 8740695583)) (node (lf 113363) (lf 12112903299080) (lf 113363) (lf 113363)) (node (lf 34021432029) (lf 11702191019028) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 99979) (lf 203057) (lf 6485628801799204) (lf 99979)) (node (lf 48057991) (lf 14587878461456) (lf 48057991) (lf 48057991)) (node (lf 31325523653) (lf 8457467897872438) (lf 31325523653) (lf 31325523653)) (node (lf 64344805) (lf 15972892725286) (lf 64344805) (lf 64344805))) (node (node (lf 53302923) (lf 204137) (lf 16377544472614) (lf 53302923)) (node (lf 16380783053966) (lf 10878088920088) (lf 16380783053966) (lf 16380783053966)) (node (lf 15187877453) (lf 7473131447949376) (lf 15187877453) (lf 15187877453)) (node (lf 32408721101) (lf 16385220598864) (lf 32408721101) (lf 32408721101))) (node (node (lf 47003283) (lf 13770109259806) (lf 16379960391736) (lf 47003283)) (node (lf 6697699689188502) (lf 15413596962840) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 45639) (lf 15420576284748) (lf 45639) (lf 45639)) (node (lf 64349875) (lf 15961199507464) (lf 64349875) (lf 64349875))) (node (node (lf 95899) (lf 26886339656) (lf 95899) (lf 95899)) (node (lf 50165407) (lf 21239492638) (lf 50165407) (lf 50165407)) (node (lf 32817757) (lf 15347297571854) (lf 32817757) (lf 32817757)) (node (lf 33354337) (lf 14315704852516) (lf 33354337) (lf 33354337)))) (node (node (node (lf 100997) (lf 200005) (lf 12254094320676) (lf 100997)) (node (lf 6587435529) (lf 12801181512720) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701662856) (lf 16517133557814) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64869095) (lf 16247771682858) (lf 64869095) (lf 64869095))) (node (node (lf 38084235) (lf 203659) (lf 8175441552633898) (lf 38084235)) (node (lf 32397157009) (lf 16513104891928) (lf 32397157009) (lf 32397157009)) (node (lf 15187874321) (lf 14594331945024) (lf 15187874321) (lf 15187874321)) (node (lf 12885191691914318) (lf 21510518792) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 55915157) (lf 28496930856) (lf 16381571008572) (lf 55915157)) (node (lf 16255308313) (lf 21237878814) (lf 16255308313) (lf 16255308313)) (node (lf 114327) (lf 8882982122217550) (lf 114327) (lf 114327)) (node (lf 66448085) (lf 10189557213198) (lf 66448085) (lf 66448085))) (node (node (lf 10069198377856014) (lf 16521179750484) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25954185889) (lf 14182002491432) (lf 25954185889) (lf 25954185889)) (node (lf 48719) (lf 28358768660) (lf 48719) (lf 48719)) (node (lf 197891) (lf 15965777612842) (lf 197891) (lf 197891)))) (node (node (node (lf 43855495) (lf 213327) (lf 8175853064191012) (lf 43855495)) (node (lf 28598827) (lf 8458012553416720) (lf 28598827) (lf 28598827)) (node (lf 11688645606021700) (lf 8458018190561338) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 6489131342348980264) (lf 16247773255728) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6581132809) (lf 13421542128656) (lf 8177090820087850) (lf 6581132809)) (node (lf 64317093) (lf 7190826466705432) (lf 64317093) (lf 64317093)) (node (lf 32405562061) (lf 14045649868872) (lf 32405562061) (lf 32405562061)) (node (lf 15195755089) (lf 8314800089090056) (lf 15195755089) (lf 15195755089))) (node (node (lf 48049799) (lf 14044994508858) (lf 48049799) (lf 48049799)) (node (lf 25145726619) (lf 7050089782607902) (lf 25145726619) (lf 25145726619)) (node (lf 59093717) (lf 8882984538136672) (lf 59093717) (lf 59093717)) (node (lf 128635) (lf 8597100506931214) (lf 128635) (lf 128635))) (node (node (lf 30241275545) (lf 33874049144) (lf 30241275545) (lf 30241275545)) (node (lf 5840189336935760900) (lf 15420568410152) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 54885) (lf 31730778220) (lf 54885) (lf 54885)) (node (lf 216337) (lf 13081438616632) (lf 216337) (lf 216337))))) (node (node (node (node (lf 4650039322884967428) (lf 207141) (lf 16386952846444) (lf 4650039322884967428)) (node (lf 85667) (lf 7047751441333264) (lf 85667) (lf 85667)) (node (lf 14112034373) (lf 17349552955432) (lf 14112034373) (lf 14112034373)) (node (lf 8530729332999330) (lf 16246159497252) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13763258682500) (lf 207763) (lf 8315628749348902) (lf 13763258682500)) (node (lf 62740135) (lf 8881049655355408) (lf 62740135) (lf 62740135)) (node (lf 6020685853485730830) (lf 17342305202234) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62772939) (lf 31703737916) (lf 62772939) (lf 62772939))) (node (node (lf 46482065) (lf 14182424550424) (lf 8387373225773104) (lf 46482065)) (node (lf 25684176563) (lf 8458425944022040) (lf 25684176563) (lf 25684176563)) (node (lf 6128983214411523140) (lf 8458432923343948) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32407659185) (lf 8385993467518984) (lf 32407659185) (lf 32407659185))) (node (node (lf 29173822089) (lf 16518897262656) (lf 29173822089) (lf 29173822089)) (node (lf 17062196791) (lf 14177451678750) (lf 17062196791) (lf 17062196791)) (node (lf 114379) (lf 18275399688) (lf 114379) (lf 114379)) (node (lf 34022742236) (lf 8385995078131732) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 68101) (lf 202035) (lf 7330053738222628) (lf 68101)) (node (lf 15829951136902) (lf 17336668016656) (lf 15829951136902) (lf 15829951136902)) (node (lf 31327621829) (lf 13768356040758) (lf 31327621829) (lf 31327621829)) (node (lf 62245573) (lf 14524550246442) (lf 62245573) (lf 62245573))) (node (node (lf 53813893) (lf 197999) (lf 6486041923969066) (lf 53813893)) (node (lf 12866065) (lf 8455127409114136) (lf 12866065) (lf 12866065)) (node (lf 10892382737) (lf 8880506341988416) (lf 10892382737) (lf 10892382737)) (node (lf 34020383437) (lf 16799286225004) (lf 34020383437) (lf 34020383437))) (node (node (lf 11415071237) (lf 15419376713758) (lf 8317830188539960) (lf 11415071237)) (node (lf 8668436978551958) (lf 17337741799448) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 36375) (lf 17344721121356) (lf 36375) (lf 36375)) (node (lf 8813030826419378) (lf 7331424369671176) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 49100435) (lf 27431596108) (lf 49100435) (lf 49100435)) (node (lf 8740698681) (lf 13768341875752) (lf 8740698681) (lf 8740698681)) (node (lf 59095765) (lf 15349176627214) (lf 59095765) (lf 59095765)) (node (lf 33342017) (lf 16789606033444) (lf 33342017) (lf 33342017)))) (node (node (node (lf 69127) (lf 209221) (lf 7331015810904100) (lf 69127)) (node (lf 14103628297) (lf 7190825392963600) (lf 14103628297) (lf 14103628297)) (node (lf 54368971) (lf 24460718134) (lf 54368971) (lf 54368971)) (node (lf 62770887) (lf 14524551819312) (lf 62770887) (lf 62770887))) (node (node (lf 27821153927) (lf 215971) (lf 13491852310570) (lf 27821153927)) (node (lf 10774259677545490) (lf 6767926803721240) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 28105874121) (lf 15418965672000) (lf 28105874121) (lf 28105874121)) (node (lf 63299307) (lf 16239307053064) (lf 63299307) (lf 63299307))) (node (node (lf 77335) (lf 42790952) (lf 16383181627452) (lf 77335)) (node (lf 50688665) (lf 6767927609027614) (lf 50688665) (lf 50688665)) (node (lf 8670640303869078) (lf 17344990083150) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33353271) (lf 13490529536014) (lf 33353271) (lf 33353271))) (node (node (lf 25677344399) (lf 16522781974624) (lf 25677344399) (lf 25677344399)) (node (lf 25953923248) (lf 25801293864) (lf 25953923248) (lf 25953923248)) (node (lf 114383) (lf 29974151206) (lf 114383) (lf 114383)) (node (lf 205711) (lf 23664293936) (lf 205711) (lf 205711)))) (node (node (node (lf 9802355207) (lf 203089) (lf 8317002870458404) (lf 9802355207)) (node (lf 16015909) (lf 7262018771392528) (lf 16015909) (lf 16015909)) (node (lf 54893253) (lf 8458293068470330) (lf 54893253) (lf 54893253)) (node (lf 32407670473) (lf 28366633010) (lf 32407670473) (lf 32407670473))) (node (node (lf 18698144586760) (lf 13426105548816) (lf 8601227433662506) (lf 18698144586760)) (node (lf 64320149) (lf 8457463871340568) (lf 64320149) (lf 64320149)) (node (lf 30253879953) (lf 14183088823368) (lf 30253879953) (lf 30253879953)) (node (lf 15195742769) (lf 7329775102217224) (lf 15195742769) (lf 15195742769))) (node (node (lf 7656974857) (lf 15418170064954) (lf 7656974857) (lf 7656974857)) (node (lf 17205419664538) (lf 7894514719031326) (lf 17205419664538) (lf 17205419664538)) (node (lf 59093657) (lf 17347406002272) (lf 59093657) (lf 59093657)) (node (lf 66451179) (lf 13488094214158) (lf 66451179) (lf 66451179))) (node (node (lf 42283665) (lf 33874050172) (lf 42283665) (lf 42283665)) (node (lf 30791801541) (lf 27413485608) (lf 30791801541) (lf 30791801541)) (node (lf 6381115388755739682) (lf 15346766466084) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 206101) (lf 25543343164) (lf 206101) (lf 206101))))) (node (node (node (node (lf 83589) (lf 202023) (lf 11429460593700) (lf 83589)) (node (lf 10280713976038404) (lf 10877036149776) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 10890807817) (lf 33855961128) (lf 10890807817) (lf 10890807817)) (node (lf 27576901) (lf 14522670142502) (lf 27576901) (lf 27576901))) (node (node (lf 11279883) (lf 217441) (lf 7331016079339558) (lf 11279883)) (node (lf 50155151) (lf 8881874289082384) (lf 50155151) (lf 50155151)) (node (lf 8389164252632262) (lf 7261750335934528) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8812479994762410) (lf 32002333756) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28093784713) (lf 21917397016) (lf 15966836652082) (lf 28093784713)) (node (lf 33201943223) (lf 7895888303269912) (lf 33201943223) (lf 33201943223)) (node (lf 32940337861) (lf 7895895282591820) (lf 32940337861) (lf 32940337861)) (node (lf 16593399685296) (lf 6697693350490120) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 7612489329617032) (lf 25812597824) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 11197297584796702) (lf 8459663699918878) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 128723) (lf 14527762571272) (lf 128723) (lf 128723)) (node (lf 33353327) (lf 16237689075732) (lf 33353327) (lf 33353327)))) (node (node (node (lf 9710085) (lf 203069) (lf 12116655366180) (lf 9710085)) (node (lf 14103629349) (lf 7893825645210640) (lf 14103629349) (lf 14103629349)) (node (lf 29180138121) (lf 7895480012938294) (lf 29180138121) (lf 29180138121)) (node (lf 60132005) (lf 14525355555882) (lf 60132005) (lf 60132005))) (node (node (lf 73231) (lf 209263) (lf 7330466860392490) (lf 73231)) (node (lf 29647377) (lf 12527360036888) (lf 29647377) (lf 29647377)) (node (lf 13040392777) (lf 8458431312731200) (lf 13040392777) (lf 13040392777)) (node (lf 16524545476812) (lf 9776435043336) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 18977856170500) (lf 17343522076702) (lf 13494536666172) (lf 18977856170500)) (node (lf 8739122713) (lf 12803044298782) (lf 8739122713) (lf 8739122713)) (node (lf 111303) (lf 14596209420366) (lf 111303) (lf 111303)) (node (lf 13096848487663700) (lf 8177086256685064) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 82581) (lf 14596229081166) (lf 82581) (lf 82581)) (node (lf 17071673) (lf 24460684328) (lf 17071673) (lf 17071673)) (node (lf 58043085) (lf 14527764144142) (lf 58043085) (lf 58043085)) (node (lf 32825953) (lf 16240118650918) (lf 32825953) (lf 32825953)))) (node (node (node (lf 18632199) (lf 216393) (lf 13078728570916) (lf 18632199)) (node (lf 14107824649) (lf 8457462797598736) (lf 14107824649) (lf 14107824649)) (node (lf 8247326714725514) (lf 7894518477127738) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8671741968485542) (lf 15349990849584) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824823947) (lf 213919) (lf 16790399776810) (lf 27824823947)) (node (lf 49112723) (lf 6768201681630232) (lf 49112723) (lf 49112723)) (node (lf 30253883081) (lf 17343110508608) (lf 30253883081) (lf 30253883081)) (node (lf 62772943) (lf 5992631513925640) (lf 62772943) (lf 62772943))) (node (node (lf 40185491) (lf 13426115510326) (lf 16386939738172) (lf 40185491)) (node (lf 8471737899) (lf 8878989950086174) (lf 8471737899) (lf 8471737899)) (node (lf 31765077) (lf 15421650026580) (lf 31765077) (lf 31765077)) (node (lf 31780469) (lf 5992632319232014) (lf 31780469) (lf 31780469))) (node (node (lf 7824008820894862) (lf 30115953760) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 35395) (lf 14183076237352) (lf 35395) (lf 35395)) (node (lf 12391577405141072) (lf 29976772656) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 200969) (lf 15966582919216) (lf 200969) (lf 200969)))) (node (node (node (lf 9808650761) (lf 214357) (lf 8390120394250276) (lf 9808650761)) (node (lf 46487207) (lf 14038132103184) (lf 46487207) (lf 46487207)) (node (lf 62233285) (lf 14181208202298) (lf 62233285) (lf 62233285)) (node (lf 16524007557320) (lf 29978818616) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 18702447682056) (lf 15415078076432) (lf 8175442357940272) (lf 18702447682056)) (node (lf 32797451412) (lf 7472851201331224) (lf 32797451412) (lf 32797451412)) (node (lf 8458639374389392) (lf 8459669337063496) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29678129) (lf 6485625043702792) (lf 29678129) (lf 29678129))) (node (node (lf 5047131659050690568) (lf 26221277242) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16794286651) (lf 13215378997278) (lf 16794286651) (lf 16794286651)) (node (lf 47699) (lf 33855961208) (lf 47699) (lf 47699)) (node (lf 17351060346042) (lf 16786641680398) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 59064977) (lf 7047339124469776) (lf 59064977) (lf 59064977)) (node (lf 8036632260609156) (lf 27680349224) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 117443) (lf 15348108648484) (lf 117443) (lf 117443)) (node (lf 217369) (lf 31717382204) (lf 217369) (lf 217369))))) (node (node (node (node (lf 83591) (lf 203051) (lf 8174203796737060) (lf 83591)) (node (lf 10351222039006754) (lf 13213483683856) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 5912387943877872708) (lf 8879268049220662) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 30722629) (lf 15349182918694) (lf 30722629) (lf 30722629))) (node (node (lf 104075) (lf 207203) (lf 13491315439654) (lf 104075)) (node (lf 13080367549582) (lf 16512034856976) (lf 13080367549582) (lf 13080367549582)) (node (lf 8389164117101710) (lf 13769696645184) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29678157) (lf 15972899016766) (lf 29678157) (lf 29678157))) (node (node (lf 75283) (lf 26212367384) (lf 13493731358776) (lf 75283)) (node (lf 25683650199) (lf 14588963235864) (lf 25683650199) (lf 25683650199)) (node (lf 7755433910044820) (lf 14595942557772) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 30729779) (lf 8316174478635016) (lf 30729779) (lf 30729779))) (node (node (lf 15482395) (lf 14595423774792) (lf 15482395) (lf 15482395)) (node (lf 50691767) (lf 16513912332318) (lf 50691767) (lf 50691767)) (node (lf 128667) (lf 29972569102) (lf 128667) (lf 128667)) (node (lf 33356401) (lf 12666437398564) (lf 33356401) (lf 33356401)))) (node (node (node (lf 43324037) (lf 211265) (lf 8174890991509540) (lf 43324037)) (node (lf 7661178377) (lf 6768200607888400) (lf 7661178377) (lf 7661178377)) (node (lf 7614145052117128) (lf 8459666921144374) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 27577895) (lf 15352405205034) (lf 27577895) (lf 27577895))) (node (node (lf 10611335695) (lf 200053) (lf 8175029235770410) (lf 10611335695)) (node (lf 10703754299199504) (lf 14039194292248) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 13040392721) (lf 7895893671979072) (lf 13040392721) (lf 13040392721)) (node (lf 122479) (lf 7328538151626760) (lf 122479) (lf 122479))) (node (node (lf 40184453) (lf 26894700584) (lf 16793084132412) (lf 40184453)) (node (lf 16255315481) (lf 14177439076382) (lf 16255315481) (lf 16255315481)) (node (lf 126675) (lf 15420843147342) (lf 126675) (lf 126675)) (node (lf 66448115) (lf 8319473013542920) (lf 66448115) (lf 66448115))) (node (node (lf 81439) (lf 17345008171086) (lf 81439) (lf 81439)) (node (lf 17070641) (lf 24995984424) (lf 17070641) (lf 17070641)) (node (lf 113357) (lf 16385203297294) (lf 113357) (lf 113357)) (node (lf 31777345) (lf 22858987562) (lf 31777345) (lf 31777345)))) (node (node (node (lf 52236935) (lf 215373) (lf 16239836559396) (lf 52236935)) (node (lf 61699755) (lf 7191375148781584) (lf 61699755) (lf 61699755)) (node (lf 11687544482993220) (lf 13219137093690) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 15194165801) (lf 15352406777904) (lf 15194165801) (lf 15194165801))) (node (node (lf 54337159) (lf 219519) (lf 8598066337709098) (lf 54337159)) (node (lf 48588453) (lf 12802255254552) (lf 48588453) (lf 48588453)) (node (lf 30253883025) (lf 7473132521691208) (lf 30253883025) (lf 30253883025)) (node (lf 15195757161) (lf 6696318960945160) (lf 15195757161) (lf 15195757161))) (node (node (lf 41758355) (lf 26220228662) (lf 8317831799152708) (lf 41758355)) (node (lf 8471209515) (lf 7894102402167838) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 17345794863188) (lf 25473561) (lf 25473561)) (node (lf 16271069753) (lf 11701385712654) (lf 16271069753) (lf 16271069753))) (node (node (lf 50676383) (lf 17349571573872) (lf 50676383) (lf 50676383)) (node (lf 100933) (lf 26875039784) (lf 100933) (lf 100933)) (node (lf 15491736383648) (lf 58540092) (lf 15491736383648) (lf 15491736383648)) (node (lf 197903) (lf 13080633310258) (lf 197903) (lf 197903)))) (node (node (node (lf 4758337232222555140) (lf 213335) (lf 11704606938150) (lf 4758337232222555140)) (node (lf 50160295) (lf 7895474912664592) (lf 50160295) (lf 50160295)) (node (lf 10892383815) (lf 14593525065786) (lf 10892383815) (lf 10892383815)) (node (lf 120427) (lf 15972897443896) (lf 120427) (lf 120427))) (node (node (lf 54862479) (lf 26210267152) (lf 13492657616944) (lf 54862479)) (node (lf 93751) (lf 8880226095370264) (lf 93751) (lf 93751)) (node (lf 43603) (lf 16519549476936) (lf 43603) (lf 43603)) (node (lf 32409246417) (lf 8174474916549640) (lf 32409246417) (lf 32409246417))) (node (node (lf 24872563351) (lf 13770118172736) (lf 24872563351) (lf 24872563351)) (node (lf 97855) (lf 13765134815262) (lf 97855) (lf 97855)) (node (lf 63051) (lf 15346490689544) (lf 63051) (lf 63051)) (node (lf 32827965) (lf 6203739358644244) (lf 32827965) (lf 32827965))) (node (node (lf 30249665177) (lf 7891764060893200) (lf 30249665177) (lf 30249665177)) (node (lf 54366919) (lf 28485658664) (lf 54366919) (lf 54366919)) (node (lf 118467) (lf 28362962980) (lf 118467) (lf 118467)) (node (lf 215327) (lf 15969267273796) (lf 215327) (lf 215327)))))) (node (node (node (node (node (lf 5639) (lf 199973) (lf 16248977021032) (lf 5639)) (node (lf 22051) (lf 10877015178256) (lf 22051) (lf 22051)) (node (lf 8106588688450694) (lf 17347405463592) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124611) (lf 14527769911332) (lf 124611) (lf 124611))) (node (node (lf 27017945737) (lf 212315) (lf 6908253855309862) (lf 27017945737)) (node (lf 62743183) (lf 7895887229528080) (lf 62743183) (lf 62743183)) (node (lf 6020685853485732934) (lf 16517670428730) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62248651) (lf 29985120316) (lf 62248651) (lf 62248651))) (node (node (lf 42279561) (lf 13216056901656) (lf 16791205083184) (lf 42279561)) (node (lf 15988452903) (lf 8880500973279256) (lf 15988452903) (lf 15988452903)) (node (lf 109141) (lf 17344184776776) (lf 109141) (lf 109141)) (node (lf 32408720081) (lf 7330462296989704) (lf 32408720081) (lf 32408720081))) (node (node (lf 24872563337) (lf 15418975371328) (lf 24872563337) (lf 24872563337)) (node (lf 17062723127) (lf 14040012724254) (lf 17062723127) (lf 17062723127)) (node (lf 113355) (lf 15348101308424) (lf 113355) (lf 113355)) (node (lf 17419646130396) (lf 8315214016566292) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 83603) (lf 207153) (lf 11704338502692) (lf 83603)) (node (lf 60649127) (lf 15412515328016) (lf 60649127) (lf 60649127)) (node (lf 31327621831) (lf 13218598649910) (lf 31327621831) (lf 31327621831)) (node (lf 61196997) (lf 14523476500522) (lf 61196997) (lf 61196997))) (node (node (lf 74379) (lf 207209) (lf 16789862905894) (lf 74379)) (node (lf 16380781481102) (lf 6766277536267288) (lf 16380781481102) (lf 16380781481102)) (node (lf 10892384785) (lf 7895343916161088) (lf 10892384785) (lf 10892384785)) (node (lf 34019333837) (lf 16248990390376) (lf 34019333837) (lf 34019333837))) (node (node (lf 7400970914441363) (lf 14044987168798) (lf 16792278825016) (lf 7400970914441363)) (node (lf 8668436978558118) (lf 16513107025944) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 45591) (lf 16520086347852) (lf 45591) (lf 45591)) (node (lf 65924851) (lf 16236078462984) (lf 65924851) (lf 65924851))) (node (node (lf 41760403) (lf 26894728264) (lf 41760403) (lf 41760403)) (node (lf 50163359) (lf 17338547632158) (lf 50163359) (lf 50163359)) (node (lf 24422989) (lf 14523469160462) (lf 24422989) (lf 24422989)) (node (lf 33354305) (lf 15964972306468) (lf 33354305) (lf 33354305)))) (node (node (node (lf 43330181) (lf 202053) (lf 12666411184164) (lf 43330181)) (node (lf 14105727525) (lf 8879262948946960) (lf 14105727525) (lf 14105727525)) (node (lf 104011) (lf 8882978900992054) (lf 104011) (lf 104011)) (node (lf 61198023) (lf 16383600024618) (lf 61198023) (lf 61198023))) (node (node (lf 27821153931) (lf 211321) (lf 8316179042037802) (lf 27821153931)) (node (lf 32262677136) (lf 20432572440) (lf 32262677136) (lf 32262677136)) (node (lf 15192072721) (lf 8459668263321664) (lf 15192072721) (lf 15192072721)) (node (lf 12886153900119118) (lf 13490527963144) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 76421) (lf 30107549736) (lf 16793889441852) (lf 76421)) (node (lf 50688695) (lf 17338547064862) (lf 50688695) (lf 50688695)) (node (lf 126663) (lf 16520356356174) (lf 126663) (lf 126663)) (node (lf 17350255036628) (lf 11291506264078) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 5155429569463331854) (lf 28496949332) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25954181793) (lf 14594320924712) (lf 25954181793) (lf 25954181793)) (node (lf 65119) (lf 16246155302932) (lf 65119) (lf 65119)) (node (lf 199555) (lf 16240655521834) (lf 199555) (lf 199555)))) (node (node (node (lf 52252295) (lf 215375) (lf 8316590553594916) (lf 52252295)) (node (lf 16012837) (lf 13763254194192) (lf 16012837) (lf 16012837)) (node (lf 54893259) (lf 13768891338810) (lf 54893259) (lf 54893259)) (node (lf 6489412817325690920) (lf 16383601597488) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10876100105) (lf 12803737941008) (lf 8317828309491754) (lf 10876100105)) (node (lf 64317077) (lf 7261195211407384) (lf 64317077) (lf 64317077)) (node (lf 30253882001) (lf 7895482428857416) (lf 30253882001) (lf 30253882001)) (node (lf 15195755057) (lf 6203875186985992) (lf 15195755057) (lf 15195755057))) (node (node (lf 6414433838244998) (lf 14181219474490) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33737762475) (lf 7190827272011806) (lf 33737762475) (lf 33737762475)) (node (lf 56994505) (lf 16522772275296) (lf 56994505) (lf 56994505)) (node (lf 32831035) (lf 12251141530638) (lf 32831035) (lf 32831035))) (node (node (lf 25946308241) (lf 42794104) (lf 25946308241) (lf 25946308241)) (node (lf 28642218693) (lf 16520084232232) (lf 28642218693) (lf 28642218693)) (node (lf 54887) (lf 31733923948) (lf 54887) (lf 54887)) (node (lf 220433) (lf 15967656661048) (lf 220433) (lf 220433))))) (node (node (node (node (lf 69253) (lf 208165) (lf 5992772710976548) (lf 69253)) (node (lf 87715) (lf 7469963909544976) (lf 87715) (lf 87715)) (node (lf 9816541705) (lf 32245342248) (lf 9816541705) (lf 9816541705)) (node (lf 117349) (lf 16247770109988) (lf 117349) (lf 117349))) (node (node (lf 13764332424324) (lf 211297) (lf 8385997494050854) (lf 13764332424324)) (node (lf 50157199) (lf 14587889494032) (lf 50157199) (lf 50157199)) (node (lf 32132931275) (lf 24997589050) (lf 32132931275) (lf 32132931275)) (node (lf 62772907) (lf 31730751548) (lf 62772907) (lf 62772907))) (node (node (lf 54870673) (lf 14594741413912) (lf 8317829114798128) (lf 54870673)) (node (lf 24878343847) (lf 14176644799512) (lf 24878343847) (lf 24878343847)) (node (lf 6128138514200037396) (lf 14183624121420) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16593399697616) (lf 12250336224264) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 6484940155332744) (lf 25812594752) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 17062196767) (lf 8458839066191902) (lf 17062196767) (lf 17062196767)) (node (lf 128735) (lf 28355622920) (lf 128735) (lf 128735)) (node (lf 17419646130396) (lf 12664263700500) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 5509637) (lf 205107) (lf 8174478674646052) (lf 5509637)) (node (lf 6587436581) (lf 19360403472) (lf 6587436581) (lf 6587436581)) (node (lf 28104297097) (lf 8458292531599414) (lf 28104297097) (lf 28104297097)) (node (lf 62245541) (lf 15349183967274) (lf 62245541) (lf 62245541))) (node (node (lf 105105) (lf 201071) (lf 12117460672554) (lf 105105)) (node (lf 29647401) (lf 10878109891608) (lf 29647401) (lf 29647401)) (node (lf 15192072783) (lf 14044576127040) (lf 15192072783) (lf 15192072783)) (node (lf 34019330765) (lf 5780013451320328) (lf 34019330765) (lf 34019330765))) (node (node (lf 18969802318852) (lf 16514593382430) (lf 8319479455993912) (lf 18969802318852)) (node (lf 8668436843023510) (lf 20434186264) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6165082517612825622) (lf 27413508172) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 125557) (lf 7331836686534664) (lf 125557) (lf 125557))) (node (node (lf 49100427) (lf 17344739735628) (lf 49100427) (lf 49100427)) (node (lf 8740698673) (lf 14180660309032) (lf 8740698673) (lf 8740698673)) (node (lf 59095757) (lf 28357195790) (lf 59095757) (lf 59095757)) (node (lf 32830065) (lf 11704633152550) (lf 32830065) (lf 32830065)))) (node (node (node (lf 3936775) (lf 211273) (lf 8175440747327524) (lf 3936775)) (node (lf 7663276553) (lf 7261194137665552) (lf 7663276553) (lf 7663276553)) (node (lf 61709003) (lf 17341768857654) (lf 61709003) (lf 61709003)) (node (lf 62770855) (lf 15349185540144) (lf 62770855) (lf 62770855))) (node (node (lf 41755279) (lf 221561) (lf 14316489177130) (lf 41755279)) (node (lf 49114803) (lf 8456776676568088) (lf 49114803) (lf 49114803)) (node (lf 30253883085) (lf 16518475735104) (lf 30253883085) (lf 30253883085)) (node (lf 32409243343) (lf 16376746007560) (lf 32409243343) (lf 32409243343))) (node (node (lf 8139287) (lf 51179560) (lf 16248963387452) (lf 8139287)) (node (lf 25818393752) (lf 7260508821941278) (lf 25818393752) (lf 25818393752)) (node (lf 111193) (lf 8459670947676244) (lf 111193) (lf 111193)) (node (lf 64874167) (lf 15964430716942) (lf 64874167) (lf 64874167))) (node (node (lf 7821947101064334) (lf 16522790363232) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25953923232) (lf 17343110479912) (lf 25953923232) (lf 25953923232)) (node (lf 114335) (lf 28364587050) (lf 114335) (lf 114335)) (node (lf 207763) (lf 13080364874800) (lf 207763) (lf 207763)))) (node (node (node (lf 9804452357) (lf 206161) (lf 8177090014781476) (lf 9804452357)) (node (lf 28598821) (lf 7473125005498384) (lf 28598821) (lf 28598821)) (node (lf 58041037) (lf 14043770820666) (lf 58041037) (lf 58041037)) (node (lf 32407669449) (lf 15349991373874) (lf 32407669449) (lf 32407669449))) (node (node (lf 18702439554056) (lf 13770105589776) (lf 12255704933424) (lf 18702439554056)) (node (lf 64309909) (lf 13214572118040) (lf 64309909) (lf 64309909)) (node (lf 32401363601) (lf 8458844703336520) (lf 32401363601) (lf 32401363601)) (node (lf 29678185) (lf 8174200038640648) (lf 29678185) (lf 29678185))) (node (node (lf 9855475836790792) (lf 15419384053818) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17205419660442) (lf 8457464676646942) (lf 17205419660442) (lf 17205419660442)) (node (lf 56988313) (lf 17349552959600) (lf 56988313) (lf 56988313)) (node (lf 66451131) (lf 14312731080718) (lf 66451131) (lf 66451131))) (node (node (lf 50676377) (lf 10464698314768) (lf 50676377) (lf 50676377)) (node (lf 8036632798268098) (lf 14596199980072) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118501) (lf 14522669618212) (lf 118501) (lf 118501)) (node (lf 211225) (lf 26348652604) (lf 211225) (lf 211225))))) (node (node (node (node (lf 99973) (lf 204071) (lf 6696460157996068) (lf 99973)) (node (lf 30644978820) (lf 8877338803584016) (lf 30644978820) (lf 30644978820)) (node (lf 11964549641) (lf 6768205708162102) (lf 11964549641) (lf 11964549641)) (node (lf 27576869) (lf 15347303863334) (lf 27576869) (lf 27576869))) (node (node (lf 73355) (lf 220075) (lf 8175441015762982) (lf 73355)) (node (lf 62750375) (lf 15412523221008) (lf 62750375) (lf 62750375)) (node (lf 7825252091006094) (lf 7472856570040384) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 121453) (lf 32804497468) (lf 121453) (lf 121453))) (node (node (lf 28097979017) (lf 26212364312) (lf 16241715607602) (lf 28097979017)) (node (lf 24878337687) (lf 8458838260885528) (lf 24878337687) (lf 24878337687)) (node (lf 32941386437) (lf 8458845240207436) (lf 32941386437) (lf 32941386437)) (node (lf 16593398636720) (lf 6908799584595976) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 7612490269928584) (lf 26222853184) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 25954186935) (lf 15414400696350) (lf 25954186935) (lf 25954186935)) (node (lf 108187) (lf 15352396292104) (lf 108187) (lf 108187)) (node (lf 33349183) (lf 11429486808100) (lf 33349183) (lf 33349183)))) (node (node (node (lf 18098693) (lf 203071) (lf 6697147352768548) (lf 18098693)) (node (lf 7663276583) (lf 8456775602826256) (lf 7663276583) (lf 7663276583)) (node (lf 31327621769) (lf 8458429970553910) (lf 31327621769) (lf 31327621769)) (node (lf 8601235784829092) (lf 15349989276714) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 4165213707) (lf 218023) (lf 8174891796815914) (lf 4165213707)) (node (lf 8737018385) (lf 12802238992408) (lf 8737018385) (lf 8737018385)) (node (lf 15187876425) (lf 14182013508672) (lf 15187876425) (lf 15187876425)) (node (lf 17349582640332) (lf 7328125834763272) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 40184467) (lf 26213940254) (lf 14319173532732) (lf 40184467)) (node (lf 16257413687) (lf 13215362732062) (lf 16257413687) (lf 16257413687)) (node (lf 126681) (lf 8881057976854606) (lf 126681) (lf 126681)) (node (lf 13097123365570644) (lf 8317823746088968) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 113313) (lf 15420862808142) (lf 113313) (lf 113313)) (node (lf 17071665) (lf 13219120837672) (lf 17071665) (lf 17071665)) (node (lf 66435797) (lf 15352397864974) (lf 66435797) (lf 66435797)) (node (lf 32825921) (lf 12117486886954) (lf 32825921) (lf 32825921)))) (node (node (node (lf 37556871) (lf 221513) (lf 13491047004196) (lf 37556871)) (node (lf 87595) (lf 13213498376208) (lf 87595) (lf 87595)) (node (lf 105037) (lf 8457468434743354) (lf 105037) (lf 105037)) (node (lf 119401) (lf 14526162438192) (lf 119401) (lf 119401))) (node (node (lf 54337163) (lf 210303) (lf 7331428933073962) (lf 54337163)) (node (lf 63796915) (lf 7049676660438040) (lf 63796915) (lf 63796915)) (node (lf 32401366729) (lf 25802895424) (lf 32401366729) (lf 32401366729)) (node (lf 62770895) (lf 6203737748031496) (lf 62770895) (lf 62770895))) (node (node (lf 41759383) (lf 14182432414774) (lf 16799258171452) (lf 41759383)) (node (lf 8471737883) (lf 12528184224798) (lf 8471737883) (lf 8471737883)) (node (lf 23374361) (lf 16521160089684) (lf 23374361) (lf 23374361)) (node (lf 31780457) (lf 11289068849166) (lf 31780457) (lf 31780457))) (node (node (lf 7824008685366414) (lf 32243769379) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 101059) (lf 14595394670632) (lf 101059) (lf 101059)) (node (lf 30255981217) (lf 28368257080) (lf 30255981217) (lf 30255981217)) (node (lf 201993) (lf 16241460828208) (lf 201993) (lf 201993)))) (node (node (node (lf 9808654857) (lf 217429) (lf 8601226628356132) (lf 9808654857)) (node (lf 50160299) (lf 8880499899537424) (lf 50160299) (lf 50160299)) (node (lf 62241485) (lf 8880642975636538) (lf 62241485) (lf 62241485)) (node (lf 31333140680) (lf 14525359225912) (lf 31333140680) (lf 31333140680))) (node (node (lf 38084233) (lf 15419373043728) (lf 8316179847344176) (lf 38084233)) (node (lf 16792295131284) (lf 7895063669542936) (lf 16792295131284) (lf 16792295131284)) (node (lf 8459670569719952) (lf 15420037840968) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 29676113) (lf 11700580406280) (lf 29676113) (lf 29676113))) (node (node (lf 9857679021583368) (lf 17343529416762) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 32799291) (lf 8458014432464926) (lf 32799291) (lf 32799291)) (node (lf 47691) (lf 29975160362) (lf 47691) (lf 47691)) (node (lf 129661) (lf 11291507836948) (lf 129661) (lf 129661))) (node (node (lf 59081377) (lf 7188076613873680) (lf 59081377) (lf 59081377)) (node (lf 8036632797480068) (lf 17344989535272) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117411) (lf 14524548673572) (lf 117411) (lf 117411)) (node (lf 220441) (lf 31985818684) (lf 220441) (lf 220441))))) (node (node (node (node (lf 99975) (lf 204075) (lf 8314941286140964) (lf 99975)) (node (lf 10351220159693830) (lf 13763241594896) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 5911824443228325896) (lf 12806283359286) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 30722597) (lf 28363487270) (lf 30722597) (lf 30722597))) (node (node (lf 40705675) (lf 199017) (lf 14315952306214) (lf 40705675)) (node (lf 16380783056038) (lf 17336668057616) (lf 16380783056038) (lf 16380783056038)) (node (lf 107089) (lf 8880231464079424) (lf 107089) (lf 107089)) (node (lf 32823885) (lf 16247776925758) (lf 32823885) (lf 32823885))) (node (node (lf 13380115) (lf 26213896222) (lf 14318368225336) (lf 13380115)) (node (lf 33201942195) (lf 8459662894612504) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530516) (lf 8459669873934412) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6669628066400871474) (lf 13074970474504) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 81563) (lf 16519569137736) (lf 81563) (lf 81563)) (node (lf 25954184863) (lf 8882975679766558) (lf 25954184863) (lf 25954184863)) (node (lf 8811378329097370) (lf 15346492262414) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33356385) (lf 22053681188) (lf 33356385) (lf 33356385)))) (node (node (node (lf 51712645) (lf 215361) (lf 8315628480913444) (lf 51712645)) (node (lf 14107824679) (lf 7049675586696208) (lf 14107824679) (lf 14107824679)) (node (lf 8177095005538440) (lf 15417621921846) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29150759) (lf 15971283161130) (lf 29150759) (lf 29150759))) (node (node (lf 9505144613903882) (lf 202101) (lf 8315766725174314) (lf 9505144613903882)) (node (lf 50684561) (lf 14176633770008) (lf 50684561) (lf 50684561)) (node (lf 15187876369) (lf 8458843629594688) (lf 15187876369) (lf 15187876369)) (node (lf 17075330639) (lf 11291504691208) (lf 17075330639) (lf 17075330639))) (node (node (lf 78485) (lf 27423184936) (lf 14319978842172) (lf 78485)) (node (lf 8739115545) (lf 14589757509662) (lf 8739115545) (lf 8739115545)) (node (lf 108183) (lf 8881882610581582) (lf 108183) (lf 108183)) (node (lf 64349909) (lf 8600947992350728) (lf 64349909) (lf 64349909))) (node (node (lf 10069194215795726) (lf 27691646030) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17068593) (lf 24997557288) (lf 17068593) (lf 17068593)) (node (lf 129757) (lf 14521860114452) (lf 129757) (lf 129757)) (node (lf 31769153) (lf 13079559568426) (lf 31769153) (lf 31769153)))) (node (node (node (lf 39657095) (lf 216397) (lf 16377276037156) (lf 39657095)) (node (lf 16105366963338) (lf 7261743893483536) (lf 16105366963338) (lf 16105366963338)) (node (lf 11688643994620996) (lf 7191380785926202) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 16267907625) (lf 15971284734000) (lf 16267907625) (lf 16267907625))) (node (node (lf 54345359) (lf 221567) (lf 7331841249937450) (lf 54345359)) (node (lf 48588437) (lf 8879264022688792) (lf 48588437) (lf 48588437)) (node (lf 32401366673) (lf 7895344989902920) (lf 32401366673) (lf 32401366673)) (node (lf 29679213) (lf 6907425195051016) (lf 29679213) (lf 29679213))) (node (node (lf 48049811) (lf 26220231734) (lf 8319481066606660) (lf 48049811)) (node (lf 25684698795) (lf 8457052359783454) (lf 25684698795) (lf 25684698795)) (node (lf 31765065) (lf 28487250004) (lf 31765065) (lf 31765065)) (node (lf 31773273) (lf 8315213211259918) (lf 31773273) (lf 31773273))) (node (node (lf 59064991) (lf 32255048816) (lf 59064991) (lf 59064991)) (node (lf 11428729413) (lf 17344184225832) (lf 11428729413) (lf 11428729413)) (node (lf 15491736379552) (lf 29980442686) (lf 15491736379552) (lf 15491736379552)) (node (lf 211217) (lf 15966851354674) (lf 211217) (lf 211217)))) (node (node (node (lf 4758337233296296964) (lf 214359) (lf 6696735304340518) (lf 4758337233296296964)) (node (lf 46485135) (lf 8458424870280208) (lf 46485135) (lf 46485135)) (node (lf 10892383759) (lf 8459667458015290) (lf 10892383759) (lf 10892383759)) (node (lf 29153899) (lf 16246164740152) (lf 29153899) (lf 29153899))) (node (node (lf 21647138441) (lf 21915302928) (lf 14317294483504) (lf 21647138441)) (node (lf 7664854567) (lf 13764329508888) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 8882981316911176) (lf 109267) (lf 109267)) (node (lf 32409246385) (lf 8315212405953544) (lf 32409246385) (lf 32409246385))) (node (node (lf 24870465161) (lf 14044585826368) (lf 24870465161) (lf 24870465161)) (node (lf 8740697655) (lf 7473126884546590) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 15346759126024) (lf 38427) (lf 38427)) (node (lf 32823869) (lf 11289874155540) (lf 32823869) (lf 32823869))) (node (node (lf 30249665169) (lf 8454714018508816) (lf 30249665169) (lf 30249665169)) (node (lf 60658375) (lf 17345794844712) (lf 60658375) (lf 60658375)) (node (lf 118435) (lf 22036641828) (lf 118435) (lf 118435)) (node (lf 217375) (lf 16244145182788) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 9735) (lf 202021) (lf 16386415975528) (lf 9735)) (node (lf 26147) (lf 6555170228419600) (lf 26147) (lf 26147)) (node (lf 102985) (lf 30097850408) (lf 102985) (lf 102985)) (node (lf 124579) (lf 15352403632164) (lf 124579) (lf 124579))) (node (node (lf 10464723799172) (lf 215387) (lf 7330466323521574) (lf 10464723799172)) (node (lf 50157223) (lf 8458837187143696) (lf 50157223) (lf 50157223)) (node (lf 6020121941324106766) (lf 8882979437862970) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248619) (lf 31193878588) (lf 62248619) (lf 62248619))) (node (node (lf 46473865) (lf 13426107645976) (lf 8316592164207664) (lf 46473865)) (node (lf 5588619561984091158) (lf 14039207417880) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 12504566293) (lf 7473270497516620) (lf 12504566293) (lf 12504566293)) (node (lf 32408720049) (lf 8174887233413128) (lf 32408720049) (lf 32408720049))) (node (node (lf 29167530633) (lf 15419385626688) (lf 29167530633) (lf 29167530633)) (node (lf 17062723103) (lf 7895476791712798) (lf 17062723103) (lf 17062723103)) (node (lf 128733) (lf 14524541333512) (lf 128733) (lf 128733)) (node (lf 34022746348) (lf 12114507882516) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 99987) (lf 197939) (lf 6696735035905060) (lf 99987)) (node (lf 60640903) (lf 16512031150096) (lf 60640903) (lf 60640903)) (node (lf 28104298121) (lf 13218600222774) (lf 28104298121) (lf 28104298121)) (node (lf 61196965) (lf 15348110221354) (lf 61196965) (lf 61196965))) (node (node (lf 105099) (lf 209257) (lf 8177090283216934) (lf 105099)) (node (lf 90673) (lf 7047752515075096) (lf 90673) (lf 90673)) (node (lf 13040393801) (lf 8458293873776704) (lf 13040393801) (lf 13040393801)) (node (lf 34020383461) (lf 16386969361516) (lf 34020383461) (lf 34020383461))) (node (node (lf 76309) (lf 14182426123294) (lf 7331430812122168) (lf 76309)) (node (lf 8668436978558102) (lf 8882974874460184) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 42567) (lf 8882981853782092) (lf 42567) (lf 42567)) (node (lf 64874163) (lf 16373517940744) (lf 64874163) (lf 64874163))) (node (node (lf 41760395) (lf 15420594372684) (lf 41760395) (lf 41760395)) (node (lf 13219823971486) (lf 12806265531432) (lf 13219823971486) (lf 13219823971486)) (node (lf 32815701) (lf 15348102881294) (lf 32815701) (lf 32815701)) (node (lf 33350241) (lf 16239850215460) (lf 33350241) (lf 33350241)))) (node (node (node (lf 51718789) (lf 204101) (lf 6697697108586532) (lf 51718789)) (node (lf 7661177353) (lf 12801183085584) (lf 7661177353) (lf 7661177353)) (node (lf 20748875) (lf 16517135130678) (lf 20748875) (lf 20748875)) (node (lf 61197991) (lf 16385210637354) (lf 61197991) (lf 61197991))) (node (node (lf 21378702983) (lf 213369) (lf 8597654020845610) (lf 21378702983)) (node (lf 10774259678340642) (lf 17337741758488) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6056784125626454032) (lf 15418964099136) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 12886153900117070) (lf 14315161690120) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 55913093) (lf 30115938344) (lf 15970863194172) (lf 55913093)) (node (lf 48590489) (lf 21239451678) (lf 48590489) (lf 48590489)) (node (lf 102039) (lf 17344989556814) (lf 102039) (lf 102039)) (node (lf 33354359) (lf 21512091662) (lf 33354359) (lf 33354359))) (node (node (lf 21650812559) (lf 28505337940) (lf 21650812559) (lf 21650812559)) (node (lf 25952608929) (lf 15418957791272) (lf 25952608929) (lf 25952608929)) (node (lf 48671) (lf 28363014180) (lf 48671) (lf 48671)) (node (lf 201607) (lf 16790411339818) (lf 201607) (lf 201607)))) (node (node (node (lf 6977933276680327) (lf 216399) (lf 7331840444631076) (lf 6977933276680327)) (node (lf 28595749) (lf 8880225021628432) (lf 28595749) (lf 28595749)) (node (lf 53843653) (lf 8880230658773050) (lf 53843653) (lf 53843653)) (node (lf 6489413298765205544) (lf 16385212210224) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10884489743) (lf 13425300239376) (lf 8319477576945706) (lf 10884489743)) (node (lf 48581269) (lf 7472301445513240) (lf 48581269) (lf 48581269)) (node (lf 32401365649) (lf 8458432386473032) (lf 32401365649) (lf 32401365649)) (node (lf 29679185) (lf 6485350165793800) (lf 29679185) (lf 29679185))) (node (node (lf 78361) (lf 14182433463354) (lf 78361) (lf 78361)) (node (lf 13081846043802) (lf 7261196016713758) (lf 13081846043802) (lf 13081846043802)) (node (lf 56994457) (lf 17347405475936) (lf 56994457) (lf 56994457)) (node (lf 33355323) (lf 12663458394126) (lf 33355323) (lf 33355323))) (node (node (lf 30241275537) (lf 51182712) (lf 30241275537) (lf 30241275537)) (node (lf 30789702341) (lf 27411912744) (lf 30789702341) (lf 30789702341)) (node (lf 58983) (lf 32002359406) (lf 58983) (lf 58983)) (node (lf 198933) (lf 16242534570040) (lf 198933) (lf 198933))))) (node (node (node (node (lf 71301) (lf 197927) (lf 6203878945082404) (lf 71301)) (node (lf 91811) (lf 7892176377756688) (lf 91811) (lf 91811)) (node (lf 14112034313) (lf 33855434792) (lf 14112034313) (lf 14112034313)) (node (lf 28627557) (lf 16383598451748) (lf 28627557) (lf 28627557))) (node (node (lf 13764334260870) (lf 213345) (lf 12254362756134) (lf 13764334260870)) (node (lf 62750379) (lf 8459661820870672) (lf 62750379) (lf 62750379)) (node (lf 28105873039) (lf 17342305728570) (lf 28105873039) (lf 28105873039)) (node (lf 65918635) (lf 31703744060) (lf 65918635) (lf 65918635))) (node (node (lf 54878865) (lf 15419375140888) (lf 8319478382252080) (lf 54878865)) (node (lf 25684176551) (lf 8880638412233752) (lf 25684176551) (lf 25684176551)) (node (lf 6128983214411523092) (lf 8880645391555660) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16593399697584) (lf 7330599735944200) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 7610840062175368) (lf 26222850112) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062194719) (lf 14589766969374) (lf 17062194719) (lf 17062194719)) (node (lf 114331) (lf 29966235656) (lf 114331) (lf 114331)) (node (lf 34021169372) (lf 13076581087252) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 9703941) (lf 210231) (lf 8315216164049956) (lf 9703941)) (node (lf 7661178405) (lf 6556819495873552) (lf 7661178405) (lf 7661178405)) (node (lf 31325522569) (lf 14043232376886) (lf 31325522569) (lf 31325522569)) (node (lf 64342725) (lf 28364535850) (lf 64342725) (lf 64342725))) (node (node (lf 105093) (lf 203119) (lf 6697148158074922) (lf 105093)) (node (lf 17064465) (lf 8877339877325848) (lf 17064465) (lf 17064465)) (node (lf 13040393745) (lf 7473268886903872) (lf 13040393745) (lf 13040393745)) (node (lf 8882986311862476) (lf 5850382196022280) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 9716662359303172) (lf 16518888349726) (lf 8390123078604856) (lf 9716662359303172)) (node (lf 94777) (lf 17337742325784) (lf 94777) (lf 94777)) (node (lf 111315) (lf 17344721647692) (lf 111315) (lf 111315)) (node (lf 16808995413) (lf 8176261622958088) (lf 16808995413) (lf 16808995413))) (node (node (lf 82587) (lf 27423210572) (lf 82587) (lf 82587)) (node (lf 17071677) (lf 16517131430952) (lf 17071677) (lf 17071677)) (node (lf 66437853) (lf 29967808526) (lf 66437853) (lf 66437853)) (node (lf 32830049) (lf 22322116646) (lf 32830049) (lf 32830049)))) (node (node (node (lf 10228231) (lf 213321) (lf 8316178236731428) (lf 10228231)) (node (lf 14107828777) (lf 7472300371771408) (lf 14107828777) (lf 14107828777)) (node (lf 61710027) (lf 7050093540704314) (lf 61710027) (lf 61710027)) (node (lf 64868007) (lf 28366108720) (lf 64868007) (lf 64868007))) (node (node (lf 54338191) (lf 199555) (lf 15965762910250) (lf 54338191)) (node (lf 48064147) (lf 12527377345560) (lf 48064147) (lf 48064147)) (node (lf 32401366733) (lf 8882980243169344) (lf 32401366733) (lf 32401366733)) (node (lf 63299303) (lf 16789062871048) (lf 63299303) (lf 63299303))) (node (node (lf 14430743) (lf 33874049064) (lf 16386402865212) (lf 14430743)) (node (lf 95803) (lf 7893827524258846) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 15421648453716) (lf 25473621) (lf 25473621)) (node (lf 64868023) (lf 16239308625934) (lf 64868023) (lf 64868023))) (node (node (lf 7824008820896918) (lf 30115950688) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25953919136) (lf 25802866728) (lf 25953919136) (lf 25953919136)) (node (lf 115297) (lf 29975199786) (lf 115297) (lf 115297)) (node (lf 222127) (lf 13492681738288) (lf 222127) (lf 222127)))) (node (node (node (lf 5509489161) (lf 211285) (lf 8317827504185380) (lf 5509489161)) (node (lf 28604977) (lf 7895337473710096) (lf 28604977) (lf 28604977)) (node (lf 62235341) (lf 7895480549809210) (lf 62235341) (lf 62235341)) (node (lf 16524007557320) (lf 16246163167282) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 18702447682062) (lf 14044983498768) (lf 12668021796912) (lf 18702447682062)) (node (lf 24742807700) (lf 8879676339552280) (lf 24742807700) (lf 24742807700)) (node (lf 32405562001) (lf 14595404113992) (lf 32405562001) (lf 32405562001)) (node (lf 15195230801) (lf 8314937528044552) (lf 15195230801) (lf 15195230801))) (node (node (lf 9857674860046344) (lf 16518895689786) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205014647962) (lf 13215377424414) (lf 17205014647962) (lf 17205014647962)) (node (lf 15422343712920) (lf 32245346416) (lf 15422343712920) (lf 15422343712920)) (node (lf 65922747) (lf 15962004813838) (lf 65922747) (lf 65922747))) (node (node (lf 59064985) (lf 6554757911556112) (lf 59064985) (lf 59064985)) (node (lf 7473132551373956) (lf 15420836846632) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120549) (lf 15347303339044) (lf 120549) (lf 120549)) (node (lf 213273) (lf 27959271484) (lf 213273) (lf 213273))))) (node (node (node (node (lf 71303) (lf 207143) (lf 6907566392101924) (lf 71303)) (node (lf 85543) (lf 10877037722640) (lf 85543) (lf 85543)) (node (lf 14112033289) (lf 7894105623393334) (lf 14112033289) (lf 14112033289)) (node (lf 28625477) (lf 14523475451942) (lf 28625477) (lf 28625477))) (node (node (lf 79499) (lf 221537) (lf 8316178505166886) (lf 79499)) (node (lf 62738063) (lf 16512033284112) (lf 62738063) (lf 62738063)) (node (lf 8389164252632206) (lf 7895069038252096) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16806894157) (lf 32807643196) (lf 16806894157) (lf 16806894157))) (node (node (lf 28097987217) (lf 17343520503832) (lf 8316592432643122) (lf 28097987217)) (node (lf 33200369319) (lf 14588961663000) (lf 33200369319) (lf 33200369319)) (node (lf 32939281045) (lf 14595940984908) (lf 32939281045) (lf 32939281045)) (node (lf 16593130201264) (lf 7331012052807688) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 7612490269927560) (lf 14045667956808) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 50691771) (lf 8881876168130590) (lf 50691771) (lf 50691771)) (node (lf 128715) (lf 15972884860936) (lf 128715) (lf 128715)) (node (lf 6885977045520137278) (lf 11704364717092) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 18106885) (lf 205119) (lf 6908253586874404) (lf 18106885)) (node (lf 6587436553) (lf 12526303603728) (lf 6587436553) (lf 6587436553)) (node (lf 31329718921) (lf 14180672904246) (lf 31329718921) (lf 31329718921)) (node (lf 118375) (lf 14526160865322) (lf 118375) (lf 118375))) (node (node (lf 10607664651) (lf 212339) (lf 8315629286219818) (lf 10607664651)) (node (lf 15183667753) (lf 13214557425688) (lf 15183667753) (lf 15183667753)) (node (lf 10891858449) (lf 8880643780942912) (lf 10891858449) (lf 10891858449)) (node (lf 17349179197644) (lf 8172550771186696) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 76435) (lf 26222821416) (lf 15968447265852) (lf 76435)) (node (lf 7664849433) (lf 13765120643102) (lf 7664849433) (lf 7664849433)) (node (lf 111255) (lf 14596210993230) (lf 111255) (lf 111255)) (node (lf 13097123769010260) (lf 8388192490790920) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 113301) (lf 16520374444110) (lf 113301) (lf 113301)) (node (lf 8740172337) (lf 13768878748712) (lf 8740172337) (lf 8740172337)) (node (lf 113365) (lf 16246153730062) (lf 113365) (lf 113365)) (node (lf 32817729) (lf 12254925841450) (lf 32817729) (lf 32817729)))) (node (node (node (lf 39654023) (lf 211277) (lf 14315683870756) (lf 39654023)) (node (lf 10492234942923786) (lf 8879675265810448) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14651005509) (lf 13219135520826) (lf 14651005509) (lf 14651005509)) (node (lf 16270021193) (lf 15350796159024) (lf 16270021193) (lf 16270021193))) (node (node (lf 41754247) (lf 211867) (lf 8175853869497386) (lf 41754247)) (node (lf 32664022707) (lf 7894101596861464) (lf 32664022707) (lf 32664022707)) (node (lf 28105872017) (lf 17343111034944) (lf 28105872017) (lf 28105872017)) (node (lf 16524813913294) (lf 6485212726839304) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40185479) (lf 16517144830006) (lf 7331843934292030) (lf 40185479)) (node (lf 16525326907) (lf 6768202486936606) (lf 16525326907) (lf 16525326907)) (node (lf 25473609) (lf 8882982927523924) (lf 25473609) (lf 25473609)) (node (lf 31779433) (lf 8314800894396430) (lf 31779433) (lf 31779433))) (node (node (lf 42286745) (lf 32243769411) (lf 42286745) (lf 42286745)) (node (lf 102083) (lf 15420031537192) (lf 102083) (lf 102083)) (node (lf 15491736383696) (lf 29978869816) (lf 15491736383696) (lf 15491736383696)) (node (lf 206089) (lf 16791216646192) (lf 206089) (lf 206089)))) (node (node (node (lf 4757210232804084740) (lf 221525) (lf 6204154091426854) (lf 4757210232804084740)) (node (lf 46487183) (lf 14038133676048) (lf 46487183) (lf 46487183)) (node (lf 8318658068976836) (lf 14181209775162) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32273452232) (lf 15349992946744) (lf 32273452232) (lf 32273452232))) (node (node (lf 42279567) (lf 16518884679696) (lf 8386548592046128) (lf 42279567)) (node (lf 32795871380) (lf 8458013627158552) (lf 32795871380) (lf 32795871380)) (node (lf 8459670569717904) (lf 8881881805275208) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 29676081) (lf 6907837511914504) (lf 29676081) (lf 29676081))) (node (node (lf 9857679021582344) (lf 25007291450) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32801341) (lf 13765133242398) (lf 32801341) (lf 32801341)) (node (lf 47643) (lf 29972566024) (lf 47643) (lf 47643)) (node (lf 32831085) (lf 11703824700436) (lf 32831085) (lf 32831085))) (node (node (lf 25946305169) (lf 7258445358575632) (lf 25946305169) (lf 25946305169)) (node (lf 101959) (lf 27681922088) (lf 101959) (lf 101959)) (node (lf 120551) (lf 15349182394404) (lf 120551) (lf 120551)) (node (lf 210207) (lf 32791128124) (lf 210207) (lf 210207))))) (node (node (node (node (lf 75403) (lf 198961) (lf 8385310030842916) (lf 75403)) (node (lf 5299825683971458054) (lf 14038120550416) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5912387943877872648) (lf 7261199237939254) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 26511909) (lf 29974100006) (lf 26511909) (lf 26511909))) (node (node (lf 44899979) (lf 201065) (lf 15965226039334) (lf 44899979)) (node (lf 16378902432910) (lf 19360444432) (lf 16378902432910) (lf 16378902432910)) (node (lf 10892384841) (lf 13769698218048) (lf 10892384841) (lf 10892384841)) (node (lf 6561611630829422668) (lf 16385215880254) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 39660179) (lf 13425303909406) (lf 15967641958456) (lf 39660179)) (node (lf 25683644055) (lf 15413595389976) (lf 25683644055) (lf 25683644055)) (node (lf 8600133718083732) (lf 15420574711884) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64875251) (lf 13487288907784) (lf 64875251) (lf 64875251))) (node (node (lf 79507) (lf 26894725192) (lf 79507) (lf 79507)) (node (lf 50691743) (lf 16513913905182) (lf 50691743) (lf 50691743)) (node (lf 25475669) (lf 15346760698894) (lf 25475669) (lf 25475669)) (node (lf 33356353) (lf 13078754262052) (lf 33356353) (lf 33356353)))) (node (node (node (lf 76421) (lf 222127) (lf 8385997225615396) (lf 76421)) (node (lf 14103629321) (lf 7894100523119632) (lf 14103629321) (lf 14103629321)) (node (lf 8177644761352328) (lf 8881879389356086) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 27037223) (lf 15972893773866) (lf 27037223) (lf 27037223))) (node (node (lf 9505144613903878) (lf 205173) (lf 12667216490538) (lf 9505144613903878)) (node (lf 63275697) (lf 14588952203288) (lf 63275697) (lf 63275697)) (node (lf 15192072777) (lf 14594330372160) (lf 15192072777) (lf 15192072777)) (node (lf 17074804303) (lf 11703821554696) (lf 17074804303) (lf 17074804303))) (node (node (lf 55915157) (lf 27691621416) (lf 15969252575292) (lf 55915157)) (node (lf 16257413673) (lf 15414394376222) (lf 16257413673) (lf 16257413673)) (node (lf 114375) (lf 15420844720206) (lf 114375) (lf 114375)) (node (lf 34021427925) (lf 8601222870259720) (lf 34021427925) (lf 34021427925))) (node (node (lf 10069198377858070) (lf 27700034638) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 11263474171670576) (lf 13769684058152) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 114271) (lf 14522665423892) (lf 114271) (lf 114271)) (node (lf 29672001) (lf 13491876431914) (lf 29672001) (lf 29672001)))) (node (node (node (lf 43851399) (lf 221517) (lf 16789594470436) (lf 43851399)) (node (lf 12867109) (lf 7472850127589392) (lf 12867109) (lf 12867109)) (node (lf 11688645606021706) (lf 7261749530628154) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 6489413298765219912) (lf 15972895346736) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 7258857692533894) (lf 199041) (lf 8176266186360874) (lf 7258857692533894)) (node (lf 64320179) (lf 12802256827416) (lf 64320179) (lf 64320179)) (node (lf 30253882057) (lf 8458294947518536) (lf 30253882057) (lf 30253882057)) (node (lf 15195757137) (lf 7329637663262728) (lf 15195757137) (lf 15195757137))) (node (node (lf 41758343) (lf 13426116558906) (lf 8319482677219408) (lf 41758343)) (node (lf 25684694683) (lf 8879264827995166) (lf 25684694683) (lf 25684694683)) (node (lf 23368217) (lf 17345795389524) (lf 23368217) (lf 23368217)) (node (lf 31773241) (lf 12113702576142) (lf 31773241) (lf 31773241))) (node (node (lf 21650813585) (lf 32263437424) (lf 21650813585) (lf 21650813585)) (node (lf 5840188786643076100) (lf 26876612648) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15491735330976) (lf 29985161296) (lf 15491735330976) (lf 15491735330976)) (node (lf 213265) (lf 16241729263666) (lf 213265) (lf 213265)))) (node (node (node (lf 27015844487) (lf 217431) (lf 6486041387098150) (lf 27015844487)) (node (lf 62743207) (lf 14175571057680) (lf 62743207) (lf 62743207)) (node (lf 14919441935) (lf 15418158792762) (lf 14919441935) (lf 14919441935)) (node (lf 29152811) (lf 16247775352888) (lf 29152811) (lf 29152811))) (node (node (lf 23794622089) (lf 26210270224) (lf 15966568216624) (lf 23794622089)) (node (lf 8470687271) (lf 7473126079240216) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 16519551049800) (lf 108227) (lf 108227)) (node (lf 32409244369) (lf 6486037360566280) (lf 32409244369) (lf 32409244369))) (node (node (lf 24872563349) (lf 14044996081728) (lf 24872563349) (lf 24872563349)) (node (lf 8740697631) (lf 8458289310373918) (lf 8740697631) (lf 8740697631)) (node (lf 6237280849675981850) (lf 14522662278152) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 16807942717) (lf 11427313110036) (lf 16807942717) (lf 16807942717))) (node (node (lf 7894515137982608) (lf 10464719286288) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 52792967) (lf 28487231528) (lf 52792967) (lf 52792967)) (node (lf 124651) (lf 29973575716) (lf 124651) (lf 124651)) (node (lf 218399) (lf 16381584137284) (lf 218399) (lf 218399)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b9d6a028844240891a24148bd2163488713984fe3e19df11fade0a7959b2678786f276f87ea221860277584e613f9df279b902731c9e668f884ce79a488731b888679b84fe7758c767998c463808ce1221cbce7829e566c99e1e1bc9dbe1008c7a77584e613e9df275a86b604984ae40d9186415858d1fac7ea79a90262219e6d409c6f276f84f21339df1221c7ea79a9e0a7959b2678786f276f84021339df213b84e675a9dd602886021109026461915e3ca8dba36047eb1fa906a79988867905d8f4098f2a461915e36048877829e566c99e1e1bc9dbe10084ca77c84ee1399d6a77580a21808466221a3da109506b7829e566c99e1e1bc9dbe1008e0e79086a21329df213b84e613c9d6a7759e6e02886021109026461906a763a392162630f110800a12b5e0b7909e0a8c39df1782c6f276f84ea450d14278263f301f805110dc5fe31e84358fbc1422ce63eb3148f118e4c7528e463e7341a3c18f8ce0e8f7cc423238ce18f5cb5628e4437100845e10d63cf2de8f118ebcb6a3c4630f1bc84ca76f5b2b2f284416c9c6f276f9b2679a84e27905b278eb9b2a0d19b256cae3ae1bc9dbe1b2a3cd6c9db266caa3c28c3509344590918c3e3d28eb9e4234386ba8c386f276f840213984f213b9dd679b9d6a31e80a28f58d663068c563109e5a799806e119842610ea3db45e90058f5de6e79586f276f8e0e15f9e66119875e3ca979d8f4c6f276fa3cf77c84ca79063cb3108d662fb8ce18f1cb7a2ce63c323488ea2ce63bf1199dd58eecf2a66b63b72338b398eccf2a36063af10786f276f9e4213284e277c9e6a8eac13234384b975dc7fe0144a2f1e98a121f047eb31486f276f805601b80667969d761ea8a2e1fa630f78286f276f91431359e41032c0ca115408f023a30d0d6d18645043570d6835601463a72dc8f113e1ccfe79b40173e180158e8c3561b54f8b3e285758e0c7aa1fac8e61fa504f1e98c3628487c51bcc4128e086f27828c5a79a84de7904feb467904d3e7cf9e3fa426339a82628e6cf9a4604f0f3c38b0e3c740c30308a958e5c7aa1fa637f423917f458917d78bcc82338517b467901d3e4cf9240950673418fcf3428b393e2d01e467903d114cc16014845230580523a782c619546f33e286f213d9e551bccf8a1bca3961a99e411bce37e8da9e5a3e59e723f39e2e104808210a8c4e3169e6679a8eb67909d762848c3678b87563bf8e6e45e8f9241986f18e5c4e677c63933ca87218e1c3461b54f8b3e29e723e5cc623e3c4128e04f8b77584123e28f8e8e19e653e3de423bd8fce78b8eb6308a37e75d847a31d8f8e332880e8e48e6e45f8f964238cc28e5a3998e7c7aa0248c661f8639b8e68dda79a639b36c8c5a3598d023709e6d8e5e37e75d88aa8e59e5a1e9806a1f1639737688e679a63932828a12796a38f1ea809231987e53e3cfce78b8eb630885fe795a37e75d913e3e3917639b8a0a2849e5a1ea809231987ea79088e679a84d213a9df13e2ddd68df9d763f39e2e8da9e5a1e98c3601a8a128e29e663ad8c7611ea38e39b8eea8e4901e3e2908244e87c633088aa36c8d2e35a9e698e4de2e11e8c763f5c40610d4f9b3e68fd58e3c47a31d840645c8f8a40784358e2c4128e1cc4e8e0c08210a637b40891a241445fb103847a17ea379763c216763637f0d99d8d8dec88600385918ddca6e19563732b2a36f2db8a39422d1864224fcf8da9e5a8dc80560229d7616d85d27879e72790840e08e8e3628482628db8fcd8dce36a796841210a85ce16d85d23068c5a75d9e1e79c9e4279a823a284840e38d8efe39a91728dbcf8a41385961ac86a277c84ea795636b10480923198429403d1864036367348814612e63633e491322f54d732d58ac62ec4d6b35a8bde35c635f10280a210e635b3eea35746b8fed8d4d73654b81766a0556719f866a1a09565565c6721a195958d3e34e893875e88e634f1d9877289a634b3d68f323d899a18cfceae8cf63470278c7610e6343605981239797f18cfcdda3bc9ad98cece463118e898cdcc163668d6533cccf259b96ee32c96e9429d16a42963332e48ad22758bb18cbc18e8c84cf333c968632b968133cccb632e973533bccf22f68ced8cac4721169dc18c9cb92266889624a63230ce83998bbcb968bb631f72b9caa2a5631b8c28dad8c5cee23b78c158c4c34e014488731d843d21ec88629988798c3c7aa28b8c5e1fa630b3458d122ce63072b683258c0c33e0d080518bfd11e334d1a64384ccf3348bc233362fb22388b58bdc8a224d62eb2b48b92269a2ea2c28bad8bccb961fd889626589298bbc7f624c62eb1fd8b9226989298b9cb9226f8b5a2eb51b73b68f1944ac89623b4fff0ba86d33fb91ae3f6432f3ff912a46d431b0cb8a6e0c646cf1b48b361b362e30ad834a0ea62df3118cdd8b6cbee2f6a2d70568d658b4cd4a3568c15371c3520e74ae33718dbe8a64a4327d8a422b88a1d8b3c33a0e762cb0a8837d8b1c12e04d8b39) (ReplayFast.packedGroup 6 0x1f0c7a61f047c71e987c5288c9f6288490f2e1890d287c9f62874a1727d8a150e2cb8e0e2437b2e383790e1cb8e0e14f2f2e28f2d245cb86245490b2e18909244cb86244442710084253ead1863ea514f4689175421d1a2421500b468900944dd1a245450bb45a90b93f1d16a3f150fb46590f9445d1964644e3b4698e3943fd1a643f50b346990b1441d1ae441507341c9165444d072453509741c9095436d1164364faf4458fad41bd16241b4fd34588fd1005d19e005510f46791553edd19e3ed4e3b45b8e392f5d1362f54aff4448afd442d10e2bf51074418afd43fd10a2bf4a5b43f8a59440d10229650fb43e8a5943dd0f6296654331d843f101843d94fc2a20dfcb8e0df653b2ad8ba72e08ba528ccaca2d98a318c8c33a0eb82aa0e7501f27e901d413c06a4135e572e69e558bdcb9a8c85dbf2e5a2f51f6c7aa1f647e71ea87e5395ca02395424b281824910ac41210a445710584552eecb922ee4bb72e48bb52eccb922ec4baf2e48bad28fc9fa28f4a3727e8a35229c7b222947df1ea87dd1f8c7aa1f8492b2e589292efcb922ef480b1eb880912ec41a12e492f2e5892d249cb9624949332e5893124dcb9624d46f31bc9dbd16cc41e16c43a72e683a58b3cb9a8b3439b2e68399371cb9a371439f2e6839d0e8cb9a0e8651b2b4a5191cec3b61ce63ab106a3a98d9c41a8d962e72b4a2e58b8cb9a8b8643f2d88b920f9a43d0eacb9a0ea65370cd86f694065331fe8a95903c37a2be890d409cab62e082ea903902594bcf1e93e652b01c810d089c2260474a3b2db89fa0a48a39949cc8633a4f1f3538e823c76523914826e0a2a51f0528051946cb922d689be2ec64232e4a421945c7f28be883a41dd07642c65133138ce5063d0e220d4183060818e014650f2bf909a46b9105942c896941cb5a26688ed940cb8e0a6837d93fcfe20ba64fb3b58ed230564f72c4a4f32cd8f19428d19642864eb353a4e90f3cb5e0f364ef1d2869993acd4230564e72d7a45d40ecb9240e43cf2e483ce90f64db039a4d9938cd2a3c5643b2b3a439937c2ee4264a1b27d8a19936e4b207890a24658fc1935c7f220f64d30bb8fb9933cc5a3c364cb10485e1931c7ba20d64b7178a4b6179643b3a1a439930cc4230564bf0a682e192ec0de0ba62cb2e3871e8b264b7022842941fc83e4298fe53f2d07e3f250c33f88fc10bbd1ae43042db0bb8a4a0b664732d78b920f1a47128cc9fa28c4f8727e8f8592cccba2ae80e61fc895620f64af3a08f1990ec9fa2daa43992acb723c564a726aa2ed2a2ce7a305464f2a38a8a19364a315f8795927ce5a3c3649b2258b39192c5f218685ed191c6462a48649925cace0c864932c38b121b54a3b3a18a39923c2b21a3a48b09e8321921cb9291c64832e4a43d91fc5861e8637327ea37191ec9f61ee8a1591dc072058505f46b905d91ccad62ed5b272db9b2591bcb7a0d19e6e91ac5d60dc64670d1a451918c7f243cd1ae43c8a598dbc9fa8db645f2e489d22b48bad916c24e0dc645709ea4532de8371433d16a433644f03882e98ebce868eb644b2a2887d911c6960c664431a587a190fc9de2ee643b0a18a3916be31616b64371ca87911cec33a1ce64332808b3916bc7421b586da16b827590bc1a2014642b3b48f11909c9ba24c64232d689c62eb641f03882dd3c2cd423b58f09905cb9a905641b2ab89822e964171cc8dc58f5c9fa8f5500341f9001904cb363c450634659061903d1223f8d1963f8640b2de9e6f3b68f113fbde6e3fb640727e8b6628e640327e8a3928cc7ca28c63ff3108d618fedfc61db9f998fdc9fa28c63d30f98bb544cc6d20b841230a69131047c11e00681218e4cb5e3c4637b03888398cbc59a1b3630f2de8f1579cc59a1b55e6f46b91191cecb9a1ce82c20e75e570afa32d787c3de2d8837146ad1ae46a5e0b3b69dd72dc8d563c55d6b16f86d56cac27a0dc5b2709f837109dc4b6305426b09d826a01451431fd888144ccb8e1bf83360df50e721090e34389077469909d41ad196439505b43891a63fc50570ac8321414c176078503b2d78bb540dcfee46b907535ccb9235c50272ad8ba5407caca2db8a353e1cb661f28a352f4c6822b082e9221c0f61fad01e4678fa1163cca23278a95032c41632880c9004c6f276f801245044af3108ce1110cc4235940137829e566c99e1e3e19b2678787ea79c8e361bc9dbe30e84021109df21639dd613f84fa2219e6e75a812612b9036461905644c859600490262f5458f1109df26c99e1e1fa9e7238d86f276f9e0a7958402180858e416916240a903a2f49d6a1429e6e33f8c7a8c34bd304980a26ca84ad110db2678787ea79c8e361bc9dbe7829e5610084ee13984f275a9dd679b86020288c7a163a37a11047eb1bc9dbe2f487ea3068c3e30c8c2a7969e6a7998e0e8f48d0e2398d652f4cbd279b84f28f44bd36c99e1e7829e562f48f871a89e412f4c6f276f84022219dd62f29b267879e0a795860233f9df2)) (q (ReplayFast.packedGroup 6 0x132a1697d8dd927d884627d2680b17c824216c680707c821e24a6803119847281967ff37c84ad9fec8de27a67f7857a06a132a1f19fce7f29fda0ca137a0a59fdc4d6136a2719fce06a88384e287c67ef31684299facfca44b66ef2a7a6ed9f9c99a2eb67e30fd90399f7e6da33867db11fa01d9f5cc863a84913244a7d32ba8ba59eec3b61e7671b2dba3f590be71a447428f9e8a7ba8b3833a0e8828e0afa42d228c8a201467cf24c892e2a38b320ea4f872b28f859f2cd0a22967c72b288819f0c24a01467bf01f808628d41839e881818c4cd9e14f418306083a79e883a60e882be8c44187061819201467bb2dba2ce9e8833a29b82be0e88a3604a808601467b72608a419d5c7ba1fc8b3e9d567b32cb88ed9ebc3520e867ab29b8a8e21f651f054a51d955c3b6955654f0d2a54d9e9c7320e867a30ada2cd9e7c33a0dc679b0f8879d9e5c3e2954679369f817654a678f3d396499e2ccc603da7873eb91499e0c88e244677f3d18f72594677b5918f4258e67775478f4254a67733b686d5960c2be960559725a888e1fc95959dbc19a0e8674b2d6a7499dacaa62ae95e59d9c73e06683a59d8d9fe3cc99f99d7e75e3cc8f4254c675f5508f5a54d675b01ca5e1918cb8691867578bea67242da7534288eae20d67072d6a7059d3cad22758bbd296cb861fc8a599d2c9ca2ee674706e83a19d0c0d221d673f2ff8d6599dcb4a1eea6759cec1c67a867371fca735965e5966478f4664065973cc8f5e641481f2079905589c4be13684d6868519b13284ce880518f3d09905207c7125cc48172ac96250b9c9f620590de43b8cd243c8f9e46382e62078ec144cc29a44ca501462c19e08c4a430389025288cb4a223818e376a595205c9f62908a2246282e63f68f9e43c919a205518b206882e43c918a3b06737038a5f9241c38a2418f2d589caa62b096259cccb4a287672f218884a2a5672b3228c862a5671f9c789299c9e7269c88ab22b08aba57a67272a78aaa2a895e99c8d62e2ad9a9d9c7c532249671b42c88bd9b6cc469b667173dc973d9c4cd5605842e30a782e1286c7ba286670f1eea6719c2c9b22ee67072718bb99c0c3ea2ee47d31f4828e40766ff3a08f0d9becd5644a66f7166a4919bccd7638766ef3fba6999bacb7235588ed9b9c01e04466e32a8a5959b7c13e01466db3108f0d9b5ce122eb66d326c8da238a66cf97689159b2cb0a2eb66ab1a2a6a99b0ceda9b066c71a1a4b99b0e40a1cb83461b585be9a866bf368a6bb267892d9adc0b294a66b31ec8b399abcc623a248172058ec19aac57e9a9c7361e566a315fa69f1cb87959a6cb3e2e966971e5854e07966931caa68f0d18eda79c668b03786864094bd72f590921ef660f05da60e244668705d8379980c33698063e72268b7623b835e8f96683425901999fcc561f8667b05d919599dca1696388c599ccb4a8bea58e285666f44190ad986e61a0de666b1fd8925999c88e441666335589ce38b665f02187dd996ca920c86657021a65331787e5993c1760e0664b1fc8909991c19601466430ea81a306881ae014663f2dea4f393ca45198ecb768c08371977c7f2977512b267912998dca662a3832598cce5a902662f319a39598ac9762e9662705d81d9988cda2249633b177a33a17c661f35d8e19986ca562436617021a395938e4e222f66131c4833694f660f2be8379982cd0235951a32b191a1981ceda3c550e71ee8b4a4398a19980c71a94065ff02187e197ec29a05d82de96bcfe296b41b306ca2f597dc12a05865a326aa5a195dc9d295d65f31fc817696b90a220f65ef2b48bb597aca560ba65e701e8111974c3463b6a5d1978c0aa04465df05d9175976d0ce3fe65d793e8b39974cf163c48b3a3148d0a35965cf2378161972cd2a23165c72d7a4e63559dd63c78b2e23b80861f94e9b3178f0d395ce9a1688e55970c4b21b665bf8b18161296ca5a429883d96ec89e364892596dcb6291765b30d483a995cd0e228542bb0aea57196bcff6432917596ac072058802e04465a72b28a39968c7f624a51971fc890d0b1c2c6465659f8e58c563178f19966e3560de65971ee8a1a964c8b2963d0ba43a418f2d287ba0638a19962c2923a2658742ca2f941dc83641d88b1458cb6245865830ad805195fca6e8bd657b1ee9ff995dcad22ef6573167824995bcc5e1f8656b2258925959cb5e2ee65632d88bb9957c88e243655b2be890d955c33a91465530d18371953c2b6092654b28fa39e17c65472d7a4db2b48bad909cc4a1f8641b2d58ac62eb640f32b88418f4cd1a12e63473af8841242c88e242633716686458cacb5a2eb559735e890946bcc4a1f651a71fd8871468cb562ed519f02d8a95465c2ba01451932518d2e461c8b224282ee42b51772e1a40d45bcd028cd516b255a4d9459cb969094b832e0a419458cb928f4515719f9595454c46e8ca459311fa3450e0cb8e0e044331018431103c40e1644597103859510ec40610e47bf1e987bd) (ReplayFast.packedGroup 6 0x3c58f128eb8f1e8e08df21748e7621da89a9c9a9a2305927a4a1927e4a592729d59289a68d2a23d29299a57c41a12e8c0201468c312f9bfda14c752194a8b62c78b1a2c0a8c173dcb9a1d4a8ca1d386521a38b1e2c68b0273da852085a8b6a30e46a3c468532e68752a32874e194868e73d861ea3581ee056a8b62c68b023c58f123a0a3aa3598d0214f5cf71d48b922e6858a0ffa8d56ebdbb66e784ca6e44653194a8cd1dbdd2272884da6ff46531db8b1a2c09bae73d8752a3286522c68b02a568216a1485ca3c4a95d73dcb9a1d4a8ca1d38652168850613d876e29f8a823299cf6a30841e1d48b1a2e48a862e68b022988f121728c52a1482160ff858a0c98d56350807205880463055cf71db8b1a2c09baf3c5a8c11dbc752a328b1a2c09cf61db865213d9bae6fb808210a85c63168f1aa575bafa32875273d876e19486f68e29bad73de8ce2e68752a328b1a2e48a862c08a6213d82160ffa8da162832601c9c3770d8e0e9fb9bed70dcf16a575bef6fb9c36704845e7115c3711e84926f55bef70d9cf61199beda32e8caa68a9ada6de95a3c5a8b5a6be9ae74ea3aa71a84ca701a9b3020a7eda6bc4d21389c6a701a9ab04ca9a712e80822f78429a68c75ea32e8ca1d48b922e69d02a388552728a96a1a39bb608583fda32c752a259d022e486e2a326967a5984256ebcb9a6ee9b926eb874e11786326e5699f3de9905a66e3e2a22a95a07c8549a65c51a1b769932e48b9a0c282220ff698ba628f4aa63cf56601698b2e4980e3de9821a30e8c23d58f6e6096987a368325a60c4ea1b7697f0cda501a5ecaba9d56977313a97301d8429194ca822a18b9a194696f4439139a5ae96a740877273b696b1d7876673969673eb9015339cce6a58cbee359695f1d4a8b5a56ce0e162695723f94f9a54db1e1219bfda40e9026cb84867046903122a901a53cc9a11568efa43a8ed080cb962e4886a08089ed6c4db12a539be61239b09a53c49a1209af56c4dc9a6fb84866c4591f21a811560de59664556a72e696a660d991e1c796bd5a9cb9a5a9989a1c497495a9c71a1c596a5a52d3c6a51d3d63d193a1a50e59662b68df3ce998da33e8dea33693f29f8a861118192033693b09e8325a4dd32a4c38f464c7444f2fd844e01469336f99b0a1259cbda4bcc8e115692b29f8a623238e0a21d8ce9a49c0b202a853da48e922a2dcb92a2da8fe3db8f3e6b469232c68b023c4691f5b487ba5b1691b50b86fe523691705d9b35a38cb9aa38a916a31a8bba2e96e5a45e8e22e69696613982b1c69829a44e9127269be61179c31a44e9126f5848270d691311a845a6fb690f323a90b02c8455a41c20a0ff69031289af5a3fcb92a3fa8b66b98f566b368ff2e4a8fb66b99923d199a5a3ddb966e484626bb687b2a08a86a1e68f317487a179cde7270c9b0a1189be579cde72116846e6bd5e736be84866f55d572c78b1a79c5bd36ed8ef66f45d2f7559d2e3bc9d21755cefa3bd9d55a26e89aa3c9bd61229c45a3cc4721169c11a26dbe672f846670c686fa268f3aa1b689b6078f4660256676018f3a60856632e6868a599a89a598871a5d968efa228545a3ae3daa2768e735e895a6f3822e75168e32e6a8e25a4c70e1c287025a468e32e6a8e260e86fe5aa68e32e686fa1c196c1a37c7721dd9c99a36cb922e6827a0ff68d76ed87766e968d36ed87726eb476f6ed9ba61db9bada33dce61de9ca1a32d7723d59779a25cb9aa258b9aa32966a1c6979da32cb9a1bf87025a368c71c787165ab68c32e4980a3cf980da2fd79a5e78f3a5e36887027a885a2ec71262d46531d384f619468b72e48f4aa2ccf7a3d89ad5a2acb962e6812aa2a68af2e48b9a6ee9b2273b830a0ff68ab07aa855a29cdcaa28cc72331689f028a885a26cb9a1c587125a3569b2e58b9aa2697161c59699a26cb961c6871261b4e3b38e90f5a1dc71a59856672e69666a1d9779a25d76a599a8931c39779a23d9a26678f3a662688b3208b963408df236b688731e8439a20c12a06f687f0288c7610e5ac73d19ac5a1ec68a19568771c7974da1cd11a9a6ca9e9a6686f3cc9805a1ad45a5128f3a515686751694363d29451a18c43aa17ccc6a16d11240c685702a81bda14cb1e2c08371a13e84e73d9c9a1229beda13e84e72f84926f9684f120849e704684b122849677f6847216a39d9dbc73e9db68431fc894e243676f0f2a76da0ee83a66f894e68559b325c99b1a0fc94625499b966cc95a25f99b1a0ec94225999cda0dcd9a2008925a0ccb66225899e35487d623b65d72dca5d5a0bc85e312807a1f9682b0f7a575989c94a98966772a8a675a09ca462958ba63fb837da08c5b217b681f0f686961e6681b09f8a35a05e816826a03611d9dc1a05e816117848e776681778c846284a516b05d91699e6c5869e64e9b3158e999d5c9669d567db9f6848a11c84a276867db9f684961199dc99f6e7da76a6813a03a19e82c84be87f680fa0384c2135a059a03e076))) (q (q (ReplayFast.packedGroup 6 0x6e746ab11e845e11d9d36701a9766c844ab080865212a86aa13a9b62a2d89030859bb91aac4aa19486aaa2d881f6dc9b451aacb9665c8b922df999512ac6520808b1e2c68b0214084ee71a9d021b684ca62d9c061ac86ea73699ae1718f11080c6522c78b1a2a08a862c086f612a82021aa881e24084ee1b69c62a3898b6a25865619686ea16d85be66b9bde3c681f2a2aa95a6be490319482022e586aa65c8b926658b9a5b984aa1538b022988902518969a52c895e6379b6aa3681320778fc6449a69a661a7be28d88d6058569b51882166cd546319482021aa8b9665c8b92665a8b62dfc582668895a085821e6ef490319484aa08086aa6d1a8b60859b9d207cb9665c84fe13e84e66d19c8ea2d88fe6e7822e71d46ab08086aa2e68b9219496d63d196dd1aac2021bd86522e4871a1aa9d56a3246ab1c786f62e58b1e2c6a8e260f86da13c84ee1aa9846160946205d8f2a6dd46ab2e4871e6108b9660f8d7a2569bce6dd9d4605d822e518420312a86f615f881e5d382021aaa87a240871a1c79bc9240c57e5c346af1a5a4891aac4fe1398f2a72342035d3881e15f857a12a8b962df8b9a298820213f84fa1399c626ba9c8e6d1a8e65b097161aa86ae1ba890223f974a28e97222cf90fe447a699080c57e15e86f6a1e975a5a69b3e25798de1e3986615f84ee71d9c5a70a85fe5d9847611e9b020809c7d6cfd48e1c49471637e91613b9b9d5a6cb965a698ed5d6cb9a637574f207857e2e6974e5d698df5cf8b9a70f575b5d6974e2c78b1a1bd86da13984ee1b59d56207857e15e8b02619878e16fa91679b9bd25505867619988e3dc9895619e8e66cf85fe6d5575b5d3881e15fa8755d3cb1e2c686f61b684ee13c9d56207857e15e970e1c78b963ca8f4e6dd986a05d94695c3cf4e2e68f465cd481f15f857a12a86f62c78b1a2e48b9a2079d561b684f213b84e65c3974e5c98f425ca574f2e58b921c79876619946635e81766dd570f2e58b922e6973254a9a7e62081766cf85fe6d5878e6cd481f15e86f62e58b922e6970e5cc952a2079a7e6208176a1e84fa1399b455c3c57e1bd8b962e48b9a5d396b65c9970e1c58d7a5a7a87a13f84e6723574f15f857a1bd8b962e4871a1c7947e63e98de60b8d7a05da87a13f84fa6dd44ab1bd8b962c78b1a2e484aa1b69bd615e857e5d386a65d6a3da641947e637871e05d982e6d79b718f6cb1e2c686f612a86da6f5857e5d386a68f699129e4cf7264663db5d38b1e2c686f612a86da6f5857a15f86a65d6a3da6dca7923d394819e4cb9605d8f4e63863db1c7857e1bd84faa1e9bcb3d398316e4c4ca1349b92a6c9bc9739cb962e4a7f96d7c4faa1e575b2e48b9a5b096ba3d396b55d3dbd68f6975a6d79bd615f857a2e58b92739974ea14a792a39e87605d9536a35cf7254f68772e59a8a3dc9a91a14c57e2e48b9a5cf973270fcf725d1574f6f58b1e2c686f612a86da5d384fe3ca9d2559dcb962e6968235e96755d3c6f62e6a87a70f85fea35a8765d3575b6f5857e1bd8b9614284fa749a87a70fa85273985fea35975e5d98d7a5d668d711d845e11e9b1e6ffa97674468536f5a3db1e39bb56f5cb1e2c686f612a86da1948a822a1a8e2a25a3da195865a16da852152a8d6a2a9bd5a35c4aa13284d2706a99aa2a9af5a14cb1e2c686f612a86da2e4a8521a9a8cf62da8cb6298f4662b685370f9bfe4a58466a229d118f6c6522c78b1a1bd84aa1b684fe13e9b72a1486a6749a3da3caa8b72e58b9a5b9997205d94b18f6cb96160a8b68f69971a2dcb962e6871a5b38d7a5b668532e58b922e698b65ab98a6628817651d8582a3998a96dcdb5e13284d26cea9b26dc63db23f9bb608b9d09721cb92711e86e6095c376b09ada704cf3a6b7527b09b8051194c652a34865249ea8cd6e9cb1e2c69aef107841a1b7527b19487522e48a862e68a6208583fea36927a0c952974a59c621339d214a5c4ca1389c8549ed27a1d48652a5a84f616280722c68b0270d4d273498c1549cdba66ed84d66e445931018591194d27a4a59272194820e0859aed6f5db1e6ff846270f465349c86526f5865249c87526e5927a4a58b1a2c0a992a6d9af56f0e3da1095b972c78b1a16d9b2d6bbdb966bba8f611fa38a6f05bd72c78b1a2c0837216e9b2fa6086d56bddafa6f59c1211f9af56bedc466be84666cb5c471188496711675713986d99c9c20e9ad5cf702c810d49cd2724a5c6524a185be1d4a9214a2e902a4c52872c78b1a1b5850e1b7527f72d84d6742527349c80720209e7249ecb92a6252731d4a8b649c86521d48b1e2c68a7e2e48a862c08f12a3585d616f824a1b586de10681321d0851a1a6830a03380524a8928e3d1929949cc55270c86521d48b1e2c68b02a2d8f12a3585d216f9be61b584626c2830a1d08699194c752a2d87522e6a8ca194874e1879cf62e4868ea1483fe07b85820d98152052820aa4f8b1e0aea95e14f8d96367815a0868b962c68a7e2c08a62) (ReplayFast.packedGroup 6 0x449c97623191269a65c071ea8b6e28dc29228d5bef6fb8f6e3d7931d6fbd3223de93c56f9e3fa1d5875a7e45bdf0f8857a1e85bd73d193bd6f3c3e209e831a08387a14d6dbce4d68d364ed5bd30f692896f3cd3a34c93516cdcb6e6cd5bcb1ea87b29415bbf2b18b568fd5bbb1ec87ae26d819e24a5bb71ea87ae2fd8be62b489d633888716ebcee62ce5ba72de82923a1a4f16e7cb966ba5b973008be68b55b933c48b360dc5b0b2cd8f15042c9da04251539f69b0a454a0361219dd96e0c0de4095b732cd8b0e0f883716dac9ce6ce46bf1af8b396d8c96e99d5b5f1cd879d6bacb7a1ec89fe6ba5b573b68b396d3c71a9935b472679b3b1ea87b29ba5b372b3a8196c8cb42250888e90ba699449d0ba449410b1ea87ae0428ada21d5b136c48f7a3d593cd6c4d31e3d193296c2e7da783a076118a111619cc165c398663d393ce3055b032db8a356bee6ee0df5af72de9aeb3b683462ce5867305970e4e7583f0b28a955d3c72e1e7570f3dc8f424e953074bf87ba4c1569b04c84b9598c9b60f98bb9469c9aa46954632d58a354a9cc823448c154a2cb629215287173837149fc7e623b44ab12a8192080876e2df8b021e54b7f2df927e71884d66f7527f130a8c12dfdca26f984ca7134b031cba3a912ac19208084aa1e1927112acb022c684aa06482022df8f1216f8b1e51886d65984b7f2e4a86e72198223d7980d12ac19208084aaa44a89a79c876ea229272a2a87861514903a549ca112ac192080876e12a868a6c4a84e1cda8aaa229d56194e3aa15044ab080876e19489024a28c8e11584aa2a0c01a00b8161240c192080807202ca90e0438696a134653080876e0648a7e2988652240807208480b2a438456a138bda2fb8c9a1a5811a21c88e638a8d65240c2024a28c8e11580be08c8e0a12b476f1db890213584e273149036f984de70646530f8819112acc8e31084ae239a929064c20212a983e5a69ba60648a8219492720829e724a2a9524a18c8e13084d613785aa1159bde706803a12da4c1194c6520648a8215594b22e489012a0c6522e4881f5e7978e3d19795064c20219484aa2e59ca26f984ca1389c4e7318192143851a1479c326d39cce31e80a22079b0a79c805e5e7978610e8d7a23f90225e4927e4028e0a1098c2a72f481f080865212a9be672884ca71381921479cce1469b4e2e58b9a207966a5e1817623f9436084927d207c20212a9be672884ca7138192143a9122df9271064c20219484aa6f99ca21329c4e04c84e2731983e5a684b66e98b1e2c686d651885a616a92a62078a820548052064970ea3b80b2a26570f79ca932113a4c12a0cb9a2a0979d207c20219484aa518983e5a68b1a2c786d66f99ca21389cc62e6970e619a8da207974ea2aa8ee6d3a84ea2d8a8359a871e5d4481f6e0865229f8a822a18b0229885be9009cd22078a128c798df0218c568e0586708084aa5c38b1e2c0986616e8371619ca86298a48960fc20212a98667289be613284e2713983e731586712a98666ff84c21379bde60f9c19619c20212a84d612f876e718983f8ea8742755575b25b992d5d3ca86298a9860ca570f2e48b9a0ff92715a6cb9a1d3a8e251852a72e6932a490871e4a954637019d021359ca549fd27e70352973678d963054b7f2e48b9a0c2a905207cb921aad98665d8f4665f44ab020842a3168b022c68f163189d2ea3f420312a820213a85061aa881e160857a5c39d2672384d2a6c9d4d207c2025188b9a194881e1aa8b1a2c0808210a8c5a3188f1a74b96e1207c20213a8502194881e1aa84aa2e58b1a2e48b022df8176658808210a8c5a3188f1a3ce996d2dfc4aa2e48652240d4a23d194a91aac20213a86aa1e29bad1aac20214184ea12a86aa5c3820213a8502194881e240929614186aa12a8b962e48e122df88fe65896773d199692dfdc761329d09240c20213a850619486aa14084f62e59bde6ff9b3a1349c1a2408e123839c0e23f97866bd9beea648b7d240c20213a850660f86ab7499c8e1329c21080c6aa19496760808b965d384ee6d8975a240969a1608e125269d32072a8ad60fd70e12a49035d6820259d974e13b9b6213c9d3e23f9d323848902162575b08086aa73b9d0274e84e2a6b9b9670146ab19496760808b9a5a685825d3975a13b84e66d89c421aa966a05d94355a6d67612a82025a6970e74f575b19496760808b965d3978613986aa710570f1948b962e4970e3d18f42662570f6668d7a65a569b13c974d59dc4aa080857e5c3969a73b96761aa9c42139974d59dd6765d384f274f570f15f857a08084aa5d384f213b84e674f9b62710970e2e58b925d681765f78f4e5f8575b5108d7a513574f7408b1e2c6983d5c3c6aa73b969b1e39bb912ac2022c78b1a12a969a740970e1e39cee5d3975a60fc6daa6b575b73b857e15e8b9213b84e66d89c42a3986aa603574f7408b1e2c68b9a5a386aaa6ba756710570f0809bba5a6c4aa518c78a13a9bb62dfdb92)) (q (ReplayFast.packedGroup 6 0x334a9da3968f0e34a88b9409cf7a3d1998627d98b60cd829a3d799ae2de93266c48f726688b422ac8b9e2e389daa978f1ea9d997222389422e99026446911e03491063348ec68f38f16350aa71a9dc7f6a876a733968e767258c161edaa6f3358879a9ac0ea409614f799a0da118a14da99ccba935432f0cb8389970c3569708051a98cc568e55aef0d19aeda97c6865e3aa5b3d1979da95c4ce7dd6a53017aa4f30c8425a92d07240c68931bfa891a91cfeea5f47070a887060e16a434028425a8fc41e1058659a8ec4de22f56ab1c396a9a8dc6fe1c398d1920cb5e9206a3311ba885a8bc7561d89f9595cc15295c6a2b059a2f1a89dbe67f56a23107841a1b35ba705682923a1a84a6e96a1f0678da24596a1b1fc893e20e6a1702f8455a84c29a3ff8379a83c0aa014431b54594ce1ee94e90a0c2820c66a0b8d681e1a60e9820e05d3b2db9d39a81c552157856251350571a39055776cb627766a030cd9b4da7fc1660e069fb2d8a551a7de2c6229692b1eea92a99269f305d9e9d992c93e99269ef1f29b35a7aca722ce69e7a7999be32e97c9a79ccb232b97a1a1dc9caa1d67bf1eda7bda78c9da38b582b1c79829a77c34674c692ba4a9c95a76c7ba72569af223a9ada75d76e32c98c5725caa62d28a156d4dcf272581ce6d465333a7a531976c176223a5d91f6cc561f669d31fb90f9a73ce8239d8c15a61c9b290664c725aa4c542fc97a42fa985a57cad2a5769cb368892d976c386976a9ada71c6daa70cd2222969bf252a2f9a6ee3162ce417305c8015a6dc17607769af252890da68c96e223a6798f5cac68f55d771eb9d75a66c96e07950bf0778fca42f69933b686da12d8d65963cfba07748c396388c1a62c7b651867bf093946195bcac69efa56d94de35694d698725e8d3622f69838d681dd293cb8e2238176252a22e0de8a4ea5ad0fe3fc695f2698bada56cc4233769532239e71a4fc5f23149c199e0c1760dea5da9e0693326ba2eda4ad0ce43a490b22382ee4418a4e2425907a4a98a61c39905a4ac6fe1c69995a48c58e11569132f98bf633869072fd8c0a3a8a4c16ebcc0a30087b26eb69032f98bf633768ff1a59bcda3dc57e1e868ef039896e32e90e5a39cbea2fe8ce198bd57e03993f1024c09298b510b43e9109a36ce9a1f668cb0fa87a1a31c3462de9d6b3b6a46e1e19d6a79b652300b83429485d4f0938e5a75368c321a8ced462c9ae4626733334a731a02e80a17868b72f78be23b9684b2db8a3e8dca84a97f68af2fa8c0635968ab8aaa222135a0e995bcac68f5a56e518689b0d88b399cfcbe29cf48c734384b922ec8ba2ba88c5a25e8961c687126206897641871e60b6427215a425a22c7361e4687b3908ee5a1dc9b62295b3f05d890d517db3e1c6871e517686f02a810da14cbde2ff8e89985cc5e985684f0a6a68518dc63a18d8a95993cb6e174a64d298ca622ce684b3148c5628f55af1ba95ad991c132058418b062a645a0fcb6e993e372993683b3148e89a06cff63f89cd19ffc80624d67fb34aa6759f9c13e15167e32db8a3d9f6c96625d93e591fc3e291f637729aa3750aec33e0ae67af523817663b676b15f879d9d9cd3a22f6757197a4a1795c9aa795423f0cea2ce0e8812a08f67231128ca5911c3da09ea4459bbcada01c8792195820e9bac0b204566c724b89361fd89f1996d44e03897b1993e39e28f663f10485dd972c9665315d572b39d5595ce302948654b0b581d9941cb7a0a48e86952583b32b8cb250e56ab1c186fe60e56935a496aa5b064f32b489a6450622f22381760dea5da243622b43081e51b4c6fe0a6a97e1b48bd185bc7428cd4a372d88ac628d4a3b2b18a397aee07a466a16d7abdee27ab84ca7ae617b85ea1b288b86b289c617b88aa1a21a8a17988ac6b61a9a229930c7ae27f8a95922c4ea1398655921cbde2fb8ce990bc2a609264032978a7a0c863fb29aa6598fce1f68828a127c35f1f7c7a266284a2755aac6fe5aa63db02aa38301c81158dbdb362db8ace7558c5e9ef87e18c7c33e10785b2302a3018b5c97a25c894653d5e7327d8b4a43f483795c8835795cda299a431f17c85de39185b106ac1aa76f41030ab81020c75ddb0d19b29755c27e8db5d4f972a63d751c7469eb4dc71d18dc574fe45209ba3f174ec2920dc5d37368a2ed74ce46601f9d2f3b686da12c8161749c7429a35cdb2d88ac60a4a401286c2c21d2a2cd0afcb4a286423f0af823e01456ab1be87025aa5cd32b0a6c5439caa2439418f2a8818d3b0cac23b05ccf3438d65113c416113470b1c2a8c5731d9b2a0e5ca7256a83d723c492a12519b12f9199721c8169c856632d8966171fcc829ff5c6b2d6a7e5718cac29da5c5b0f2a7650f0c2aa0f05c4f2d89c21518cac6518528b0f79289710cad69f85c3f0ec9e5570cceda8eb48a324c892e20188a170ac33a0eb83710f0c3c29055c230f9a331461c88e46151932238b524645c1b17c85de3918e893b0ce9219d8ec1) (ReplayFast.packedGroup 6 0x6568f0e396a36ea76998548ccb2e2d0932634a8f023539d5693e9986a0d9126445c7ba26a993d3b0cab22d08ba644790b22d08b7a3c58f1234a8e5a22f88ba22287b66cd998699d993e2b689aa1fda66a71f88712e8cf7a1948f4662d83360f594b20dd8b9e0ff8ab2257817698a995a2e8912e3f281de155979d2e8c95e3d18f7a9a699866cd87ca64f895e3d18f7a2ac8ba62baa84243290a292c979d290cffa8d590ce446a7d2243490b2e5a83690c48fb16f8795194ca8a9b08a8a2de83d63d188fa24291fe47e95062e58ba20f683d63d1890a50188fa541948e47e91fe2a28b7a2ac94ee2d086522cb8a4224ea83694b4a430a68ba6446a35615f9e56a5f94d21bd8796516865ea9a46530f58f4624294ee2d083da50188fa54191fa47f8a8a2de8ab23c58f123538d42194893a25994d239d916e3058cd615f8e29194c29a52383362e9911a8d5857e368a97e0de86f60598651242c8fa2a283da2de8f4624295be4bb92f263b8b962908ba33559dd6225899e44a8b262cd9379290c29a3d198da2d08976a9c490b23e8a8a0f68b7a3d18ab20cd8ec22c98b1a2cb8b363b5890a3558f0e396815e053836612e92320a6911624e8ba226088ee1ed8e9a2908a1643790ee8d58f9e0dea50207286f69d582e9290db3a290a83697593463e1939148ccd56588923648c899e44a937ba0d8e9a97551172cd8b2e0cd829a44581669af937a4df857e517a612940986e1bd82c6928853618684469f0545f3fd8fe273497ed445c29a355837a3fea3563f1911a07781da9a6854e0388a4241fc99e39fcda23894a436758f8669b490b4458ec22cb890a0598a42588923648c857e3688936200a4fa353a6da3874a430cd8ab20a68e7e94086f641f8b429a297ee968a4a25ef865e290507f688a5a236899c624d97d60388cba1fb907e734490b3b08b2e0cd8ab2242960e5888b422e9911a448a356428837a2959e5657e95920398cba20f490b2ac829a24283793b0ddd63b0911724e89762609a2258399c6445816674d51170a683360de8ff63f89cd25f54ec32de8f163509dd60cd91160598ec2984945e568962215f8da21cd8b96150a36612e89360d0a9e9568ea7e940545f61895a22d0829a9a29765445c3363b0a6120de83820a686f661595a13b0ddd639fcab2242e3564468ba69a68b42a9748fb2a283da2de83d63d18ab22e38ec252394060cd829a4458ec62cb890a53b8d563c38e5a0d98e7e24e8ba225388ee53487b63e1951a27d8a16437a35644188fa0de4e7f0a6948e0cd8e865469afa1bd9856517490b3b1829a0cd91fa47f8b8e2d0888e2508ba6446911e8d5890a79c857e984837a9408d76546947205986f6151844a93e8d4e39f8f0d445c33677594ee2d089422e9911a8d5a612940aa7e51c4ec32a283da3d1895e05d8ec256f829aaa191160de8aeea9c6a870a6895e6368b42a9ce68a5de4ec305d8a8a0f68f460cdaa723558f0e3968ec24458382a9fc6f6615c68a9285117355895e2ac8ff63fea3562448fe24338fc64468d760778ba61538aea389890ea1089c229595fa73497bd3b0c33605d8f463b0a6120de829a5684ec32578f462ac8ff63fea35624491164338fc64468d760778ba61538aea3898e1ea1089c232a98563b095f9a9ccab20cda62a05d895e583829a0dea356446a69aa97e84a68d662b2578b422e9911a8d582eeaa14a8b3d18f723d78a8a6b853d32d0a6292a2c3d63d18f7a3d78a8a55099ae0f6965e0a6aa726a593d26978b4225daa7d4f4cb963d78f464f593d20d18b76225899ea0daa7a6828982a978fe2448a69a6af89faa6ee832a6e6a7b2678896a0d8b961fda5ba90c8d521f3912990ccc168c5a431a9cc95e0a68f5e3d1aa722bbaa7d409caee2e94a8b0f58f463d790260f68a8a2d0aa79aa1c88e986c1769866a7b550965e25d829aa9f4a8b40983da0f58f463d78ab22e79542597a596697829a0cd8b76a9eaa86a9c9a96225899ea0ca836aa09a0a0388a8a3fda9cb0de8166a724a8b4f593d24288fe20ba82de3af824e20f88421fb87b696e8a8a28f6a730a68f463d78176a9c8379aa1c982682aa830d98f85a9ecf460f68f5e597829a0f595426af8b3ea9eaa7f9a29825a9ecf463d7895e2609a96682aa772259e55a9ccff63f8aa5f73498256c8c37a9838aee0bb911a94e49133fea356433911a24450273d18f7a3d799ad0f5cf5e0f583e23de8f4666b43d70f583e2a974f1f34a9b210f5c8aaa1283d63de83e23d195e2409984e0a693266c48f726688b7a6618f1ea9c8b2e3b6a4fa62d83361c49afa24e8942a0d9971a9ccf460f88f7a3dc99a26618b7a3c793266c488aa8f38f1639d8d2a3508c1607b9b2265c916e459c80245950270f89026a9748f723d90f9a97cf463de815a65650270f883d63d18f7a57890263d78f463de9d2666b50273d18f7a3d799ae22a9026a12ce860a4a84a3c350273d78f463de99ae2d08ab2661902664f89661ee8ba644790b2)))) (q (q (q (ReplayFast.packedGroup 6 0x5d895e98789111f4cd561f4912a3a687e51f4e35644687d2260937a6be9a651f4d9de674895e9a642733ce92e21c68ece0cd83762e781c20ff83d62e393ba96893c20a68ab69808ff23fda3563f8911a2949a0227082726adaa8e27da69a43f895e22287cb795aa9509cc7ca1f48f862b2814e093827275da7420b74a5340091ba8d5911a3fd8fe24288ab60a683d64ee8f3a2a28b762e389820388b820b78ae6aa3824e4deaa962678e7a9018a3e29987b695a883a35d8a523cb4e7ba0c8896267a8364f193c239ea2f2305989296e8e96a7462f327e8b76aaf835e8db537b2608176aad52e32a283d66468a8a0f595b60a68ab69528f3a3d38a8a2dd83d64b9990a6459dd635592e22cb8f0e4deaa829ae8e5a437a2f263d654b3ce8f4e2a283d64b9990a64598ca95292e1a8ac98a26099fd05cc0de5db416b05a81710deeaa6a8a83794b8d2e248c98e5aa9eab26a4a602586437b0cd83820de871aaa96abf2e589fa2dd8b366eb899e1a282ba0a4a63e053815e014880696ea87a3b98e521796ab305d83366d3837aaa9c29a5964a8baac8eda2a283da0f59dd6aaf8f56aa96abf3b69dd6aa16873257aaaea1c69ef6aea9ee6816997a6586d5aaed97ea7b9935aadc7f22906ab3aac8a8a0f683d6aa76ab32a283da0f58f6e3ce99a9aabc95e9566aab1fe8871aa9ea863df9addaa8d93a3d59a09aa7d9a63d59ae597ecd5238b654b1fc894e2ad829a03881764deaa9e97e8fba9526a9f2ad829a038a7b605d8aeea84517725781762ab8b821fc911a29082ee45d6a9b51180e25ea6a9351480e25ed6a8766a8f4e6664a8b0568a89a9fd9aa3ce99a59e3d52e3d99539968d65a3ce96554dec95e8d582ee9568f2a4de62f31eda60d2a2c3762e783fe0f58a8a8bca59b9e396598bce6a25968f3aa3196552a2c3762e783fe0f58a89704e2f214286514d1d3463d98f4e6a553476a28f3a6a14a8b2a293463b693bb4ee8f6670453bb6b68f4e6b953472dd8a8a1cb83461b5859a4d186da12c85a6966aa2205793ba9ff8b96225a6b22ce805229e8a7206da5a28bc851604780cd9ffda923d39a81968c8969ff53bb2ad829a25781764ee8ba61538aee2d187960de85be2449e6e3749ad9966d53e3d3952d4eecab60a6895e05da5a22e98fba2bba5994d1cab60a6872e4488fe2aa18f4e608aa7e54f4a8b2ad872ea8883462dd857e9a893ba197868a4d18edaaa4aa9625781762a28ba62bb8b46a8480de6074a8b257911a2a2aa994d1c65e0a683461b59dd616f85b612a9346aa3aa92aa5895e94e9b82446aa9b5d898221c7a559aa5da923ce9a8daa4d53e3ce9539aa3cb462cf9ab5aa1d52e6219812095c0deaa140db03682560b76a8b72a8b39aa1c66e0ba6a7f44b8fca4488fe20a68ab603782ea197866e1e59886153898a0794a8b05d895e446a3560a68a8a2bb8379a9ccc5e23b4a8b2ad829a44b8fca4488fe20378a8a6e0655b0bba35605d83860e08a5695669eb0a683854eecda24ee8b2e267a56aa0d87ae8c58d5223b8c4a38853bb2e58896267a9ea95a45af1d093ba16b6a6b033a51da97ca8e195659f021a59da10ccdaa10640f1eea40da6ec08299169b72b6a7aa0c9699329b8659a10ccd630566b327fa6b19f4c55e07766af9ab85dd9f0d49225799259afe6be524898a64c61a78aaa1a6131a2099d5c98225394999afc98225f94a59aecd5627088ed98fc41e98f49a306789a29a2c89624b66133f4908d983cb3e285586b262895e61a65a3257a9b594bc8969ae649b27e8b96225899ea0da9b98dbcb969265d372e58896267a83644a8d52351a43173cc8969af586f3d1965d615ce862dd8292568ca3e517c8e63c353bb11285454e4d08644f537b257a60d2e8c1762e853472dd834627e82928ed8a3d3b0c2c619542bb09b82b92e8e60e29589152a2e54a0b74a330388011194c896265a6690f5cf723de8f4619499a21948a8a2de83d63d18f720f68a322e593be4ee95362e88eda0d1a40a3c58c523b0893a25d898269499fe2258d4a1fdaa8299a8b3a90c8c82297911763788713b0cb7a3b68f169028c520d18ec21cba9913b0c3463b696522e58b7a2258b3aa31a69262386762379cf12e8c6523d183da3dc96520a683d654d8a3264483362e889762609a5267fa2f2059837a3fd8fe273498192e8c6523d18f720f696520f595360a6981a0379cd2155a22928cca8a0f686520f58f463dc965254d9a8a0a6895e28c8aee9a2981928cc176257829a2aca62a0de9a528d58a4244687f29a699fe6ac8e8628c46532a28b7a0f58f463de8ab22e7837619483fe6c4932652c8ba23b683467758f166568d2a3538d422d089762e9911e42c88be22e888a22387b665c9b3624291166614ba33de8f460f5865252c93266c48a8a2e8997248c995a25d8ec148ccb7a3558896267912aa0d9dd63a6a4f93b0cf7a3d186522e899720f594b26c483762e783fe2a28ab26568b422e9911e3348ec22cb9232795993e) (ReplayFast.packedGroup 6 0x527938aabe949eac0950a5448ae650683d25468f4254393f31cfa7692b9eafa527ab02542ab165458b5e9c0ab02542aafa527ab165459c424fc8ad252f95122b08b5e24e8baa6c194da2b990b6428951a3d0950e9c294f2511a62ea995b07ac5aafe5454ae7ac0950a2b4aafa527ab1654595127108ae653c89b25438f425464ae722a893a4fc829a52f8ac2abe949e23c888e279951a3a3857e511a62e0478cba2968ae66c5aa3a6c16b175448f325466b130dc823f0a2823dac3c3ea1e76afbabe9511ac2cb620ee8bb5ac1ceda0d1ab09aa8c74aaa86affac1950eabf9519ac2e3c26156b07971950aac0d51a3d195116c2cb7a6c26aff3d09511abecf4a54665c7271a5c5a8bc65e1e86a273548c152f5c7a62f55be7a899be6a8b9fc1aa6c72e12e4d2727f8a022c88b26349637f30da37d98be62eaa680ea03794bd98be62e5796af731287e5abcc8ae20987bd2efcad62ef637f2848a2e8df8e6dabbca1228ba37e39969d323f8dcea74498f36f88fe2636aeb385a72e33b426338d823a0986ae729b862a0316ae33bc8e61a7bdf7a7f586a21ad9f75a74d96669c8f566a269cba72a9d2a7b8f723d099957dec6a21ac9f79031c0ca11580c62a544af38384ada3ae8ea1096adf22a81615d6d75a5286adb00b801e04565a37e5845a7d7572f5ca972e3cc9731591d6465908f3258f586f9688f5e61b6ad7ab58f463d79541ab5d52a3cc9525ab4c02e007810d393ca1201a87c538fce3e39385edab3e86e02aa32206f6acb0c5886e0476ac708e825dab0ce361034c3b30e80661096abf30a8425aaec45e1096ab70f8a46e91f42e319982e1aaccc4a33a644f2afa44daa9cb4225da5399d1c73e9d146af2a38a661ab661f42ca61d0d2c34a0e66aa30b081baaa7c33a0ea6a9722a8a0a1eea65e762658f05d8ba29636a8f3bc981d8e6c23a2848e36097a39a39a47c7097a6121f16a8708e8259aa0c7fa21f6a7f011802a0586a7701080260586a2b2278935a72e9caa8a8f523df9ad1a8adac23d59adda7be9d26688f4666269d33d28f763de9ac9a72ea8666368339ff978e6018f7660068275ca97263d097319ffe7fe3dc8f5e60567ff6048f6660767eb5d18f3a5d067e73d698f959fd67e3d796899edcf725ce67439ab98126018f4e60866af9ab980e3d098019abcf463dc9819776e7ea0775d7775d9dd99a5cf5e3cc8f5a6b2661f1ee88b5983c3e6468423f0d9823d977cc2616487be4219021974c30a043654b30faa41945df3a12f9f7592ee7e612e640734784b98f6cb9a0cea6b18dbc68a1e6631f0cea5f60e662f32d88bad7cdcd0e34186d97bae06282684728085ddb7cc9f361279f490e8c33a0e85d7775d848a1209fc975ddfa61249f916d3df567ba8a127d046133a58611615cb7a98156ab0bba356986569338a8e26568cc4233a53c30eea5750e0d11a0e0538b2d883ea2ed537b0eea2cd4b8c82e1ef5233070a6be64b8986662512f9ab85e509cd12e0f582720f6931a4c791ba48caa85489d2261c686fe65c5227628870e63b517762d8d7a62a50274098f563db9abd409d9823ce99850e1eaa23ce8f6e64f43830e1838229290252e8c2ee8d58ba1244cffa24490ce291891544bc2720f68a8a0f5922645d895e44b51770f582720f6996a3d59a9144bc3d60f6917644b911a9a687d2a7b8f56aae52276468f5662b51bba9f8f6eaa7512f05d8336a80912e0e051778d5aa02956912f1bf99a944ac2ce09c4f8761993b13b2c3468c74e7b5aa96912e0c3de77642bf2a882bd2d1c1ea8f641032b681010b9cabe0b94a232548a21294cb7a9744a43255a5dd1f2c93e945437b3d9990909cc3d609c965a2948a421f282724b883d66b7898a0dea356446a69a9699ab9294c7ca09caa2a0dd8b9e07083fe0a692e20cd83d668180e22949aba2cfa69a6bea7b644b86f61978fca9a54a536158a431f283d64ee47cb09c83d65968a5209c92e22dd83d62ad87ca7758d562cb8f0e3968a429ae87b66ae8b82416a60d290c29a0f593ca4f39aba68192322cf91766a447cb2ad82724b88a4229482724b883360f58b8e6b99abaaa38eca27d8b823fca35643f911a2228b4625787c92e0ea76aa94b479a68ba62d19abd294c2720f5965a09c92e20f58ab6aa08a424f293ce6819232aa9937a6a44a430f5829a0cd9ae66818b4645d8b82aa5911a225899e8d5a9c90b7c71a0cd81762579b4ea098a4109ccf4e4b883d609c82de48a92265929232aa9961a8d5895e446a69a0d9962e3e195f21f4caae4de42df0dd8b9e07083fe09c92e23b38f4e0cd83d62e3829a2ada6023fc8ff68d58fe244687d20b79aaa27d8b3e9a690fe2e0893a257888a67da7fe1fd9c129c78796604865e92e42df3d383d60b7a5a667d42df9808ff63f88ab60a68b7603882de0938e8656847d34b8a6023fc8cd22ad829a09c871a0cd8b760f59dd63558b2e3b58ed23c38e5a0578e861f489c29ae9b3a1ed87ce983938a48c8c166998cd6)) (q (ReplayFast.packedGroup 6 0x3e6cc72331913a45e859139bcc7611f8e6b331a85a8d74e67021a3b696f40f3026806230b8826abc81ca03c4e37102812602680151f1ca1230b823a8e68d3a1f14c6711f8c6532fc072083812a2d1850a98486520584c6731d882e0188c2e977859234da85d17ecd2a74c9fca020800613484c67e58c2e8e28f967f89fee17e9ef201a8c667f085b67ec8e3632f880e3abaaed32fceae38d806a2848c2e32f8e6620b91827618f9a083aac6398c2ce0474c677fb8a123ad8cbe203882e761820e3194cbf01a8c2e28ba37eabb909234c8bce4528cbd319dfee3ad811604780b27559f5e11e97f517ec4d21319f963e59fee8e29fe217385c27f09fb217e880e20b9d86083827a04745fb3ad84d21319f9630b85fa3768cce32f847a31c9f5e13f9fe917ece363ad8c2e44f914eab8400774c9f2e319880e39b9f7e0019f7239a85ce7bb400774c9f2e319880e39b9f7e30b8f967e39f76020a38a3bf842a7e18bda3ad8e6a7bb85c27db8e363989172460917a3fa909217e9f5a42387be0018062ab09d7e17da909423dd327cb8c662038e6e7df8c2e3e59f8e8e29f863ad9f763bf80821379f6a39a9eee1709f6e38d8e6245f914622a88ae34d9f82333821e129816275f827aab44e6b8e29f8601a8e6928bc06a28b4e6f74ca36a7cb4c6774c9f2e319a38a7e14c673199d7e74c9f2e8da9f7e34a882e39b85da7e385ce7dd9f723bf84a63c397b939bcc6675f9d327cba36a7df882e0189eee39ae36a7df8c2e3e59f8e2848a2e423917e7dd8efe39b8e6a3ad8e367dc85b67db4c673199f6a1379f75319dd327cb8076a5c8c623199f8e7df820eab6811e05882ce09e88aa7bb935f413806a284935d9d1c0ae0be810d984c502ab3654b1198c76028a861945c4fe3866373a0b885e755811d8ccd77e7f4d7be3d297b5096c00e0965fcb7cb9f4e1349f39751c0861f8a3728e55cd37349d33138aa55734df8a1329fe5110ce0e1105b83952913d636ceae623cc76a99588b44f900aaaf5887802882e7fe587761d9fd23afa01161dceb23ab9fc961ccbfe35b586b1c18bd32f4aa06130a5154d7e612099507b20381112f4c7067da9f2e1359f751dfcd6a3598b7a3b5a2c51c1e9b21bec6fa1c19f8a1309fe51c1c4de1319f751bedf6a7ea84d27e54263284806a09842e361a988661c94ee3d89a5e2de82e25c2a4e64a299c658380e20a686fa2f498da3f69856902a3560bb8a4268889b22eb8a666888c523d89a5e0b8970a4d8935e39d916e74987051bec2e25c28f626978f7a1b49a46038a4e667142e30b883ba62142e361c833a3d89a5e0b898da1d19d310b8ca1a6189876583987253b833a3d89a5e2b086821bea45209382e23f8907a1b8855e1df58733de9872691587761d98873de9a4561dcf6291c9a5d61ce43e61acf766944707688986224c81661c1585b0f78bbd269cad2269a6ca99a5853a639821611c07204458330388956076427f09f8ace0c949171fc8956245575f223a765395ced239556a303fa51d517cb7a3a1829228f945ea12559b15a81e14abc3d240e50371df90360484fcf2de83463f39855075c1660754d1762392ae6118f4a62148a734588a551ac7ba34e9ff94acc19a75152af62192aeac698754abd2b251a83e22d8a33262198524ab988a9d2a60e616a8da61c87ba5d78cee32e9ff54acc1825a8ab1656692b262398323fd8fe261a5833980872e60c586bac5959a62181825a8829a734975d511c54ea8b52b362192ae622988e2deab1656681c23d198762e492b14abd2ae62352b30fa8bba2eda5ee1e78a5e29a8a6e61480e25d7aaea0478cba76452af3cc98850a3c3ea46841830ed873e8b383a25119876ac5959a4ab92b20a3879a61c865e2cf975e060986a054946961ad2b24ab873e0a383b61e6975e511987661c8b3e197a2ce0a5833aac5959a6e0a74661a41830a592ae4ac8182960946a069986a6e0428f0ed828d511c33a4ab92b21cf9445ac9c3b61cfab238b3ab1f29bab09ac5eb16621ab1b3d1988dac5d28a61d6b132a588520ca6b03107841619152e330992e1abfeafe80c847e8536aff10884968536afb0eba2f5a99c43aa168cc1a8ec70e0a6a5d977ce1ba20b9df1833c82e8336a077da9f961329f319e9c9669a6633754f8f3a54841b30ab81b11cac59a1caa3361b384e61e4676b8d98d0e8fb84b9546c3da5466703a81a7025e4856650d6703155855a52966ff2d4a76503cd0963ec80f19bbccb6532648f0ab919d90de9f62ce413b04e833a06f5b17105841a14f5b0703886d12b8db062b8a28e36da2916c1e2968a78dde8a9519b6c19626466a1596c1e06682d84c6812551b0ac8696923a44629aa6ed3ffc0de2aa8ffea5f551709e8f96177439b0d38399544c02216c550b3af9509543c48e11da025542ceb28a854f3353a6fd364cd9299a54db0c482f62a554bf0f4a7a50ecc3b270fa571527cb620f98bb1511c3d22d8ab11506c6920f6a4352b9eb02542aafa) (ReplayFast.packedGroup 6 0x49a43974c183960b6926a4d291c690f9201471d1c6480cf4649551c74718b7a48087aa2fd8be64ae83ea701a7062ee9246494924a038923a33a8cba984534b4c1926749a8f32499530749083954c0e9463cca4dd493cf464f552430b690ab0ed93f127be19a85984d681543a30b683b60ce8b9a1a789fe2d887390e5c2da1a789fe0e58b922d883ea0e8833a1ceeac66eb43a34978f4249a43970e592563dc925d0e5d0aa49082da1ce83b60ce8b9aa4183960e88b7a91a8be62fd8ce21ea802a00e8f0e6e5810e9ea89ee4938be63008d650e8c2da1ce869e0138c0a16c83b60ce8b9a30089fe2f99bae2dd8d5e4c083a21e784ee4d6a1794c0c73e0b643970b6873a2e69242a4183b64c083961e653030b683b61cf83a1493cc023028c122fd8be6619a5863d19399490c2da0ed8a6e475c73e8b350ab7f282d9243cb6297b42db49390aa24382da4909302a0a91d54c0d1d671392b92b2caca9c652bb1ea802a1eb803a2b489d27de524342a8f7a0b650ab42a82da24392429399bb647d92164ec896215c8ad2ac292621bf833605da981490c2da2438b62490a45e4ec490f243924f0b6924e4ec8f4a4ef524f0b6924e3d493cd493cf760b652433da8f764f1490f0b692424c1a43e2d88b921a789fe243924e9c1835e6eb490f243928a7169229243d2162438a1a1a0930224f92b94c0d1de92392494aed34a1fc93723d29269286c7f24d591f6498893e4dc490f2af8b6248583ba286ab0a2ee91a229b893a8bd8166243935647d93024e3490f1fc92ba243888e4dd52bb1a090ca3f88f4a47faa124ae5c5b3d292354dfcf4a3d893d54ddcf4a4d8534b3d291fd4c1d33e0b68f4a4d252f70b0aa9d49bc2929f8524342a82da483cf7a475cf4a4e950ab6c4939d0b6d2161ea802a2fd8be600e931e49b9c5a47592424dd92f60458cea2558cba039a4b27999e5e42a8f9e4dfa9361ea89c64c191a251883c6093920e1a182d97dec10e21d53774c7932a4df9b123cc930e9399321490d242a4d931e49b9c5a475921605d93767d6cac21a1a3b5716db124c3931e4ca8f4290f93156efd4621769bbd701cac6701537f4c5931e3d093294ddd28a48353730cd829a88b41831ce81814dbdfd67de9fb54dac336a1353671158549486c88e0cd8b8648691c248d9e723fcaa014cdc88e0cd8b869808ff23fe9e7243393865659335293c29a29353332509f594c0c0e271652cf1ea87b2a9552ab2e48b620d1a6b1485d2164c0937e3d29371493c9c66ce5217485924e4dda4924da92832e49ae9493eb164dc521749393764dc8f5e4da924e4dd93721ea8a364d98e5e3028be63a28b620fa802a2fd803a4a2921697b93324a08cea0468cba03a9e79493d37ea2c92aa4b387164dca4924da9c424858ac219d802a01183ea4e28a6e9b3924e0cd91323d0824e4dba452920ab1b9c49b09a2ce8b24daa4939249371a2cc68aa2c6b173cc937da2cc3ea9d464933d1937d7f2c73e8c85cd37349fc98fdc6921e55ddb2c98b1a2a54d8f54d973e05d9a892e9ddda2e94d8b3b6a4912f2cd8a2f28d8d46ee3f646e9ad19dbc6fe64464939248f158fde8b266b8f5e6654f0b2da8f0a8fd87aa30565878caa5868b4970e4ef65879a59ae23dc9ad5849c29a84964df3d793a5933cb5e2eb63ff419a3fd308cc2220b8a2d464c7f21ee919192dcb862239106ac5649729b9389716c7f21ee888ea86a4de24342870a1a49543dcb8624f87f227d8b4a1eea58643d43cb174a4ce10a434f932a4b5066ddb211ba025031c3ca2e6819a4aca76e716857aac68b2a0d38a6e2a480c62fb8c9a12e8541ac6c3ca06692b29db857a14d85460d3a3d1506c45e8794e572ce88ca96f4dc739d8e550efc57e50642ab0aa83be371637b1eea379ac5d0ae22f6afb0aaaaf9abbc2aa371472b1a28729abac11eaa565f30388aba0a6a5f23afa48d99cceae99c6ae3038aa2f2d2aa2dab1d03a29ba6cf1cf93799a1c7f235e81769b3a6859becaf243e641f2afa41d96bc7f2a8e648f05d89561fc829a96ba44d878cad24e261272af80e297c48372a887ba24f87f220d610f2dca6f91f4e48e045432b0f683290e0c1761f4aaae0e0603380ca1e2849845a8256033843a07211aa031843c45e120a10dab0c3e21e85dcf77f9dce1169dad09dc27615063a73b4a3a69cf67531cd879997ee75243252e301892e1930ccda97e612b00e804e0b2a4c183fe12a122a0fda99d50e7746a572dd88eda8bc7ba1f26a130a7a44d926c302023887d095c29e0954b672d9a4995d3c57e5d36a0726aa669a18cc463a28bf233a685f4a28699a16c33a8c7807e0dc684b03a8a59984c7ba7978212047642724ea5618edc0de0cdaa118d7c9c69065f7f0f9a5617d6cb422e95d3396aaa95460cc4237c8d6117ae87a3b98e5217a517f3408dfa3595173235a425453cc4a97f514731d847a028aa6517ec2d601680f9001c5fa00184d274c8d2a7f2a36a7f6508f2a5862ea484e6b31d8e69))) (q (q (ReplayFast.packedGroup 6 0xb6c2da0f0838201383c600a804678281610f1eab6a4d43c30138eda4aa920e04243830b6810a49183f20b6d282013c352042804e48582da4af83c24b68f763d892de4baa4e690f83810f0c04e0b692be3de81090b6c10a01382da4b68f464bc42db0b6a43e0b683c60d4810a01392160e0d28a4b091ce255a5f248142db0d48376042804e485804600e92de0f0824e0fd92c2a408aba2548cae0b6873a06f91ce05da7360e09e991ced2c22ae87f24b783fa2b0a74a4b48a224b143f701392de042a1e25c343f35c381090f0c04e4b7810a5c3804e4b7835204292161ea94624b48b624a2938a0fa92062b48bba4b0a90224e8cae7fda5f21ee91ce05692c50e0c3f64814353042804e0d483824af8f4a4bc43830fc804e0e083524b683ba2d8833a2e689fe1ce43530e083f22e6810a0d49aea0e543530fcab1e0fc83520f0810a24483ba905894f4c88f324ca491304283f20d483c24df43830e083f11e4c68e85b43830428f4601392f20428f463d78b9a0e043f304291c62e4804e48f810a6ba92650f1cad21ea802a1eb803a95d89d221d83fa0fd810d0f0cb921ec89fe2d79b550efc49e1249da90b6c04e0b643836ba93d50b6cc023028c122fd8be661992dd0aaccb6935410b042815a0b6410b0b6804e4b98c023028c122fd8be60e083be0aa92620f0933e0428f850f0c3be48583820b693564e78c023028c122fd8be63e185820f083ee6c443c34f38aae1fc880e2e1933244691228d583c24ad82a23a5a6fa8b243c300a8bf62f9929a33a842a75d86926c443bf0e082da4f383f22b583c20ef93b10f0cf3640e93c50efc9de2ef43834d5804e4b982da0e0939e0ef83e20f043bf48a804e4b983be0f0dbee0649ae90efd2162ad93324488fe244790b22508b4222382da01392e64ac926215e872e1e4865e92f824e919a7664f143834d587aa3008be62e49aea0f99c4e4f19c0635b933e51a938d0b6c2da47d804e4b992160d183820ef816605d94be49843bf01392e60e0872e0b693ce0fa83461ca92b6011803a0efab2206f43bf52f92621c79e910e0c2da2e4804e4b99aea4f393c63cf931d0b6c2da4988b9a01392e634b83810b7c0de56642db0b6921601392e6011803a0dd81be47d922a4e783a235d83760b783fea459aea6fb43a30a6817625789126c842df47d93ce05d82de6dd9aea3ce93c50b7d1f64f3817635e93b215f82dd0e0daea4f142df48a91f600a803a4a6810e037855675842db47d804e4b992161ea82da498928a4e7895e6cd938e9a6911a2e8aaae0b792b61c793cd0b7d3ce35e870e4ec83be4c742db01392e60b6939e0f1aaed0b6d3ce01392e60f08f564c7404f3008c0a3048bf62f9804e0b793b2619921601382de4ec82da272838249893ce35e8c022fd8dae71092ae0f48ad2a40933e468938e1ea802a00e9ffe80387ba20b9356766a74a044438301382de4ec89ca0b692160cd8b7a0e0939e0fa9c067108bba97b922a24e933e0a693ce3b393369a193569d291f50e0c04e0b793b23008c0a3048bf62f98b9e61942df01392160b689ca35782de48a83a24e793ce2ad8b7a1ea87b21c6a6028d5911a4cc93560569b3a9ae91f624e83824cf42df1ea9c424e7894e3ff92b61a493ce6cd9bce4e391f62cf8a9e0b74fff710939e0cd87aa1c482a26be9b364e34d5f01392424984d2f286939d272c04e272939e4f18a1b3ce93cd272d28a013922a485804e0e893b20b683ea286a51a4cf89522d88b921a78c0230289fe2fd93ce36b8ee66eb8d7a8f68332498829a801a68627291f5286c04e0b69c064e383ea2d893c64858c022f9935635793b234b87aa97ba9024cf91921ee8dc28ae43a30b683ea2d8804e48583a290fa45e9c18a1a4cf4ac30fe91a1253c95e25391f6042933d013c2da470804e0faa70690faa7d2acc29a3ff404f0138ab20e5d3a23cc93a5013c3960b691c22ac804e4858ac248792360fa9c069c1a43e3b3921a4844ac30e582da47083362b091ea90f83ea00a804615fa8ca1e7865e1bd9132093ab1a91451eb0e582da2ac92164e98ece9808ff247f91ea05d9f5a4a351ff0cd8b8605683e24d3888e79c9ba64e04ab3470804e0e58ab20f5924a3d192361a78c0201184ba00182da0dd9216011803a49393626da8d5606fa9f247f524f0cda62a4cc91fe446a5369e6524b3d7924d470d1c25c392476f59399470c04e0b68c0a2f98b620fa9c0697ba90248b91c23a291da80451c30b683ea2d8a5ee47091db4768cae32e9291476d33a32c9275470c2da0139c060e583ea2d8a5eea40922e0dd921600a804600ea0124919bde06f81127a69d9205d91c247b91da03a8f424a852477f8869e16fa46a7ee9b0a1aca3aa7e1522f2d883ea2eea5ee00a803a3968eae0469d9248b8f0e2379b96279522f4918f5a48b934203a929d491d38639793b5013c2da013923b1cd9519013c69e0138c0a16c869609e9516179520305d9ea10e5c2da4c183966f491c74958f46) (ReplayFast.packedGroup 3 0x80843c711b846a77343970f183967ba846a11ea0750f1c3c683f8482124a1110f1e022807849e80d43971168466506438325094f90dde7da4fd896e57a4353252975d0b6e6ae604410b5b896d239796dd013c382042804e0b69249013c04e0b68396042404f4a282da302810a01383ea2e483520dd8bf61ca8ea284a8ad20f1a43e0569b96a40935a476a0090f1c02a011aade00e83520dd804606f810a0138c0a2fd82da2f99c063a283ea2d8872a3a88b9284a8ad22a6a55209392160f1a706a40a75e48b92010f1d1de484932e0f0c9569cd43830b6810a25382da4df8109)) (ReplayFast.packedGroup 0 0x72b2dd8b6e8e543f702198de239a7c699f43f3826847e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,44646509),(4,27952979976),(5,7009925527627107332),(19,105667),(35,32936921749),(36,28507736741),(48,4439367835568381575),(49,13288408170129),(50,52260007),(54,5047133658358754309),(60,3840672102620681),(64,13834129844359),(66,4547100726648930334),(71,26883465353),(72,19662509981209),(78,14177053777542),(90,3589081871039508782596),(92,3609428950698435081),(96,16518620176438),(97,6836920374337156),(98,3735817411837107844),(99,1876493624525753364),(100,114368),(102,2996169743511343652),(104,6836922119429764),(106,31998184587),(108,14246448280199),(117,18710903398920),(128,114353),(137,14389256466569),(143,13357122403989),(146,12252775786643),(149,9857678891561489),(150,18969802313220),(152,4370915757680149),(154,6836921314907270),(156,7223873149877777),(157,586246145406093682909725838),(159,14661984791688),(160,12665898733701),(161,14661986628246),(163,59091649),(170,3027304756852862243336),(174,93843),(175,23376050819604),(177,6838365632402564),(182,32271032360),(183,4902735616621683214),(184,14035716446273),(185,293118359199224309131521044),(187,211791),(198,2328115997146575047184),(199,6556962062936210),(202,7613111966444680),(203,13479879285156878),(210,11016496293518),(211,32808988850),(212,11689813836864017),(213,6838640511356036),(214,203625),(221,4042272605250820632),(222,8457047932715578),(223,19662099985430),(224,2217325329197302061584),(225,17344202064456),(226,10066995192540174),(229,8175442374248489),(230,11016496290955),(231,13078217176214),(232,3876957330354705),(233,3501489495608204420),(234,13078081645710),(236,17412108402321),(239,3176313734648058376),(240,1588051654918547473),(241,1700276840812974985767),(242,34005666436),(243,17418433150609),(245,21640823327),(252,2143142813759340562441),(253,8354667072948872),(259,21043474884114),(265,20079519484420),(266,59853444),(268,20210784423430),(269,10351841726713381),(270,20217226874374),(271,10351222039006726),(272,16317984118961),(275,15896651830404),(276,300148345282963164646997562500),(277,30917873286),(298,114340),(299,31870799025),(302,31455794826),(355,8142874722520726),(356,39487557129),(357,21043475932690),(363,1126029653132766198969486),(364,16655125669522),(378,4548475807154129044),(382,4758338403678032390),(388,5588936221332884502),(397,4006810751191576243),(401,13081444705446),(402,16792158029972),(403,13700725567154),(404,31998188233),(426,15421667321920),(427,26760003737),(431,2309849960702910756523),(435,25550480554),(436,4261783715721736),(444,14311925762056),(446,31721608352),(449,23666969248),(450,6768202503454263),(458,30659676804),(475,31733932196),(479,4331810036352915595),(484,25146772633),(495,11406618723912196),(496,11406619797654020),(497,2111524470662375940),(498,1660426326808758280),(500,1163753641890675138040452),(502,16315023724741),(503,14595962014340),(504,15695473642116),(505,15696547383940),(506,151305),(514,15833181032070),(517,15421656855129),(519,30115135528),(525,2093335735418264137),(542,15970888681608),(545,5316783586016496644),(552,2198916836179791387780),(553,16451657373322),(558,22829382801988),(560,12005304954033220),(561,31858448010),(573,1989206343643800023111190),(574,16862225721008),(576,7858231651104809),(577,473585201443758029317548553238),(578,298910405483810527054027113626),(579,59085472),(581,11759150042456590),(585,16383207118022),(586,14321487285390),(587,16383207117966),(588,16383207115918),(589,16383071587470),(611,3101056443290811899919),(616,31998188177),(617,32002907849),(635,7330466882428970),(645,11970670340647492),(646,26205286497),(647,11970670340647444),(651,11407790176242197),(652,7327705999880721),(653,59091652),(654,66437845),(655,16797136160916),(656,6026877271229082641),(659,1126911498020117295633),(660,8918168664381627),(662,558200063828146558086152),(664,8811240487490714),(672,53551239),(674,14112633700895),(684,785105595571998831121),(688,30254924433),(690,32805065412),(696,8390129546748476),(697,28491950096),(703,7786519121491432474),(704,31860293291),(721,52502153),(729,2226677025043123094682),(735,29976777892),(736,59078297),(744,14538715573272081),(745,1750639675715887630),(747,30256771280),(748,15491466895520),(749,30256771232),(750,30256767136),(754,25168269336142),(756,23666968736),(757,539329297475363698656260),(776,11407790846519817),(782,20081801185813),(793,7504533933577),(815,46472841),(819,12674635349135400),(820,213845),(825,8460567149910216),(827,63034056),(828,16519559434782),(837,32260022326),(841,4295746193206367394),(843,30115953272),(858,33885903564),(860,30254932128),(866,17417752901298),(867,4330714499963740175),(868,8495610722096329),(881,66447031),(909,7009926146103710212),(910,295536211217073629822477334),(911,33215563924),(915,2111208294765832722),(917,2309849960703840559236),(920,26881364505),(921,4511425704496542864),(922,1034912703362023575055),(923,1034912703362023300617),(926,12806291751487),(927,16593123909296),(934,66439877),(944,1163494918183321801921668),(946,12531010440324),(962,1197013590922721910434466),(963,66447596),(967,16299557428813),(971,13449173917031486),(994,10387094950400016),(995,116901),(996,203559),(997,125605),(998,1035020967602978573833),(999,221977),(1002,203529),(1003,207625),(1005,199439),(1009,217873),(1010,221969),(1011,8918857607128251),(1012,204565),(1013,20217230544935),(1016,215833),(1018,199475),(1019,181023),(1024,221983),(1026,201509),(1027,203557),(1031,28641167508),(1033,17345812677204),(1037,600638190227451559449),(1038,34016178336),(1043,22280833894933),(1044,4902736579635454472),(1045,14868010840724),(1046,174879),(1047,211767),(1048,215863),(1049,8354875116201114),(1050,215893),(1051,204607),(1052,208751),(1053,261619953289292855430646852),(1054,5357938585176137),(1055,16593123646128),(1057,201541),(1058,203589),(1059,2051487104609277521030),(1060,207685),(1061,208709),(1064,215881),(1065,217929),(1066,63275679),(1068,213837),(1070,217933),(1071,2038869295148048910),(1072,144145),(1075,217935),(1078,207697),(1080,174921),(1081,1876493624525727752),(1084,7444104811786046486),(1085,2128801100641636886),(1086,7588219999861902358),(1087,7516303143849202714),(1088,7786378383466204182),(1089,7444245549811274778),(1090,295536007888346133676176406),(1091,199535),(1092,208745),(1093,4277590092987601606),(1097,1948974256737257489),(1098,7223873141223953),(1099,8883120382239892),(1100,1587452352362197524),(1101,201581),(1104,8177645703238280),(1105,2165675699793579535),(1107,31326310597),(1108,8174891275718697),(1109,6767926818665001),(1112,59093137),(1113,8495819967505038),(1114,2182526808017354257),(1115,2236369828554684335266),(1116,31327619716),(1117,4330223838458314810),(1118,199463),(1119,16455824414897),(1120,17349448422633),(1121,1016519721563463126084),(1122,7297001301549704),(1123,7894097440587834),(1125,11757088458445326),(1126,16241463478332),(1127,4439367835568378503),(1128,59091616),(1129,8495405637407428),(1130,211839),(1131,16040145817797),(1133,17418838718651),(1134,33881686142),(1141,25946046102),(1161,7261199774809631),(1164,4331350711309991953),(1166,50687641),(1169,16522790367856),(1179,64072388),(1180,29976774816),(1182,6836920775150724),(1183,1116585389422719347036292),(1185,15143158497434),(1186,115353),(1189,8531211577296034),(1193,4530145099213014178),(1203,31730014915),(1208,22279223282185),(1213,25549422222),(1216,33881687673),(1228,24202298039885),(1233,17349574443598),(1239,8050397425685),(1241,4295532332009987206),(1242,10068167183053329),(1243,6697285622725691),(1244,739295614445572338193),(1246,30248877718),(1250,59093185),(1252,185157),(1262,33885843553),(1264,32405557919),(1268,24202298038801),(1276,32397148319),(1297,25945993777),(1303,129749),(1304,30254925972),(1306,4258305197082974793),(1319,30255718545),(1334,4439367421650092697),(1340,66446053),(1346,16798722586681),(1347,5851883828957705),(1348,16655125669509),(1369,12527377613369),(1381,11760322838567497),(1384,31870799048),(1387,4041780021495364120),(1417,31719973413),(1425,17347412803608),(1432,59088529),(1433,30097600552),(1437,7261191860952128),(1439,8881876167315486),(1444,8495819833577648),(1446,61437099),(1448,7085412149961353),(1449,8881811221968959),(1450,7442766772962079761),(1483,17347414376478),(1491,32397162144),(1494,2069644981265318058560),(1546,3465321331036290591),(1548,9575587851280910),(1549,17347421730874),(1550,7046786292437520),(1551,595841864647957296680346758),(1553,13764334260870),(1556,30096261672),(1557,66443451),(1558,59089049),(1561,4367733418503521393),(1562,46224544),(1563,33862763032),(1564,17349985290444),(1565,16798739153017),(1569,4259574313082982921),(1570,24821834467844),(1571,2165675699789123078),(1590,2111632504260677126),(1591,62236869),(1601,7894518477127199),(1607,8212340430670980),(1644,7262026296771153),(1713,4548088083931787888),(1723,65631907),(1725,17415879103675),(1726,1750392832935080982),(1728,29046966420),(1729,2182315153502777873),(1730,66443419),(1732,51216481),(1733,31990040206),(1737,28630398105),(1738,29569922201),(1739,17205014651546),(1741,55937177),(1743,6019629290723229201),(1745,17418428455619),(1747,4402420664750877220),(1748,3808369102938468369),(1751,25952084128),(1752,4088820294521361),(1756,33739319441),(1760,24817002629636),(1764,17418834493588),(1767,34011449019),(1774,30253352593),(1775,30254925989),(1776,20285677914628),(1778,16248049867459),(1780,59081369),(1781,16518878650465),(1785,13081442861121),(1793,59091651),(1796,27836912305),(1798,8882158309558420),(1800,30256763537),(1802,29569659540),(1804,66431675),(1805,17349579174000),(1807,41755271),(1808,34016166553),(1809,33881651240),(1811,59085457),(1816,14595412521561),(1818,30255718093),(1823,62773993),(1825,15421656838740),(1827,6486037373407781),(1829,11971017158466116),(1833,7895344994361935),(1841,8458432946422353),(1843,16524543891627),(1844,31720032416),(1846,64078549),(1849,16524542583440),(1852,32400841358),(1853,11496591528580),(1865,66418359),(1867,4564833516644802692),(1868,965210324574471686754824),(1869,1140123200426475392943258),(1870,55918746),(1871,4564479745154684038),(1873,16798207543956),(1875,1570162071864712470235157),(1877,64072345),(1882,8916790376493722),(1891,10387101273607231),(1903,16383070510219),(1909,34022744781),(1910,17281662946454),(1916,1921998196476869644842),(1922,34020367035),(1927,30239437460),(1931,32275026660),(1941,32400839881),(1947,34021161147),(1948,7516303142908367898),(1963,8315216172996622),(1966,8315629300930608),(1991,4402422449830132796),(1997,16318107055770),(2006,2181820919266419214),(2008,4185192351471292457),(2015,59089041),(2036,26862453288),(2060,3753480931387678761),(2099,1921997983236976035849),(2115,17418428455620),(2121,1876317633397928465),(2131,2143575159334322085929),(2142,8316592448919611),(2153,8601228253128764),(2168,59085505),(2186,19320922972680),(2225,17209723298955),(2227,25543392918),(2228,4566173758384342178),(2229,7895474917122637),(2230,32274501265),(2231,16868545252552),(2232,25543124622),(2233,59087561),(2234,30253355662),(2235,16383207117454),(2236,59093200),(2237,21516594318),(2238,11687544483519044),(2239,181077),(2240,13353362459780),(2241,7084723748284552),(2242,8425243860378778),(2243,66450668),(2244,8495331539504270),(2245,8847113526539938),(2246,2217922837779799710874),(2247,7188628402413700),(2248,49888921),(2249,15489719176334),(2250,30255718605),(2251,25550483114),(2252,26893914152),(2253,15412522971152),(2254,8882501906942100),(2255,17349551118953),(2256,8882982925688872),(2257,3027448872040131490312),(2258,32262650489),(2259,14319200804929),(2260,4330714499962167311),(2261,211743),(2262,147217),(2263,32405564109),(2264,7155734524663464994),(2265,53310635),(2266,101029),(2267,25953922720),(2268,16798876770441),(2269,14937676148390),(2270,1549749397164411139404305),(2271,2238015589686979076),(2272,26881364614),(2273,33604335282),(2274,119461),(2275,28506688165),(2276,34022746337),(2277,15696548432516),(2278,1145809340381305776644),(2279,27432946341),(2280,17205419664531),(2281,17418840563949),(2282,62223531),(2283,66450645),(2284,12885191691914303),(2286,8879672578048063),(2287,1921456566119264700936),(2288,8812409389685402),(2289,8918855859147930),(2290,32274502348),(2291,66450676),(2292,32126883466),(2293,32808217236),(2295,32274502311),(2296,31870771879),(2297,4241209039393228961),(2298,17419644291804),(2299,4511425704497862283),(2300,4402421487757457456),(2301,13288408440985),(2302,16998448837268),(2303,2328621563667356427418),(2304,14524547674772),(2305,33737496202),(2306,66447547),(2307,1550054273126811286409736),(2308,34021161115),(2310,59091664),(2311,9856644067895313),(2312,32405565645),(2313,59064401),(2314,34021172956),(2315,12252776573075),(2316,566865534806481813436712090),(2317,2310066204542041168026),(2318,66431641),(2319,63292049),(2320,25950240921),(2321,50672264),(2322,8706511868364936),(2323,9856648229432337),(2324,33999107220),(2325,33999107225),(2326,29569922069),(2327,32405567689),(2328,7444104398663094806),(2329,34006188180),(2330,16865848279194),(2331,34006200992),(2332,34016149145),(2333,27418236041),(2334,6128983214411520585),(2335,32397160593),(2336,17418433151121),(2337,61723336),(2338,8668024525903510),(2339,2784589441151505),(2341,59081367),(2342,1159123508917142578082453),(2343,66443381),(2344,32397163704),(2345,16593392079502),(2346,34022742221),(2347,17419644029660),(2348,11548799724179985),(2349,1127200186143294134810),(2350,4295673070036801190),(2352,8495198404711088),(2353,3027305320353377849926),(2354,32797451427),(2355,34016178384),(2356,171793),(2358,30256767177),(2360,3066725970282360642122),(2361,34020377289),(2362,4566174034208326818),(2363,13219823697560),(2364,15973171958408),(2365,34021169307),(2366,8918925657080994),(2367,14818675486108680),(2368,19662099985433),(2369,17414669570232),(2370,16248049867460),(2371,5931036075014788122),(2372,16524007542949),(2373,8495682663047847),(2375,13353360106118),(2376,8914999502250635),(2377,33212975304),(2378,20438913670),(2379,16593392081550),(2380,4169151857939541654),(2382,24202299088921),(2383,19662106279450),(2384,10351428197436934),(2385,34016174281),(2386,2021313873752902159),(2387,23932512403),(2388,29577003156),(2389,34007760532),(2390,14536653850295825),(2391,11757088459230222),(2392,59089056),(2393,34016174240),(2394,16383207119558),(2395,7931630646825108),(2396,8914999502250630),(2397,32405557920),(2398,4258305194801273417),(2399,29167271566),(2400,6836922120737924),(2402,17350255036565),(2403,3875789103709713),(2404,6146716136868451396),(2405,17347421729338),(2406,16513107018264),(2407,8918855591237829),(2408,6203878411358757),(2409,66431689),(2410,14045656719497),(2411,1172794100384710537745),(2412,13081841052814),(2413,63292105),(2414,16592989691590),(2415,4511425704498372740),(2416,2309344500427554098308),(2417,17418433177805),(2418,2217217242806245169680),(2419,16314605311108),(2420,6520192035523716),(2421,612804715951486085588665498),(2422,1425851497592925201),(2423,1894190812847936004),(2424,7047339143139972),(2425,7050432593597062),(2426,9857681042977288),(2427,30256763552),(2428,2182562408059122193),(2429,27418238596),(2430,3092013497195602152516),(2431,30655221957),(2432,19670831480345),(2433,34019063995),(2434,16524814698700),(2435,59091601),(2437,32939022533),(2438,3085761198471752987665),(2439,7515246992599323721),(2440,16589365548230),(2441,9575588389724680),(2443,7472851217065993),(2444,66418293),(2445,13699912116360),(2446,3699788616697973892),(2447,48318100),(2448,1792762621682012202116),(2449,27425316996),(2450,22967089928777),(2451,14664677542548),(2452,16864778488452),(2453,32939020485),(2454,4330502427340976649),(2455,28507738309),(2456,8918238724710545),(2457,3811453721503374023194),(2458,16383207118025),(2459,6003093669052716058),(2460,1117922630379580987972),(2461,4088820295309897),(2462,6019629290724015633),(2464,166693),(2466,16383207119502),(2467,34006988471),(2468,34007774903),(2469,32271039097),(2470,47270111824),(2471,25953136816),(2472,32397162168),(2473,25952349872),(2474,63275703),(2475,32271036968),(2477,22454280329),(2479,4330505730185798208),(2480,34020360891),(2481,2217904611242115932302),(2482,30255718603),(2484,16592591494832),(2485,8495750446166193),(2486,66441957),(2487,3500820990655270020),(2488,997784500822728020500),(2489,7047339142091398),(2490,13766347526788),(2491,3607954513008546320),(2492,16593130184815),(2493,29712021175),(2495,22831664503370),(2496,32262660145),(2497,32405559968),(2498,16591650660000),(2499,2092772303757417033),(2500,8918239379788932),(2501,8455123921846814),(2503,14321487285439),(2504,8671741968485559),(2505,23800393865),(2506,8213862748890262),(2507,4439755275993715350),(2508,14679866453826068),(2510,4401152509595623945),(2511,32677944012),(2512,63029288),(2513,12733407892100),(2514,30252810385),(2515,30251761809),(2516,25952349856),(2517,3717731401039385152),(2518,13764334263945),(2519,17349558202896),(2520,8882981316124744),(2522,4511953608862430379),(2523,4330008609187724831),(2524,17411578094746),(2525,8459661823229968),(2526,8459662896971800),(2527,16513107280408),(2528,1016014860795746200593),(2529,185097),(2530,271296174662301883736263684),(2531,8882973799662096),(2532,12798763778618),(2533,15144238000273),(2534,32397163665),(2535,29569924756),(2536,25543392915),(2537,24202297252425),(2538,15969947823752),(2539,3717520298693115407),(2540,8847524773337796),(2541,4548083548042871326),(2542,25953919135),(2543,30254860821),(2544,1903624284602066309184),(2546,16314218419850),(2547,8388202041261710),(2548,18702452138510),(2549,33215337142),(2551,34020119270),(2553,4331349740255232058),(2554,17338546045470),(2555,62212740),(2556,16243344099390),(2557,6697148184820784),(2558,8346679073872457),(2559,33885831720),(2560,6203733590430247),(2561,14252095660689),(2562,8601641915870372),(2563,8174891812573245),(2564,15966585571432),(2565,4185825808144715817),(2566,10106235355671569),(2567,50691225),(2568,4404040660652468370),(2569,16522780655646),(2571,31328406153),(2572,17349579210792),(2573,16592452820682),(2574,17350255041236),(2575,16796194261652),(2576,4367979984651125922),(2577,14389802781321),(2578,285798432680011037745099286),(2579,10068163423646225),(2580,33887213268),(2581,7258857692533897),(2582,7754602149391504),(2583,30249415350),(2584,17350252669128),(2585,25807573008),(2586,17347410677776),(2587,10464725373572),(2588,3418735867608593),(2589,8248633055847050),(2590,17351061132474),(2591,20217629527567),(2592,14177456430726),(2593,20218434833929),(2594,13287603134624),(2595,8882984555962432),(2596,12790563360799),(2597,7894105623395871),(2598,8811378329097365),(2599,20218434833935),(2600,6489131755068493864),(2601,6489096157701104168),(2602,8601228251555948),(2603,32274487459),(2605,33888783034),(2606,3465319681634631223),(2607,17347423273000),(2608,32273441417),(2609,34007774905),(2610,30249676976),(2611,15418981384250),(2612,29978869825),(2613,9912545755664),(2614,17414535352517),(2615,7894510565912640),(2616,15350261967935),(2617,63034019),(2618,2003119425784651268),(2619,2182738192483231761),(2620,16862222043808),(2621,32397160608),(2622,17347423303744),(2623,50672273),(2626,30917873289),(2627,31320526473),(2628,63034051),(2630,3356247166086839824),(2631,1958964517782580133918),(2632,4006810749037784198),(2633,16378902418055),(2634,2183831177381321289),(2635,31320526470),(2636,16383071298190),(2638,14868143221896),(2639,8882776784849044),(2640,8881880747769914),(2642,33881687676),(2643,32125832838),(2644,7516303142908893722),(2645,2217325329199181078543),(2646,16524545215688),(2647,30256766665),(2648,16524544690380),(2649,18224093612548),(2650,5174431337616544794),(2651,188265),(2652,59853449),(2653,61164169),(2654,4263986241247817),(2655,19662107328025),(2657,32405564111),(2658,30254901317),(2659,15410239930920),(2660,8670293209736358),(2661,17205014639759),(2662,9575450418356744),(2663,7894098113757754),(2664,11757019470249489),(2665,25009408650),(2666,48846501),(2667,11757019469455886),(2668,121509),(2669,4186426006743361672),(2670,27425327760),(2671,11687544348772369),(2672,14183645927050),(2673,2309561166894157608074),(2674,63029440),(2675,8918513877615778),(2676,4331351123634725391),(2677,4330505314784022586),(2678,11971017158466121),(2679,8915690462199952),(2680,8495682661212305),(2681,8458294949892684),(2682,19662099984910),(2683,13079559566899),(2685,2310066204542041168075),(2686,30248091796),(2687,19672979750426),(2689,16593392080073),(2690,10103418794548232),(2691,3500503231390880388),(2693,30917873295),(2694,5911824375046506504),(2695,32400837777),(2696,49903267),(2697,2236405857767107429538),(2698,16386830994574),(2699,3102076522762760),(2700,20218437193225),(2701,7049665921187359),(2702,1172794100178552107537),(2703,16930540701334),(2704,27020186634756),(2705,24266312269337),(2706,188199),(2707,20080727443972),(2708,20080727443977),(2710,13210405339176),(2711,8669056259419814),(2712,16315023723140),(2713,2996169743513440806),(2714,936820893883687986601096),(2715,8495335842613384),(2716,4421846912978754250),(2717,53560976),(2718,1140123200426818990326938),(2719,53577360),(2720,8178677567555720),(2721,18973426985476),(2722,1182643179598000991799344),(2723,17333444991528),(2724,7046786139042313),(2725,3608518558708175368),(2726,16106311734922),(2727,25543126158),(2728,54357663),(2729,24202295128593),(2730,8178677569393348),(2732,31333126341),(2733,17418424776337),(2734,10280716258265604),(2735,20080190573060),(2736,25952346257),(2738,16040811896969),(2739,3717661038484198020),(2740,20438914697),(2741,17347410719248),(2742,26881365641),(2744,1588263179654541841),(2745,4439649722871139991),(2746,1847562069064063160840),(2748,5840507096467247620),(2749,16040144767620),(2750,41759374),(2751,2143575159334315774473),(2752,25549696675),(2753,17415879105211),(2754,59093151),(2755,30249680048),(2756,595893866128010996590129814),(2761,59081375)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34868,get4 s34868 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34868 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c66655997614a4d4d267581765bd47673ca876661347eb03b87eaa21528f2f6a961205dc862058a9e2aa963d4a0dfe63bc9fed49dde523bc9e4949ae9ee7ec52274899dd1499c4967ce52639ed9741330cc1e33e8cc2a5b8d81489d22684f524f3de991548bde0211fa1fd489c496809521f6e7804d47fc68e0c951c30c2811d46ed9a26678f3266651773d2922d3bfcefe7524fd76e29d522849d413bfdd523ad9cf9377dbf61229d0d349c472a1f4cab27e8a72297aa621f6807a220400f31e8fd5000c00e7129c5e0009bdaa6c84de720475707ea86d103ca7a297a939003c0026f68f963499c9210380026f6808a7249afe29c8a5e8da85ce10a9c6e7158c4e71e887e3ad84a6003440f0009bda103a38a71e440f6df80026f68756715a36a71b8a123499afe016840e0b3a9b272085b61f19c51103ca722978d2632a887e6bf89fa103a62d1d5cd266df8a7a297865e0c98d266bf82d60009bda1048b2227e8a728da9c6e284957e11d84a67099c7a31384fa32384fe1d59c8a24d963658a8d7a5844d270009bda10492563499c560009bda2ca8b262c18dde1769c92a5ca9762f68c5a1709c7a7178f1a7209c521b78eb63bf981e645847a1b886a270999a671980b21cd8455377db7e6d08d2671580026f68b2a2c889fa29c8a7aa5ca9768da8c6271e9c6e7248a123ad97f611e9c2613fa72624da40213d9a6608283aa2b981765c74d270009bda1749c921739b7ea5ca36a31685b671b9c827179c523bf82612f0c07aa9849ff30a846631d8cc51d5ce0e3808d251b9d1ba48740030009c5d10fceae20c9a0108bc82e4704003000822e396843e2c98b062978ef64938f121b98cca2eb873b2378d691b9cb262c18f1247fa8f9000c22e396843e0009c562ca8b262c18a5e1e3878271986da3c48bb67178ef62808a061a285b271486a260d422f10f800271587562c98b2a0009c56724873a16f86de717843e28089fe27e8a7229d8a7a297822e3779c722f08e0e37e9c7a6379c6e21c88221039b9a1b98d56a9da4ea32984fa13d9c660ea875e48546e70e199ee64b86e66304bc310f840e2f04ddf1ce843e384821e2f0422f1ce843e2c18a5e3328bc22ed822e2eb4ccb2c18a5e9b54bc3162843d1d5c78e6e6473b4939c5d103c2166e64003717840e0009c262ca8b262c88a7229e84fe13e84f672289366d09c660ea86da1ce857a2f08cca1d596c1332cf2a9eb4bc31ce857a15f8b2a0009c2613d8a7a13e83aa7199b4229c8b2213f89367229c5e2f0871a363924e370a3e271e4bc30009c262808b2a2c984f61b68a067179c661a89c5216c844629e84fa0ea8a722c884fe24d9c8a2f08f2a5c54bc31ce857a29e800270984fa2ca84f60ea9b4213f9c8a23f9c721d5968e124848e71e9afe21aa3811d5c00270984fe72284f63ca9c651cedc5e0009c2613d9c661d58b2a2c986da29e84fa0ea9b4229c8b2213f8936722873a2f08f2a5b94bc3489871a6e688fe05d9c7208b94b11ced8a25ab917605d858251d443302681c603d400f20b97b5000c9fa10c8002003850210fc40e717400f717800e103c4d6712400f117840e0039c6e01b9b42a3a9c8a1418001003d01a44490163eb845e27e80862f09c7210f9c7aa0baaf66bf880e017809e1ce800d2f0c08627e91722359c7a98587de31d9c922038eb6332443f27e98de720808631d8dde3318cc22038eb69949c91103c40e27e8431000c9fa000843330f8c3271b98de72040030009022402840faae8066003db7e0d99b99000dc6617f845e27e800e3fa9006000a54210f9c7a2f0aaba01b805e71ba82e6bf400311789fa000809eaaeaabe6bf8c3e71ea82e71b400f71985fe1178fd671985fe1178bce4989c52103800e10c526371985fe117841e10c80a20279b426bf925701c89fe281812aa8352534939c161349bd9493c4e21329c81298db860b59b19263ca5e29848af07288ae263524b31ea89e490ea4a361523f0b89959486c98226299bd46ed1ba47f8f4648652372a8a4793dad22e6b78f6a6b9522f3cf8f526b646271888626776521f47f99aaa3799a5486cf32664521764b99360f596c5484da023db99e9483d20e25e8972530520f52d898a66e52074359a05480c7ba6ad51ff46e8f563d28f3e6b342e30b89a5947ac96e79650d73d89a09422d53a3cf953d1b0d93a1ee99811afc6c21af498f460882642290d626351df397a9d9476c82e79a51cf20b87c1471c06a8df4a932a4aae5470c0629774f8725a8f850d4cb520d4426330d826120dcb4a20d43c32af83c1464c7329ee518330baaf1088c2229744b570118b55449e5a69414d93340918106cc3ae06c489f2278d9128bcc3628b46af0f686ad448cb5e9c2511b6ee804d051c146a7050bf6f2804d3ffdb4601345af6c585ad114eb021144f872a9a40d357c56642f4bbf2d09125036caaa0364b57010a5212abcb4a9b84a232d5a56d272c70e60a494f0a4a64d244c736a43473b0b580f9) (ReplayFast.packedGroup 6 0x690da463cf8f566905a476918f6e6975b23a8a89e50e7c74a0b0839d6c5c99a95a5aff1fc893e0bba55d063c7f224f818d6bacf6e5485ae715c9ab715b98114ccd11e4cc5a9f7bc9fda2849fed69ac21a21d40f3788a24288da23a03c9ecd68dc8ca2368b3968ce13e376a141254c0e657d42ab25482a968bcf6269a41e3038895607855ff3d896311aac6aa68b8f4a57f9aa568bda9e3d59ab9055c1560d55a2b34e8d366ab59e33fe8fc607659df6788f426775a2725b8011683e6c627a59bb2cb8b321b559b72c28b2e3c4597792184b9245c9862af80e205d89168494e9b267a10e3a6934d651cf326ac491737089861fc891643290d24288fca20f8dee078585389084da8225837351aa2560ac93601355ff5d58f5657f575765f8f466615753270a4c15beca7a96c55ff6618f7a6ae43d368d83d26898f4668b55732d883ba2ee43d30f49a3268d8f3268b43d30f49a2d4fcc95697c43d355c99460fa975257f83d25be957265193f268a80c62b9a4e666d8b5e9c28bba683893a97c53f368d8f4268b43d368b9a360f48f4a65143d35d59a2a0f493f15d5cf4268d5753710994655cda2e3d29a354aed2ba55c52c74b1981d5ccc1461af42ab2af80ea0aa569f0faa705459cd9a459559f119a121546c746368a7cd506e8be50698263d59809506cf3e3db980d161d02665d43ef6148f7a3d2980d031c58603183ee910534b4d8845a118970d4b9df8e7d584be7eb49ef27b92e613295194b9d59e82b40c7031905f02094f210a461381b9ef65a7a081164c3e208c40c7031905e0f885867cc40c7417941a16192e6a04875236c81c25d580c6082821207a879e38a9ea614a936e11c9829031d75616192e6506a812417875236c81c2769859250685864b9934aa0497564179da6128a6624f58d4e5cc936e032861238a83f614a887a0319752813461334a934a161893a27789da26e821a1e8879e19786f6184575716192e6506a6624d2a8124f58d4e41797321d48db207084c260d9db212885924db9756630c21a7ce5757032858638a852a0fd80c6829887a5d4d7be5d49755164c4a23e2859160dc586a04875236c81c2082821207a879e38a9eaa14a936ea00982b3e2a87d5ccc80e97f9732130a0aa208882e82b821276c5733814882220b89ee0849da5417d2e6161941a4f58d4ea04a66241784d612f9732203a5fe865882220b89ee0849de95ccd34a506905e12f84d616192e6a0493d636c97322768e2a60a9362032852a1e7820a0fd887960ac48a30a81c227f913a45ea87e7ad81ea77a805e5d7573350685864b9934aa04905e12284be1358c2a4f58d4e9988db2070a5fe865806e5cc8e2a60a93625d789fe77a913a07a917aa1f9eb560ad75614a80c686497be5d4c71e59b57330869f75417d41a16192e64d2a81230a93d63538d2a9988db207097325d4970e017982a24e89de27689ba086a5fe1e8879e19786f6417882e5d78611417e1f6132a161184d7ae5e995725e897562238b420a788be42b905e18497bd60ac5864b9941a5d4970e017a8125cc8c2a4f58d4e9988db20708e2a60a975e4d8852a9e6582b203883220ba5fe884575f0278c769e257534b98586a0497324f58d4e9988db2082821207a879e38a852a4d89f6a30a84ca7af951a39a880e208a5fe87d5733161846612593625c3820a084879e14a8e295c3de021329de11b7ceda1b753431ec93415adced216c569f3ab91c5506e38a5065627323aa15584d29614e541b506a47d567c9ee130a071546e19a12fa1f9506c5864b9941a37c951a5679515546d41a37c92e6161959e5068df258485864b99519584c5864b984ca1359f6a567c1ee566c786150556713284d67da551b7cc84c27cb55177ce9f7612f9f9552fc7ae1ec8926013541b4b985864f5d19a4f5941a13084de817541b81e84d281053d746696261389eb94f3c5a68e853bf04c93b78eaa4063c553a3a25969e5ad87165cc538f3678cd638a52e72deaab60f8938e4b98f154e3c5862c0879d4e0c132aa652372d292354dfc41a4a5537730fa8e939cce72822a17e12fa1dd39cce7285584d68114e7313284c28184b6b2da8ed239c8f114dbe01a80784c280953634d8a0f612fa1014d8c4d6132a0ed4d0c7ae4d0804d4a5cda201392954d2c3e24d2535b2e1a9514d3cb2ea0da4f94d2c5866d7534326e89294cdc0067f343a706883a54cbc96a1ee88b94c8c0067e2531f2d7898e40e53071559d814bce7165d152eb9ca8ce94b9c1329014aaf2238aad4b6cefa99d52d3038966d4b1d81632b97b93b2c5de0c7837200c8ec94b0c1a676f526b4dba9ee49a86a67db52bf99695854aed5761ee957d4adc69604752b34ac848e126a0754ace1e6121a0994abcf325de432f249892a35d81660cb8f2d15bc56e15a952d4a8c66655992a14aae18e3aba1854a8c67a198959d4a7c2c21d2a6414a6e9ce93ea3cd20ecabe4288fe297a8839199c66655b95665624667199975219d9795)) (q (ReplayFast.packedGroup 6 0xa8c904640890861ef881a20aaa3240a906e05981321469d8e9fc8cf62248d7e1da84ba465869e43287261c882a218290f9361c512850413b466813a45c8ae2361a1fa819a202881a1fe20c805e30c8db644f914a4218fae460a1f6021a646070975e03da05e02685127af4d872b897ca622a0b682ca0ae33e8c1e31c8832a29913a45e910ea8ca05e1449eaa23f8d85622c05e136a2928a6883230a988aa2951734669172819a20683fa20230c805e87fa646021a1f620b98c36228db545cd19a5f2917282c9b827aa843282a8086630a6451f8c80e1f85b8382da0b230781f6991808682a882ea29913a45eaa32144a05d45cd19a136a29a45c9ee210ca282021a112991443320b843145ccc2a13681f6991807e0219f268a0882e6e0a8a504ed19a04ea16645ca1fa880a20636f8cfa4929d8e7af517304ea166027a12a5f2aa3240b8fae87984da33ea0ae49291727aa61e78a4a0b6074805e03da18f2038826861d14e8a0616704e80d2466a16687e9ca2880a2068408c8e1449ebe85bdeda22ba1f5859c13a466a05e1448faa84a8e26034919a7f2944e60582320f983e26008f6e5e45edb52f81323128086453a3967eca6468bb89fa08c8146858537784a8e265134fab07481c67b6413b3ea813a819a202881805e30ca16ea3a9ebd45cccfa859413b3ea917284a813a4dd57cb8a984da82e413b84a919a04c81f604ea6467f2801a9c097ca411981623c8d3a06f83b67f9413b46681f6991807e0069fca04c8db241188f206f813a42a93c21b9616f880a20633e8dba859d19a763cc7a146a886763a7f1490cc7a490a885858c36a0d78b397ecc41a8c5a4054ddd19a7ec9ee28a9a0b68a0805e4dd5fb3136a0ba7aa8cfa31eaa32071903245e907240f8d8215d8f4a7ce821a7f29089411d19a411a2a6a8c903241c8bca1468f2a9fc5047136a0ba33e9fb104ec9e206f813a2d883ba0dc4fab46690463eaa2028818dba5f28d3a7f298153eae12a817904646697ca3ea9fca82d8d3a605605f817a02584acde6374a2a5849e6da843e4fa8c35047466a10e82da0ba411a025843cdb2466a05e3eaa2028819047143a7f23ca9fca6098d3a5f54fab466851281e809a01781c6136a2a6143a7f23ca876a15d904640f8faa44380f62f2880e23ca10e844c21a7f9610f50dab0e27860ff0869f9583bc576411900f4038425826df260d99fe581edebe1369ee1817e102136a141810cc4633a603751694363cf9455804e1de0b59f960d99f0d803e30e1b96007083858a32f87821525fff310841a02ca90e14480728ea835616b5ff731892957dec86a7de5fef02c991d7decdfe7de5fd73838c421df4c2330ea68230844330188c2610ca786a295fcf18b8a9508ace1621a8229423e746045884e219908d647c072084991d25fc97e486c9764865fcb2de9fbb61593bd0e0c382538562710480be5899fb70ae80517ecea32a929c5d36dcdb6a285f8b316a9717decc82944497f25f8972972422b08a89f125fd4e225f94b57ddcc5697f4c7f5ee8d3a5e840a731f80a610e50f72a890f57dbccd248d5f6b284a62d7bcc0de7bc5ca701ca86d49ec15249e59cb72999ca25a9a117cbc96a537543351e80ea50c5ef74f895c2039956d4b4d2d255380e655152d303792d17bcc0e25eb568f03a94c157ad3f603995e9503d70a5c887ba5bd47031c0940d43fc88e43f55637bc9ef67cb87025a3942e03795617cbd6b2719940d7bdddbe5525ef37bca892a8d870e03a95617bcddbe578871a5695eeb7bc9eea9db99a17bcd6da5cf87025ae5eeb1c3871a62a5ebb1c6870e62c5ea32f78dad7a6c336a5a5e9334c8d3a6944d1f3478ee579ae91e5b250ff2e390fe3fc90c698651b746d8f1a90193d5799c0067f958732f89871796c8de6c25dcf773964e34e9601773cd3234d960976fddbe50d80ea5245dbf03880de5df5d9b17186dd75dc1fa1515d6335d9dbd724cc7a10eaa4a3605c8b32e99e51f1c06a1f15c87a4aa5fa9924eb73ada181720ccee87f5c7b396a7f971ccc3e1095aa76a98ff971bc0e20399591719c0e20399569717cc7a3614c3701a8c35228d4be228551b06e95194a8c7524a848af01888ad473cc264734a9329e8a91460c06246051730219171716cb4a9875c570eda859714cadaac45c4ba88a5c1709ea2208f5bef203aa956e0c0666e04f9b11f8f990c1c3069264c3730da3994dcc94a4dc5bdf30aa5496f6e3a63c34fcf034aafd3b8cee23f35bcf255a125558d5be1bf9561492c8fe4925aa74339aa547fc2b247f5bcb5928f525965bbb6a08f526a45bb754b8f5254f5baf3cf96556e9cf566465aa72239aa56e7cd763895b9b1eb87b260a42774a582756a9c93e46550274099aa528cc98628c5b97037867a0ba50273cf90266a85aa74099aa56dfc92a0134537105841a14d5b774198d61061c04e0615b6b3689b156d5cb869995b472c4a4116d0cd2a6c2489f26a889ea0da9cd6cec77a88c5a4726c8e7d) (ReplayFast.packedGroup 6 0x20a64684a816604a846a17485263c38cc23878c7a35f879e0ed83ea0f685b61b39c369a5a596ab5964e7d6973931ec56a1da8c7a54c4d7f84a808204a8cc238785d23c3852602f84124c5999e0148c7a09b85b695386ce7ba4cc302fa92e1a28cc111ae12a11a8cc234fcd3e791849a88f4d3f128849e7884cc33239626330931615a91ed330c04e1ec8c4ea818ce921ac0a6020a64684aa38a387944e21a854233085d23c398164a087865e48f626b94cc309282a23af981121ac86a17485263c3981631e876a5e4879e0faa74131ee2763bca27121ac46a5e4876a1de852688c46073d88f7a602459f07182d67a1446b14987950a8e242131a17d092e19e131a299029d19a029846a819859e18182a2092a102a00845e87fa1deab2886a8caa1fa389a2028818dba7f288927afa68a23f934669c489301c81322d1851a194aacd21ac86a047830a7e542a3167846a0a8424b167860611a9ca20929199181c46a181859f31e815a029846a8198c7a22aa2064669e02118a102125a1fe143a1f23ca8c8e144a20236e8c3216788d6232a1f635fa20687c8f2a727a20272881327f29f960d9a1627c3a4061b29fb28768c46224823a88280de3934c7b11aa206466a0660299e02118a102125a1fe123a1de143a1f23ca9ca232385127afa20236e8c7a7e5821a85ba1f931edca23238a921449c9e880a646330859e00680e6037a92e18ba72e1a395f9167debe389a1fa072953511ac0a684a876e1558d3e360859e817a802116846a82ca08a31e9bf6466aaca7f28dbe389a32a38ed51e54c8f5e9e34dbf04c8b76232991e21a80aa15186be65d459f0298d3e360876e466815a092c0b201c8132106810e0458ada194804e014a30209a8a060a9824a167a921360c0d215497ca84a919a40a820a7ce845a360a05d363c4da8a64d830848e26082850e9fc879e3ca99a134fcd3e0568d3e5f2919a029813a0668f8a121849a822850e9fc8f2a1db8c8e2a48512155a12a6fdaa9e7ce953638989c62328132858a40650b8a8a54a4d3f5f2919a029813a0668f8a121850e9fc8f2a1db8c8e1449eaa82d85563309f3a086a0ae22b9eda82a4cc37f294ee34e954131ec20a7ce4c2f02c8072084908d066c19a76c84a282c419b1228486791413b06684861169dd1029c13a029a2028819e0236e860631e8e2687e8c2e7afa68a23f97e130bcc7a389a2028818dba30b919931ec60601ca2028818dba8198c324668132106821223588ca7f2a1f601b8d3e31e9ebe35f906e7fb80b2143a1fe014a7f28b88c723ca9ae23638cc2266a69531ee06601ba20236e8c3233e919a144851a840a7f231e8f2a360900e4574d3f084807204c8e1e7fb906e1469041181c072466a6460a8c20a7e540a7466a12a0298e2618197ca0a8a0ae30ba68a7aa81ce23f815a53e42a35f2919a0298e26181a12a136a29230b89fe05682a130bc51a44e49ff8a481ce7b8460704e919a40a8f8a0829f3a1369fe5101c51a89c40a75f2903e23688ca84a813a466876e27fa0b676c807208480a61019fee143a0b29fc8dbe31c8f2a8228ebe33044076fd813215186be901a1627ce40a7466a0b6235a0aa30b87a633e9bfa6fc88aa14685129fca0263ca90461018c7a360a0b2457915a3308f928d891363ae8eaa3ab800e0298d3e18086063bb8e3927fc8d684a919a1369e4a8a0806e30f89fe41b9fee1438e1e44ee7f23ca981941be07aa3aa05d27fd19a13688d68a088aa144a05e411a29a27f880e2d149ff30f806e1ef939227f504702a991d410c0aa26789c206fa322978503f04e903e0868212761503f04e919a40ae64601c8f8b76c84da7924dbf02c810e0c29f3920ad28a04747230c29fe505bdd720d99d8504ec13a05b8e2620a815a819a202881a1fa36f8f8a1c8a2013e2e202881a1fa36f9ebe07282a120ad7ca04e815a05b882a82b81d24dd482b04e815a05b813a389a12a136a292074919a0a88512146a1429fcaa321da8f890a8e07a9a2a95505bc2a2881a066880882a7af8c32017816ea3aa10105bc2a283f813a23282a2881882a7af88d687d87a6819a2028818dba466850e9fc8f2a05b945935fc7ae60a4893311a20a3bc954105bc09a01784027279ca204c9f960d9a1627c3a4061b2a1da08eaa52401910e005816e2f2482b8808dba1c8ccfa4668512763a1010a8c13a23588aa1c882a25f2882a82ca0aa10c9ea920ac4da81ea29a10ca2811c8e12a04e88d622a97ca0a8872282da0aa7aa8cfa30b81c620aa02631eaa32408903245e913641c903e34f8d823cf857520ae0b6235a0aa30b88ca22a815a323a0b633e9bf61db919a04c850e9fc8f2a1da857640f904244391362f28d3e23c8ef2013a0be3119fb2858879e52c4723235805e136a07a8a08c3e1c88727a3aa1411c8c8d6136a28230f81c6017919a143a7f21daa0ed0a8d7ca84a893a46682a282d860b1448cfa763a0250a8d7ca84a919a01784da7479d168a08c3e144a142))) (q (q (ReplayFast.packedGroup 6 0x298aca5a7815a4dd855642a89fe8e28e2e23589c2195851e3688d761e883da0478249195c15a2dd87961e783da0d985d228f865527fc8aa46685161478522817879e0f689fe37f88d62708dbe393822e0898f89393e0aa136a28136fcd8e82c49ff27f84da82b81ce7aa4acb1b989c690fa2e69c1a42238ba41a0d9902a466851e148a7f21da8faa15aaaca8ce42630da82610b1ce4e36f4263a7da16105bc2c6098816e0f8808210a8bde15b9e6505bc2620b180a636890aa4df962638b816e4d1a846278900e02987a21e785d214a8aca41b85ce44d506f7f884727d7500f05b80760f683a3ab4816105bc04e10480a6020816e2d8938a0fa8a6629b87a24a1879d05be9ba0298d764dd824a16885d20d9a83e02483a240385b605b43a341b81c60a8dee21319eb5092c7a234f82a20f6824a3af98065a1958a0e897e5589d37e02982c60988dfe40aa1e24dda97615a537f40f82c54a1c52a033a3024a151833ce9a59098c2c602986e690f8b62917902a38b89b2367903e1b9928a047a39e10480826b9a9ba460869a17485ce16d8d824df816e80d915a589416f071816e78f9e1a49d8262794537f0138b622e48a9218b8446202a3020dc8baa2a59d1a1318001460cd3e0a8824a1de8ebe5e5502b3208c4e33a4fab52c94ae3cc94a90b1c0a646682c63ea886b0fa88693ead19a0b18d1a15b9376466852240a81c681e9ea921ac51e1e7465704793760d9886a41b456f04caa9a9e6456b3ea9e420739d650b1c6e64a2856a1a68b629179ae690f811e46682c6a18819a15ba035168ceba7a3456f157856e40a42c70ae8b629179ae6997928a90f811e04c841a1958dfe26c8c6a013851616885ee0a283660b180522ed8a6614880cd168c5a24df46579588366192813a80d906e1488fa915ac6e62d8a45e6b9928a90f811e466813235d918238b819a26c88a61458656396851e15a97825e2977e5e5a92a5e15ae74688a230d98a21195cb6217c85e20d9836209b851e2ed8a6a29b898e19586ca39485b1690cc0a4a5518337fa41a958846b0d9a339029d1826909ae611a80a66c4a2e6880a20636e908e7205a436b9846a0299a426c4cf963c35a43690a2016bac4a611e9e0284093a701d9cf5460dae611aa2028818dba029918287f93a64a2908e452a1dea328ebe6ba9811423d28a8cfa20a42383eaa3c508f423982a6bacebe666867a59253a7880a20636ea9ca690985645293a5690e20636e913960ac5d287753a7877aac21e887963af952e0f683b61bd9a4a6b0990a25d964a5cd8b42a91a5394c3da4260a51bb171a1d9465db124e9930e3d2939d38edb162999c6911ac0a611a9ae6465815a6baa12a38e83ea468879e020814e17483ca10a8bdeaa6a1a68d085564104e3b84a80820f28e3a15591b9030c1be02e80c16cec3e69d251976b980a66cea12a02087a20fa91956e0cc6210a5b3b6b9846a6bac15a9c05ae7029a38a3875ac73d1974946ee7fe600517746e91763da8f626b85a9f5298f4a54b597702ba74604382f21e8588b0e1992d60ad9566568f3a652581784386e55f2c3d6502575f514945a3d19449589de3e49d8319566c69a18892e9564c77a50d553351093ee03a94b94e4ca6624d5377ab5a33654e52832aaaae115ac76a6ce446b029846a4a0856a084820a387808284aa562465c42a318894f3c3913915ad28211a80a6020a646387a12a15a9b0a3c385da9149196253928aa72456b020a64615a913a4d1d28a878811d15ac94e4a285694a0c46aa5d80a5465c3da253e926043456ba0c8e3a15aa88d11ac0a611a9182387808284a8412052842a8da8bde2f98c623c39282253937646583e21e7aa9a869a3424569dea1319e49465cf0e84a93460f991954dde12a3878f0e4a0814a4dd83e21e7aa9a79953773c3a12a05293464a28c7a1a65347a0c8552a23528334faac242351977f89d867f99fda3199f5d460e38a029515b128846e84f446b029846a45640bb02e81bd45cd2767949d720989e19456c082991903e14f514b1748f0d44fd51e54b8f4654d513b70da6966b19ae144dcf0e4a09a9e5fe486b3bb886a607508f60597923d8981141bdd7249d9e5278f8a125fe504703897b940fc08297d4fef3fbaaa53bbccc27bc80e23ce97bd330d5823ce959130ddd2a7418a126e1486b21a80e26828f4667b486b55783d6590456f76f956d11ac86a0298082991a12a11a8cc21748f0e30d8e1e15b8eee403903e410e75e54b503f5668eb9403dd661289edd15bc56a54c8f6215b4eef529999e49d84a20719edd30dc0a6020886a33085d23c3846a9918c8e31385ce751894e16d8d8230d8ce233a8e2627485421e18ebaab5928254e4ebb0719d8530dcf0e30d856a1da8ae67c7861e1a6928a393ce4e54e8f7a5494e4f3d89ae930dcf0e150861e1a682ce4a28dbe071816e78f92767948c367864dbf52b94aa3d794a1360dee27b59e867b99eca35fcef20984cc38e28d3d31ec4467ed446b) (ReplayFast.packedGroup 6 0x13c88660859e65219cb7a3c58d123c3aa7ea9d8d9ea7340f336f9b12029857e03c43931e682f20e3c3da9c942f721aa29103ccdbe03c80a50bcc2f282c9db2129a0890bcc2f2123849279142f388f849678840f31608b7a61593be3c58ed23b58b1a2c99b0aa9faa760bca6da385a84293e934e453a5260fb8c8a323838e152886603caafa3bb8b7a0dc83920bd40f30a58aca3bb82ce0dc8de603c845e5439db1219c866abea4ed219caca1a3874d0e3ea762a0aa7e2de812a14081be8c8823e0dc838e0bde72a5178add0bccdb238688662de84f613e8f162cb8f0e0bcaafaaa7a7262a38936278914a9ea42f32de98564efaa762a0aa7e3c58ed62cb8b1a2c98f0e6c28aca0bd8eee0dc914a41b807204582f20c3a92294ca9cd452d45e985506fa6da63648042f72de8f162c68b2630b82f5409e19282984ce89c42f72b28b7a3c58b1a2c99e660d982f60c491fea4848672a08b7a61593be3c583ee0a5902a32f8072045810e1528f8a203884e219aafa452874e4668626207c47a119a0890fbc3ee207458740985853bbc3667994d7f40791723bb847e8a6a2a27c88d7e8894eef850a14a7bf8d7e84749ff27fa86a3bb906d40ad02a489520324d89e10a5c296850519b82c84ce867514b8a6a0b66f7a14140ad02a119847e76c4f9b8a9a29a82d9e4a8508c2a3e651371e39e65330ccc25634f8b4239ee10e1c3863e28f3e67c508f7aa84ce7ad49ff42389fe03a8386530508f03980de0e195e941bd80a6098f565e6502b82c9e46118a13d407e27e78f847e84d4e6b84fa026124a12136fc16e0294d833ca9c911f4c7d20474c9782a84ce865486b86684ce82b429780984ce83d416f15f86e5029c0a605b856e21a8dbe0a546233b4a6da4a942973c382960579fca6e091990a5cb5e3c39b0a41b82960f985da0dc4297407a1fe8808c1e3768b5e3c58eda6c29c9e7288d7640a880e878890e2b4a95e0eea4ce8c69eea24e8c9a3248c9687ca102776874e14785320a586228569ebe360a1de8d4867e39a502b407a1fe41ba202376928a452811e8779e026ba92bd407cb5e7289c9e6c2a30a3c38c8236ba95e8b74dbf21a856e05b80a62d78f1636f901e38b89c636f8b5e3c5901e87fa43e9398db23b48f0e4039135407ced29b69a424a94e4f0d7a30a098486b15b901e05b80a6727a202728886a393a1fe376908d393cb623208c4e337890ea57835e8c6486b880919a21a8e4e87f486b376886a45d4e4f3468b62393501f15b928a4078e2e27189d2277816e87f8db288080a644da39e87d902a422a20a174a1de3af9aea5fd97ce1ee97b5422ceae3bc908a4809a5544dd28a466a06614585226b9a65e8409ebe87d9bde20ba5aa780508b3ab8ef2680502b8e78a35407c56e029816e37fa1fa90f8b624a2a56291783ea3ea902a047919a78085224a14fab3ea908a3d88f4a5504f8b0e199ed15bc16e029856e4079b12407a20244e8dda3e2a1fd407e202466a066145a102407913a4668516840a0669d08466446a1fd407cdda378a1fe87ea742a308c771189e0128fd01e8b78a3d15bc16e88080a65e2856e31da79a8e2a9e214a815a87f8e2e840a39e084962531dcdbe0298d9e3658da2013816e5e2856e451a20231da1fe3688db244d5147a738f0d44dcc1e4dd98167af9146174a20a3ab8ef244d81766a3514787787963af852a451a101605c08214b853204aa1021e5aace1749e02882847e3abaa8d31dc0a605b978a8e2856f368804e3658db236f919a819851e145852215b879e8409ebe0f68366028981687f8e2e1198c766f7843a2039022278822642188aa2359e024b8a1f5605e0667279ca237fa1fa6059e0207284625d7581701c811e21b885265da84238f8a955e2cdbe0298d9e5ae94f21b956bb4659815589de024dfcc6687d52870729ebd44dd1360ed9f9544dceae3bc9741379c30e0bc8a9536fc412106919905bc0a605b8f0e3e58dbd360d94e52998aa5b68d826594dbf2de8f16344919a145851e1488de63c38dbe1e783ea9d09042446cc829f74dbfa72911a36f90425e498123d29819446cc8236ba2ea8b7506f2de98564ef9199379cb7a3c58ed23c3900e3795043410845a11ca0b1410e026122a13d403c4127fd4de7368804e3678b7a3c58d123c3919a106a9cd360c3369e0416f029816e360815e056900e41083ea379a56210a899a2f69ea1410d17615885663ea500f44e85664dd4ebb1c5871e5ae4d8305b80a637984123e28dbe45d913a4e283ea8788b622998a6e2b187a21e7a56299785d214a853217385b636083720cf8eba4468212a9a4ebb44e91760fa93463ae90413e2cc4e78b4de74668d1a145851e3798b623938dbeac39175393cc8233ba95e36b4de744e8de69d0a0b6116a14136fcde637ba2992b2c3fe79949ff50194023ce93f5195e5828bd43aba389d01092e5820ea416f05b80a62b2969e056937615590aa27fa38a38b88d62708656147824a1e19e65092c16e)) (q (ReplayFast.packedGroup 6 0x2a3838602d88aa15b84f613e82da3e29b9a037838e42586262358eed08ac22a4ee9ad23cd9acd08acf423dc8f5a6b5410f330822902eca6273840b715b80b6029810e02e84f29d0913a68c8fb208ae29a36ea29d043c56e02d80a602e84f29d0913a1ada8c221a40bb0e1856e02980ba9d08f9a34440bb029913a02ddfca0a580a604380b641b8dda82d84669d040b715b80a60e180f22dd8f16043822a2c68b267f2814e056815ea39a6da9f78ceea449e2e3219c129cba58202e80b5043c38615b9fca02982da21980a60e1856e0b69fca9b69e2e02d8cbe39a40f3029856e1f5856e04380f23e58f0e13f84fa02080a6058813644e9a0e1ad40f3043808215ba38a0298f961ab8f0e08789f227a8a82058858a1fd81aa141a742a07913a94a9a3203c895211e847679149538908dda88f46af15b810e02986ae1f5c57aa7246af3e5a36a020926e10a8c1a3c3a38a1f5a9ba2a0816216286ae04a887a9118951330cdc2376a2a5043c56e422821e02989ea27c87f60e1810e13f84f613984fa06a9a0e0588b0a2cb8b3201f80723c58e6e0dc8a8e0f6878e3738cc212382d6773a0b5422c38604380a6422856d425c416323a125422c4fe13984fa15e86b60bd8f8a0e3951e0e0a2ee25f438f0728a8e0e39cd1407c20e01ca6e9330c79a37383da0b58cc139bdf067be84ce7c94dcf85fa242133a089043c386029856e0438dce08789f227a87f69d0821e39b84f23e6c2963e6a8c241b8fb3376846682d4f9b1888c9539bc1aa91d886939acc961e38de37d79d861189f39373c10e1ad856e13c8386029a742344c2f60a58de282d845e89086231e39cd1043c0a604391390c1c78e91a422b1ad911a1f5410f15b8b7a3c59b0a3c383860298d1208789ea27c87f62de8a8208aa74240a881e01c810e1e383060dc422b087aa7ea9d89ea27c87f62de822a18881aa058a74201f8c961e38371344c56e6158b7a3c58ed65a68d120859cd1344c56e6158b7a3c58ed65a68386029aa76a9f8a820bd8dce39a8f8a3449cd201c83da0434e6b32f902a9d04dcf6158b7a3c58ed65a68b2e1888cee99a80b604a850206f823e95540b702d8549365c9864834c97325aa668484c973258462543a089325ddb21179e2121ac86a36ea0b68508462792486b851a0ba1189e4d1f5c7d68a48dda8a347d73788dea8a647cf0c083711adc6b68a58dba8a446b73738de28a94387a7280a715b857e02942af0f69b2902dc78a73440a715b80b613f80a61b941170d99cd1029c0a602d9dd63c38ed240380a60458b7615b80b63819dd62cb88ee1f38ed278284f20568296380906e38182f62038db21429e5614192963e290261079bde821a04a1ad91ca4b2895e4b5424b0e19889045c0a615b80b638192ce3678d96045841245186e5045c0b6029856e05684fe367850a13c8e0241b8f8a0a58116506902a2078466047a0b60c28005045c56e13c8e0602982f64b38e02056815e2dd9dd63c38b2e23ba6521f5a10e344803604540b702980b62708e1a3368cd60ab824a10596b90abc41a5ae424b02980b62708e1a8e282961b9856e02980b62708e1a8e282f60568cd633692ce1948b767759e0a8438b2e0fb841e23b885e39b846282ea04a821824a7aa85024098f2a1ad92ed092c1ca23f91e102dc0a60ab8e1a235815a05788aa36c856e09282ce02d84f613984fa9ba86263e58f0e1b946274098f8a41b8c962a38062026882e4b89082425910e3ec80fa125a0ba82d8cfa31ca3b102dc24a029815a0ab815e21a81162d180b618986e5207ce6a207a23e117a0b1189eafa0299dd67829fca3c3854a3e5874e41b83ee2078316189486b21a80a52b3d21627fd2123de8f6267b424b029856e05682ae386899e013814e05789fe10584f613984fa2b2833a09249ff029815a047886b0ab8e1a2358db21b99fca3c38f9621a42af029856e38589fe1b992ce053815e2dda6da7758b2e23baaf62b3901eaac82ae0a98bfa01449ff029815a3e68e6e27f80a60578b7615b8e160568f9a39b908a23b945eabd508b2cba30e27f4f9b029815a057811604782ae3e6aaf6312a37228986e6407c9fa7758b1a4ba4f9b029856e3858f6f2dd88ee2cba00d39bc56e8e28e160299e4e0048a8e13a84ee7f29e3a7599cf23ca88fe65c9a963db9a7d31fd43e5e880e255d486b21a8c95254c11e3e6895289fa136407a28a02798d9254c9524ae8c7e8a6a1a28509ee220b8e6d31fd08a31f80e20c64953254908a8a6847e850508b3bc8d3a8a8822e85249530c680de2544f9b7929e4678f908a794486b41b829621a8f9a20b9e4921acc6621a9db1325cc968a04d7f35f91351abc10e0458ada1ab887144de27e20c9e3d35fc8222099e4503ce36a17385b635f40a7029857e03c486741b913620740f3029886603c506f466a2993bbe28e82b84967904de7083811d36fdf3a7d784667f8486721986e5344d02a5d781ca2a3ddb2792886b1339de9207c81e39a4867) (ReplayFast.packedGroup 6 0xd6c0a68f780a10b6c38254741574109e0103cc156085820e029a9b2160857a03c88660298156160857a02884fe08782160d69fde7faa9d27a3415722482da029a9b20558e2a084819a34f41570298c420b688923ec8e0a0288c8e4d0a9b21058d3e05586e63558d4293aa4fa2808dc6a4382322408261055c0a631080a222482da4d08416031859211187361508d0e8ea8d6e05585ad164c2da02980a2382a90e1644d3f34f83ed224c2da0298df2a6c80a214a88921b9908a1ab489302885160b680a637ca9b203188920fb42db02d80a6a6c80a227c909639ba9ca9d082da224c892066509702889f2029a9b214aa9ca9d0908b1e7820a066438f0e39949250cbee35b438f0e389662509925410ddea12f9db13dfd93e3d1993539ac0624734ddb1d38541268cd562684ccf25289766584cc30568d691d5cade60f462773199e668e893e69c434b2de833e2ce41ff8a39e4220ba279043d9b267240a302980a271f834a9d0810ea6c81fd043e742a729c7ea6c810d0d2c0a60d28c5aa5c86250d2c0a60288dfa37c81fe1ab862601c80a20298dfa0d28d4e35580c69c48f8aa9d813604b8b7e3398b7a2ce8ed24a5462702880a637c8dfa18986ae0d280c60298d560288df237e86262a0aa7ea9d856b03180a63558d4e37d8dfa3408da236790aa4a5a4fa280975ea20856a1689ca2098434b0d28756029812a07a8072298475702980a237e8df218983ed0d2c6e61d580a60288df63308d9e37680a50adc2b60d24cc31eb87b26df489308295151d5c0a60288df237e8891028ccce1d58cc207f80a29d04cc333380a23308756043a741330c0a2a724297314a409088c29648f8f4a3d59a3d028c0a6a6c875602980a208888de38a47cf00ba6e5088c57e02980a23558221028c0a21d587ce07f86ad088c22250640a30298cc2028a6c28ea4cc31d587ce224c1fe0fb47cf1d580a215f83ee40a820e3e24757029a9b21d5422b08a8f7e3d28f7a54a475702980a239a87ce1d58cc23108d0e04c8b024108d662248545330c0a21f387560298d0e1108c42358a3aa2348b7279b8eda0d1a7420c18cc212a8b39410cd0eaa69d761e747570298e0e1f38e6a028a3aa2c080725d385460f687553e6c6be15147cf029a9ca3838e6a0fb87ce3e64fb3929916633a4f9b029a9ca1b98d560288f8b04ca47539acf9a39a813a9d04e6b3e68f8a39aa7413e6c0a6383813a3e280a23438b0292e86ae0298e0ea3187953e2c0a6a728e0e04e83ed3dfd53e3d5952139bce6e3df4de304aa5cd189c626378a1013dfe206370a1fd39bcdd237ba29d378c6264569dd1376cc5a1048d424a64dbf9de963d333e9b202949a32dea5bd028c0a6a6c80a10e3d92e24f99610e1c386268432729e8325081cb2e8fa40a3333838e08180a234fc0c61ab438f0e38ccd339dbf672784be000438f0e3820602880a614f853a04a87361cb8ce5344c65206f4ce71aba712008807e61a87860c7438f0e38ccf081a7410e3c57e0284207081813a1f3820604e81fe028a926647838d330dc3a6fd845e7384c779dfa5990e1d13e3d3a8d5081c2060288e6a8018cbe152878a0e149a39dd9521181c14e09aa639081c20604e86061f3c20a9689f39181c0a2081813a07f80a6382838f01c853e14e873ea49812a2d1a86e06f88529c78b0a2cc83da1f387a1081c0a60288e0e04340a3a7280a20fb41ff410a102a00a1fd04ec38e04ea101028c0a6028853e1b98d5604a81fe07aa47507fc38e4d2a025028c60603c80a2162820607f8de1181c0a218183ed207cbc246946070298e0e32f9029028c0a2a7240f303c86063dd8f7e60146076008f7a604435b31089a2a4c8ce5028c0a638380a27ac9eaa7b784660fb40a316080a63848e0e36c82222078c760d6a1468a7a0ba8a580a230a9bde623898225b860635597c50d6cdb20d6a13a82ba19a8a380a233f8c2a6238f4a724435b36c88fe0d697de73ca4a65f1896e5eb435b23f8f563de89822f2915e0d68f92333a89e84f4c775128f56516481f36c978e50d881e84ea0ae866a28e0288c2a6238f468a58cfe724481f25d895e5e0a52e5e142230298e0e207902a160807236f822200b8a639c486e50bec0b20be86920c5a9210b6c0b60b689f2066820a143879d27ccc8e9f7495334fa1fe87784a6780494f0c2a6b5066c19a8199e02125a1fd21ae1f620ba1fd1f5c56a1f59e01219dd864999fe11f5d28687e45a31689f951adc0ae46746af71196663d78f32603462748b847211b9e4515bd4ae03999390e3c13a31da0650e1df3a7d7845e7f04297656994a3d1995108ad4aa52c8f46528410f207878e36f40f35e4978e3dc979502dc22a44e40a703c80a608a9b1202d40f302980b63e5894d02dc56e02d84fe15b80a602d80f204384fa6e6909608a40f302d856e13980b615b84fe02d841603c814e056815e2dd80a615b82969c984fa02c9b9a8c0858a09a83da0dc42970a580a644e429702980f2056913e)))) (q (q (ReplayFast.packedGroup 6 0x1cda36d3d3cf463d397353ced2623d98f3a5cf52139fa8f5e6b1520f9e9a2fe48d520390e86e5478e7569f040f326280f1473c95e6594f73107a4c90dec37a3d78f710dec37a64551cb51b8f4651c4e9b2e7a5963a6991545cd1723d791723ce98950e9c73e0e951af60ea6ed466d1ae3d3a79145cd19a626514726a8879438d5da3d195e12d0c9762d04e9b3ce9919357c93e45c49472518d5d1c0c94a451464f1c0864d34fcd3e9d04de32a8a4c5219ce9a77546ff1b886fd19ec93e438462719e8865043c10e1894d970708d9536dc1f6378434b281834910cc4a210c4c1f3078db50f1c54e0f14a9307a9ca52a1ca862a445372399f7509dc53609d4ecb9548ec916bdb9a16b4e9b3ff8e991dfc14e1df442f4d8936d0f1c42e0f141a306e804e06851af6448f4664251a70019ff1259c966524519f59d99710cbc88a0cb519b3d19891461cf6264650375b983d666a4ba73268e2914cc50214c8e211bfc6fe154867a40d4b432d08ba53dccf726434d5f159817622381de3578fba2bb96a9376d93a52b8dda57751731ee8aa21fc9c85438c7ba2d290e1416d05a48d515b3d89605455cf625c150f36bf90ad1f6d1ae1f68e2d22cc88e1fc893e43c90ae22c514b2a8aa2d451c1769568fba9f4513f0bb9b3d44eda063cd99f544dc93e6d590ae8be511b6f295d9438c7f24614fb33dd8fb1425cf323d09a4d422ca5691350533f0901f038a9993eccf5a3d099ad327cfb232796563cd96593eccc9e59249f327c97353bbce7a5968f625974e7b3d29bad39bd93e3d09935253cdb2253a34a3cd99a9253c94e66b4ddf05d8ba2377470b39e8709377cfba0784ddb669996e4fc96e1339cf4a67d4ba32e88f2a95642ab42882a9328d5b23d095bd327cc9e3d68f325944c9f5978f425934bc354f953a3cd952d2ecd7365d08f365d14b4f2d38f323d69a892d3da863d09a95298cf423d6974927cd73e3cc9739272cf5a3d09a09253d9a63d0999d0d4d9520d4996918fcb4e18f49434daa35a2244913438aa19240c16296f812a29ea2f5158c5626ad403700d803a611403761187ce006803602a8655224c962414486f0cd8a4d219c2ce455866e61248537609fa61259f311c2c70aa2e984d1d5c75666b484f52c864f19394111d5deba5b8470b27287090e9e7a20e9470b1c296951c0c70e1c0464f1c69475190dd827e7882e7e9463f2d483d118ad156199459f2d883ba4de8a6e2ec45932d883ba95f8bb1112da066a4895654f43930e49d6d0ead4aa64d896e65443937578466756435b0d680de03995f10d6d4ca03a93fd0beea9256242f371b97bd03cc97252540a750ea4a651040a302880f213e82f202880f202982fa01c812a07a8a62a7242fb14982fa1e581fa25342f30d686e6028839211280a60d68416a7291960bc4393029a9b202880f20d680bea4b819a0fb435b02880f214987961a280f202880a6a6c835a02fa92e06686ad0d6c0a60d680f2028851203182fa02f8526928a9b204aa7123398b7e00883b60f681be1a2852e02f80caa85a92e3278e2a51789aa1d5435b02d80a2029a9b29d089f206642fb149879d0bccdc693a41ff35f81fd055cbda250412f0d186d903cc1561b980a204b84fe10582f26e680b2029815613d835a03ca9ca3848d4e3558d429c9901e01c8ada929a30274b82fa21c8caa2f08b6a7559b2693a8f02098844a0ea42fb2de841629c8a7e328a4fa96f42f305586e6029812e0bca9b2384815602884fe0d680f2355822a0fb82223bb896e25289760bea4a669f99623d29a750bed9ea67c8f4a64b42f3a728157028812e13f9b9a13d835a03c857e0bc80b6028901e9c98ada0299f8a105a74205588e6237887229c8a7e32880ca0bea2d21938e466f6415705586920e442f304b857e0d680a6a6ca7420bc878e21941574a38a82115412f04b86e60d680a6a6c80a2105812e0fb819a03c80b294a8072214863ea72a71235389a201181323b68ed293eaafa4a581371128dd904bc35a03c80a2029859205580b2a6c807294aa6ea65d86422b68e2a237884e3e285421cd84563279dda04b86ae18f8852a48412f9c4813604b8b7e339a3c515ac62a7f341570d680a6a6c819a1ab835a029a9b2066859203c80a21058d565d78a82a9f85a215a8b7a0d783660f681561e1854275aa3a9055c19a1e5850e39ca8120558ebe56282d61679f0d164c35a03c80a2029a74216480b2a6c807294a863e9ba99762b688520bea6a6a4848533779c9d190c52a8fda94d18fdd12728848a6ff4593a6c8199111cd0a341a16261a435b03c80a210580a63238c420d68e0e37c8e0a6e6844633a822a1f5a9b27ffa90e21b8852150863e19086e693a8a022df8a95111c0a60d68df26e68e0a38380a203c84464dd87d67ff89121504447029835a37c8e0e02880f235584462448f8a15044470d680a637c8c420288c8e03c8e0e6e68d42105a4ea2808cea929a4fa3558e0a1f5975ea6c8a82240a92e0989b5d) (ReplayFast.packedGroup 6 0x25ac57a6d748430fea74a0aa83ca3cd92250aac3ca2108f4224183ca0fe8d360aa89ca427884232b8de21fc8f5aa3f896a597962226da56525ac9060f28d360aa89ca427884232b8de21fc8f8603a96625fb48430f2890634d82aa272909e21096626a4867a1fc8dc2378484334d89ca431909e1ee8aa225aa8fe565966258697e632d80ea21049cb42c932d0aac3ca2418ac22729abaa3f8ac258b966269995965fd82aa43249cb0f2890671383fa90f8ac2a3f8cae3d096369588cee5ff80ea156857a0849e0d241c3ca7138ac267789060f29c4e272a43e2419c4e2bfd13a68049070f28c0271383fa9d2a43e2e4903a9598a5e24e89b62948afe67499c268198ca5bb8d363b383362414aff0fea74a0f29c4e2bf8f426714aff0fea56626d83ca7138afe3d099d52bfc3ca34da43e0fea74a2e4903a2978a527138cee959893a3008b623d098d25ef96f60cd8cb22418ec63c48f16314a76a054842a15ea811241cb4a27da4b50f2cc0271383fa9d2a43e2b08b92a3f92322e183ca5ba99da67f95ee67d99be0a689f62aa8e8e2d2888e3cc938a67e8a5e29498c61c68ece0cd8afe79c910a40091b224143cb48c8b8630083fa2b09c4e9d2a65e2d8a43e2e4a8fe0f29ade5929a4a5cd9aaa2af8b4a22387ba27d8c0a40e8a5e6048a5203a990aa868ece0cda50d302da4a24f9aaa35a9ada48a8d3a304a45a2ab43cb0fe83ca90990950f2cac290f83fa9d28c020f28c0a48ca8fe6b89a4e5ce964e3a3829a43d50972b0a43e0fea74a0f28c0a48c863e39792464259a51491c88e48d87ba34ea591302d9466ab43cb90f83fa9d28b9240e8a5e2949c4e33ba56624e8b622b0815208793bea3283ca4f5a81234a8cbaa798eae99d97f1300c3fa300903a95981f729b81f68bd4c0300a814a30287b270f8c0249e523390f83fa9d292325989a162b09a621ee9a82a3f9616713a65e9588cee5f880ea32e821279752337139662673522b6b69a4a6aa87ba34ea281489cf4269552234889ada32e99f9488ccb24b8521f769a01a11da04547dc4e247d9e361179ddd47dc48e118a12d47bd1ee83884ca87351ef13884d2816519748998ca32d990945cd172124959d45ce02611ea08943bd0ee32d8cb267a50ef7229ac142fd3821e74d8f42fa0b2363a1fd42fd0be13584e288750bf83884de81d508b1309da5298d1722984fff05595a13e7e0be83a84de8204f5f9af92325284d6300aa5828b34d2f56b96410dec37a4a943837029c0e2ce42db34b83820b6894a2579a390b6c2da34be2d634b895a25894dd34be2d6535898a684438369c838225d9a15337d38a0fa93924bb4c136b686ea0d19909302c1f20878591300cc0610684122fa93d6358969e35b4bf73b69aed2f9c3ea9594b0f05d99e2a134a1b0a6a9ea4b58ff61dea4fd1eccb620eea79d1ebcb0e9ec434f00a841a9b7404fa02834e5448429011c6962dea456911827a2cd80723b2842aa6ca4ad00ac046013802a4f1404f013930200ad45e00a40473ba80464c0804f7018029011c02a3008c0a3048bf62f980464ec9c0661940470118d2d00aca1a0139662286804e1ec87ae337802a2868c022f98d6242faa7d011c0460134cdf26ca621286c02a337a94a3d78a19337c02a4c0939d1eac68a16c403b2d7a95d00ac03a013802a011c9b24db402b465803a3ff802a01180c6058403b1ea803a4ec9352491921e4b7804e05691ee4ec899a8b9928a33795724ce92224c59b06497403b2fd8c123028be630098660138b5ea57802a00e96624a281123378f9e266908a4cf91f628c9229422cf423dd93293e7d3563dd92fd337c04e598802a01183ea958899a05847ab013802a3008c0a30480462fd8be622a87aa619966205847ab4ee804e4e693862d7a95e4ce87ba2f98bf633793b22a9804e1ea802a00e96624a291ee044922225b80e27978eae3af9c9643a90ee4298f9e422a3794eecc023028c122fd8be62e798666f593b14dec6e2028536f36894bd4dac8de8ca473348787314d8e356a7a43af0ce83ae91547331cc9c2695551e3854846279d4fcf3f3a14e8ef86f10e3d1e20e3534b1349ea54d0d34213584e27ea53437cc84de7d352f3614a1dd365c2f25164187067818525fcd9625f94c27cb951d4bbcb5e959a5ee27952eb8d7a5c5486e42aa024d974868d954b8ccb668052d7a82a9e93b0eb023b0505ba5f905a5304d9736599e625b9a3921bd8fa69c886e68e4ec331e8ec14b3c652978519b2e39e9aa5f4bc39d78bc1463dc5233b4f4f3d3a825460d19a46398f93a6ce9a46052cb0a6894a956a5da3f68a460ba518f46398fd4a9d2a663f52bf6179a5a69299c2686829e3a58cb6a1252a79f999014a1d3e64fb88364fa5267980829aa0652633be9e7d460e59663f4853214918275e84a27d24dbf31d8dbd48bccb27d850474119455298ca6261e5183214848a1219d912ecd1826954a636208f3261f49f327c8a622ec522732ea9d53d3cf4e4bc4f67)) (q (ReplayFast.packedGroup 2 0xa8c15014c02a01442ab0aa83fa9d2884269683d26978f5a0f243d30f289060aa83fa9d288426968cae300970aa3f960e0a68ac20f48aa227da56624e89b65f59a2203a8a5a3a4896a61848432418ac20fea74a0aa83d22a889f60f29c4e90fa8fe210a56624e89b63d096065f392be) (ReplayFast.packedGroup 0 0x3d3))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(3,20218438504487),(10,195),(13,7047890914582665),(14,34016173769),(17,17411979427993),(19,8601647553540278),(20,11152187264132),(40,114748),(41,2227125164045492047888),(45,66183392),(46,7436566794369049),(48,1163753641891088125992586),(49,34020360849),(54,9857475144854533),(60,3681702606172103232),(67,8459670166540369),(69,31720032405),(75,33604335274),(77,1126057287184413531913358),(78,6203878968162345),(81,27702433451),(85,33885114060),(91,33886159025),(97,11152189103748),(99,3665026476184084),(102,8174890999904297),(104,11153934196356),(108,27824829063),(120,4902700982944932366),(125,14940219981457),(127,8177094318133820),(129,17417897359563),(136,30118346828),(138,30115176464),(139,7225763712521),(146,17347425435720),(152,4511848054402947233),(157,1145039672862387288760462),(165,34019330747),(168,8315213198680590),(170,59081361),(171,29578572953),(173,21516592782),(177,17347423313936),(182,8459670166511697),(184,27413485633),(188,7047336700158473),(189,8317828324171836),(190,7047339137060873),(193,8635315399254682),(201,7614348917024904),(203,257992959662813324064008713238),(210,17419640345747),(211,11770663865476),(212,3065877673151593218065),(214,7047339137061385),(222,17349579207738),(224,2309813509138560884772),(225,32271048720),(227,2069753493730032132672),(228,2142818482716334627848),(231,24603868826),(232,14039212167812),(233,6839052829539972),(234,3681987383850476096),(235,66403993),(240,2784586084132881),(241,6485212725006887),(242,30249656944),(244,16661580728482),(251,58818600),(257,8315282064964668),(259,28368253576),(267,12117488519206),(268,3912690120793609),(271,4546673835753382409),(273,8354875113562282),(274,7261743906091089),(276,586227236880787430946968708),(282,8882501906942113),(332,8495682663054991),(333,62230725),(344,16512033260081),(346,4006810751190003367),(347,2327899398301005402633),(353,17347428581460),(356,30253596302),(359,30253612191),(360,6203463698511889),(363,4295461757243176078),(385,3699788616699284612),(386,149801062502264671425659871971337),(388,590883010075637152110108708),(392,8316799548740772),(393,13218582123033),(394,13218607067705),(399,28507699805),(400,4186248707267662384),(403,3465319684067065360),(405,3500504195612087428),(409,13218607034920),(414,3877714062514761),(426,30120443988),(427,66175016),(429,8670640303837831),(431,4006951489216804523),(432,2328115855856634202688),(439,17411173078170),(441,66175168),(447,4474695597593),(448,2784865535147537),(450,13219151821887),(456,8316245487441980),(457,571397925437635027226861060),(460,34007774879),(462,33885903569),(469,4546396626892128319),(473,6767921300533814),(479,8460566477251723),(490,8527905917593234),(491,17280318675652),(492,59063956),(497,4124071231762453),(499,13764334261897),(500,2272956331817722516100),(501,7330463116982289),(502,4348943448752097968),(504,15695472822345),(506,1024516245873188146180),(517,30120423513),(519,1140280448499194015093385),(522,30251491465),(525,4088545417140809),(526,7586881547922321928),(531,3465319684050550288),(532,8174891006234665),(537,17418428455586),(538,4186248695570784265),(539,152395869638705645996541635998225),(548,4903897663914385928),(551,2337935146644851229858),(552,4294759441364491396),(555,3912966614556169),(556,146338497365299407103660951574),(576,2309849960284948340868),(580,6146011555669772296),(581,3981272690733585),(592,1043666256827494179336),(593,7775924272657),(595,33873257024),(596,8175442366330921),(601,1848138245111037591568),(607,8459669897027665),(611,17209454072986),(616,2338025220701669630084),(635,14317318129744),(636,33885862942),(639,17347425374273),(646,416307293374945010392072),(648,15490524221601),(651,22280832846357),(652,7327710429065745),(655,4331669436035860628),(664,33881680950),(673,30918659735),(675,8315216171399176),(676,39919241),(683,1948551218833166868),(690,2180757793066849476668),(691,4547523493444795464),(703,17349572882504),(707,1443933579953578504),(720,3418941753926158),(723,17349574455886),(725,33999102603),(730,66447061),(744,14539883804376593),(745,8495407650922663),(748,17344720061004),(751,3806589403564049),(752,33885855760),(761,34016174273),(765,66418339),(775,12674016471191592),(776,2111383731701033481),(779,7825389793922697),(781,8599512944781884),(797,32252150296),(798,6838366306374788),(799,3681984635059851273),(805,6485353944873001),(807,33885859864),(808,8457051556836376),(810,8354667478227141),(816,33885903505),(818,16593262585521),(819,4042486451805650961),(823,1196976624812240297861262),(825,8458010271715393),(836,2198862579401712538758),(839,17351060321451),(841,20217631886863),(843,4547522525986322968),(847,58794536),(855,4264879594445385),(856,6696184768697476),(863,8176261616931388),(864,2021525391094599174),(865,8315282064963622),(867,16248981244008),(868,33885641449),(869,7047339138633737),(877,31864462980),(879,32271052824),(883,8316179056719928),(886,1191939977968722131351616),(887,1172812185149682496017),(889,26890023049),(910,32002907853),(915,2310156276534588577953),(922,22279225379337),(923,13769694810176),(924,12668050688056),(926,17337742557720),(934,33881683002),(941,1755761326002194906154),(942,4330010810236567095),(944,4438380882962486404),(946,3969654125548873860),(952,17417627083963),(955,33862746648),(959,4403832719413408364),(974,17349561860638),(979,32271055902),(983,4331350711326515776),(985,50687648),(986,33885843521),(987,8318932946880704),(988,64057507),(991,13769690615872),(994,27425317001),(998,576499088427752460810800270),(999,8601228251555876),(1002,33873272848),(1004,33873261169),(1011,4186670233074835497),(1013,4403831274281687125),(1019,19735529140753),(1023,17349178923208),(1027,16868815789733),(1031,9575450418360849),(1033,8316591373581372),(1034,8174203805136937),(1037,6766484516291136),(1039,27423744143),(1040,5992631518650888),(1041,4546675211065373193),(1044,14782737487507985),(1046,142224803952736307701568293843472),(1047,66445989),(1051,8319477591625788),(1058,3068227337683486728),(1059,5992632336807950),(1071,16106307802784),(1077,8880222604922945),(1080,13214566088728),(1083,8459669335228457),(1084,22894209176078),(1087,576978741138354081641489),(1094,16518484127768),(1096,17418433175200),(1097,34013026488),(1101,1126911603716858873882),(1102,16519550791752),(1103,7442766772972305937),(1105,8495404427872392),(1106,5851778945544),(1109,4546816910233207326),(1110,7188074063757848),(1113,16592452526734),(1116,6485353936746537),(1117,33885880432),(1120,32271070266),(1121,12798766907962),(1123,1163919969255017009984150),(1124,25953132703),(1125,8458018188719145),(1126,1126911603371244535321),(1127,14182007479360),(1129,16243342524478),(1131,7046785216565776),(1133,4566244057059248266),(1134,8632287951348784),(1136,13768767905929),(1137,4371124198607381),(1138,12526297574416),(1139,2217327018047162318865),(1142,2180467588098120782405),(1143,11971292707461705),(1144,2180900991118065291813),(1146,1921996996149471355400),(1147,8319477591625789),(1149,4257883398404854309),(1151,14868009003144),(1152,30120706201),(1153,17344184750145),(1155,7984500742729),(1156,33864335902),(1157,4042275356331774016),(1158,4566242952986324132),(1159,1700168754421916258852),(1160,8882981316907561),(1163,2142818483953306231337),(1165,23380213668425),(1167,27430812748),(1168,2021525393107865097),(1169,1155014417648092748361),(1170,2021525393510518287),(1171,8879260257518138),(1172,16246161098813),(1173,28362481289),(1176,4403826110783060488),(1177,2292089979687154193),(1178,13080635981883),(1181,8601222872594440),(1184,2996110820127249),(1185,499042647861403107019993104),(1187,32274501324),(1188,3718013844408799247),(1189,16662522611874),(1190,8917757425976482),(1191,3501243204868056196),(1192,24467505721),(1194,4403688677870694442),(1195,12798631638056),(1196,4185826495331062281),(1197,13769847939209),(1198,3826243860230852632),(1200,16383070518923),(1201,8882981316907560),(1202,730035684880284918280),(1203,2198898748523902997124),(1204,7047752504058377),(1206,2255887052760715837),(1209,8597104277667956),(1210,34020377293),(1211,4566102561784938640),(1212,8316179862026296),(1217,6203462868279816),(1219,17347426484300),(1223,8918856259682458),(1224,31720030250),(1227,11688991352199753),(1228,28600344550989),(1229,16242537218104),(1232,16241461903421),(1233,30249656457),(1234,3068227756445943822),(1235,2338043234479824012450),(1238,14680278366460442),(1240,28389473530382),(1242,31868694733),(1244,1425851497190273553),(1245,33881661456),(1246,58753595),(1247,1810955295681373294089),(1248,31457640107),(1251,16592452817584),(1256,7894105639665727),(1257,11498338459785),(1261,17415604360842),(1263,34014852267),(1267,33604335251),(1269,31721608356),(1276,4262747667444241),(1283,3826243861051116062),(1286,33881686056),(1292,3609433898500759561),(1350,16589365540511),(1356,3718013432079327241),(1368,1848139727056100425225),(1369,12117486893605),(1372,59089055),(1380,6765302708981776),(1382,564438182985616222184108696),(1402,2069643573890423992329),(1407,4547097972895154712),(1412,2236405538076844706978),(1443,2069643289109526224905),(1447,32405560001),(1453,8918919739434642),(1470,14525360062094),(1475,6204150064892424),(1484,2051559162755627710123),(1492,16592183595696),(1493,14594324342848),(1495,30102540304),(1522,2905887202687078416),(1546,8632287951351856),(1549,4367980190407951522),(1564,33886689996),(1584,1025761566769104833028),(1607,31327588998),(1645,66447563),(1646,27296102066),(1667,2217904611379554885774),(1673,7327705597223432),(1674,8882982923577421),(1675,4547101683746905153),(1677,8811376986659482),(1681,16593128365744),(1690,3898195769643311752),(1703,8457462801555472),(1705,19733113246222),(1721,30254930120),(1732,66443429),(1736,1135567359184715451539598),(1742,59087505),(1744,66401901),(1745,66447515),(1754,16591647251142),(1757,2328621563323759043738),(1760,64309892),(1765,5047132279674252305),(1767,16593123893359),(1769,12797954261562),(1773,16512033260048),(1774,16520354765889),(1779,3664613341934097),(1783,3947874892925455),(1787,5638856811778568),(1810,4510438477393366148),(1813,7754606578576528),(1814,14677735074206793),(1815,12885191691901991),(1817,6554748382093833),(1819,10462291042825),(1820,20075358734852),(1822,8636469107268169),(1880,14251544090223),(1894,8918507553639066),(1903,7050087901442569),(1942,34011978395),(1946,1959036859198928617502),(1956,16520087927405),(1980,7895056134709769),(1981,3609645566042058761),(2010,1958963109450992593417),(2011,28671613377097),(2014,16455282543241),(2018,62212745),(2028,8847113526531722),(2030,34019063979),(2034,66443435),(2037,4277625689407054475),(2052,6486027157910025),(2064,32944540872),(2086,31703726100),(2136,17209720673441),(2145,4259610052579592252),(2147,2180920340594936805385)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2824e395a41e3b68fde6389c5a26698d51c4c3ca06082e60e2881a46a83ea40e8a9a9599c422d896521c48e8e43a90a642e88120faa56624e903a2998a5e7108b622e488aa1ee92ee294873222d8ca20dc8af61c6807e3cb816297d9d61206c2ee8d583ea959893a7108aee2ba8b4a0df9602266a67a585437f0faa56624e829a038837e1bd879a1e7865e153a22a913438b0b981820faa56624e903a2a6909a3f6838a2d288120a680e2907a44e283a345204c2e60faa5667109602266961692c95850e2d0de0fa903a2a6a5667108b620e287131c48e5a3c39b460dc88de09382be580471348d8a1e580824e79683710e2d0de3f68fba42683ea959893a40e8a9a0a680e2913865e3ac8ebea328a1620f854e20442e706083ea959893a40e8a9a297a1e20a39c420f28b9254d93fa54b8ae65318e8e0a689f60b98a5253894822d287ba3b383361c6838a42b90de0af9d4e48d438b2e3a35646a91060e28f2e222816635d8cdd0b9c9f60a68e8e2e38b92266ab0653e94821fc90fa3fda601060c3ea40e8a6e878a5660a39c422d883ca1c495364fe952e2b994c65088b8a3a3a5560609c56093829e19d88de92782e51c4c3ea959893a40e8a6e878828e7108b620f28712715a65e5bf955649697365c696ea1ee80e21cca4520e9a5aa0939dee78f90e61348eae99d47336c29c7a6d147130fa903a29b9c421c491d655547130fa903a29b871247597351c4c3ea40e8a6e47583ea40ea566266893a2a6a1e20a3973e5c696ea5c48e8e27d80e23d98d160a78cf229642332d393f29d8418759380e267e40af02d9aca4d393966b0871263e80aea07963a061879e60082325c9926615e951d08cc23e95541874d3871263e80aea07935658e40af6b0934e1c498fa6b280ae0f683b60f8963a5c9881a54740af0618b361bd934e915a452093873e58e9ac202b871263e945e6a68aa66b29a3a5c9833698091323fc8eb29cc41874d3873215e93964d380ae1c480a263e87320f883b20548ac200c81865c983362de8f163c48c529828d2a68e945e6a68b4a27d9aca3b383a61e885d2600a3caa03a92643b8232a4c893a92d9a711cccb7a4d380ae3c5871263e8f124e5928e3e18d0a314a60a68e945e6a68b4a6b28ece0e9951e2a088fa95587325c988420d78072911963a21b986a140a6c523ed51e0d9807e09e85da97d963a12aa6c6240886e5c947334d380ae4e583a61c498fa2de8f123c5928e3e18d0a1cc951e314a60a68e945e6a68b4a6b28ece955a4525c983da1e1963a177886e020a5f69b147332de85c617284aa9148b3a1e293411c4d3964d380ae0e986073b6872e04b43a72de93be615a40a4a3a73e3438c520f4429317286dd02bd34e0e986960a493960f6827a911a456181a3fa90080b202b8b1e463835a0e598010e9d34e4e587120ed815e0e947135c9873263e963a4d3945e6a688fa197868a6008d161c48ab2056951d23ed63a5c9829a1cc98fa0cd82924d387961bd837e3fd8fe223e873634548fb0a4934eab0951e58e945e6a68aaa09598011ccc2924d3a8c69a7460f23e9e6d0a4d34e0a485f748e80450a4c73263e8b724d3963a4db938617d829e0a4945e955814e9149a9a5c993b60cc833e6d18aaa1c4a53e39d8ff66b085b23f890623a4867649a82ea18380a21e086b24b742931cc98fa58e93864db934e4e5828a0a49a9a15e83a66b2980254797263ae866e2ac538758e934e345868a9d4936f1cc98fa4d393570ed83e25c9951e6b29ac2206d2666004733080934e3b69ac26b287320d1a6925c98d161c7804658ea8c619d881a1e2985673aa3c1206dbaaac140470f68045204c81a20481e54d3d34e6b253530ff9fc54d3d98a3d29ac1181c15e181439b0e680514d0c0024d084c212f9bf54d0dc9e1329be146dd1b604c93d54a6c5ce4a6533f84c9e3a899a26e319a2714cedace1ba98fd1eac3460cf87a94cac07e0d8a3c296f53175148566604435b3e583594c0c57e36f52ff4f7956a03995a94b8c80224c52df7bb82d67dc435ba6c8f0d0bec35a0be4ca332895b54b5c4d285752a74b592a688752d713084de87346a385e84d24b586a285d847e83c52d74af847e83e5057191a37617090554afe2b286b84d289b52a7134a1694a7c2120e8529b2de8372a6c8f8e318a4f534fcd3e5d7527b0dba899497e29282b84da87e52330b5848ea5980f948ad3427f99f3a1369f95489d86e5914ec334683d100ac02a3b043a700a83a5181c02a1814c7b00a8c7946cc02a7ec465700a865509dc02a09d489f00a889d45bc02a4d3510b00a983543dc02a4a6509f00a929d425c02a93a418b00a81893e1c02aa734f3700a96a10ecc02a0ec4de300a9c4932dc02aa104c1700aa51d304c02a74d4c0b00aaa79300c02a90c490b00a89092d9c02a2d94ac300aa57108fc02a08f4aa300a9d3d272c02a975435700a835525ac02a93e426b00a8269241c02a45b445300a8451210c02a8c043fb00aa2d1) (ReplayFast.packedGroup 6 0x5af948a64595ba63a93f26334af71bb86ea62898ae5ab947662793f25694aeb047a236788a24a7da9f192abc69a2aac7428cb4a432909be270584de6fd4a4329084d61389cc1290dd1a1369c9d133d2520009d1a1339bf528ce3668584a1f46c8e65285d2763bd9261283d95a25b993d15bd93a65586c252b979a15b91e927cca668bc49936078f3e608490b0399a25015c9b2368805627241b706da21923cc3c67f4896e48f8f3e5f447db0a2826e014475b0ae8699116e81645c845a47d847e129a02111ec59a1a6445b47da81676b847a76843570d5845a2909da9116c4da1379db10d5de1277184d679241b7138a071015c9b2106813e06d851a14484ee0d5985a2d88056285a45e17f845a80ca4861a684ba287859a0d199ba17b8c4624245ff2d883ea9c2445b368819e13b8b62285875a917805626c8012146813e2d889b2106a48612e8346116a56a2838c11116c9b26168c7e2d889b2616a48612e83463898d2a3ffa41a3b68f129dca62e39685be99da34e5df405713b80569b443c75df896e5e0405728c84ee146819e04f8da223c8b9e36c875a0f1805613584da11685fe792a2a6074809ea8c805e40b8fae43680f6264880e20988aa86145ff2d889b2616841a34388c6310834690689a638e87da958890a35b83ea2cb99ba3c4a68e16f866688c9e2288d81d21da8971015c3c636881b606784ee1d68a322d889b2146813e23c8db210689f234388c6310834690689a638e87da958890a35b83ea2cb99ba3c4a68e28785be4f3834e01585fe785a2167c5a1ee0278c3e209923117fc5fe118a88649090222f1aa4117fde0617f9dfd290c4e278043c7368819e13b83561d6851a0f1a06a76aa06681f89b290689a638e87da958a06e0fa8f2a1d78aa90f1cda206784ee0d5875a28c851a04f88f236c83c676ca0a682eaa3240c90723ca8bc91d6c9b261680724b38f890f1c9b23898b6226c985a1068d0e2318c420d1a41a2698e3a1f6a5622428d6e0fa8b2e66e8f129a385be0f18666824a08e76b92ba1d69dbd28cc35613b8512146819e36889b228ca026807a02a1d6a41a2698e3a1f6a5623e2a02e0fa9da2074897128cc9b228ca11a841a102138a1162698e3a9588a423e283ea3ca875e7728aab209993d28cc9b228c84d684c8e3a9588f8a0fa8f2a1da9dd207494b1290ca4214da109290c4d614da13528ce146135a03d287c26e0a2834d285c4ee9b44a0f200aab10d5c4ee04f8da226c83562318e250d5c19e06d835527cc9b236884ee38943571068082a6e83562d68b66302a38e30449cb24c892e299a6c926ec12a02f8051221c09e221aa31266dcaeaa2491b72e9cbe2ce491729aa9910c9ca5e0c948a73208ec1225d8ae62983d65ab476724688a517fc5fe1d9456320381c20b389c90bbc0e20a681c215882ee3d49a92261880e2e481c20b388962668e3a71a8a322978a661f39af68c9a3d2142a5e201d89ed224c1c20a682ce666889264d891665a89ba65489cb2259c6a2668a6628c892a057a5e126ec986038856634d81e63ef8fc242c8fe24cb88ba907a7be65f489300ea2e665a894665442ef2248fba8d582ee290498b3948ee525ccae652487ba525496726ea7c9256c48278349034ac8902125a061228c8a2150453b3208c8e14e490312892b123ed75a25d896503cc8fa03c8f5d23ec8fa528897a02b48fb25d897252940f324088fa19480f265348fb23e91ce529490302b994a19488fb23e996225894a123ec98a256949922bdf527d09e8a75e88ae7d148a3187853d226d0663158d6d21be64a19e90c63bc9f6d20fca9e4d69331206ceda04b4813204881a88384c286c481b13792d5204e27286484c687c47132fb889a27245f79fb842a3138e210f2cca60f4438b594838a5758f4a592438b31d80d90ccd28a17da9c90b9d0b208cc88a2cba4e107dc0da02b823254d8b620f9a74a713a60e598917648f8bba99799fe6ac9a8a24e81f508cda9e4a28b6245883e69d29c4e98396622a68bba08c999a575994e64c996665e82d33a3818108cc93a99791763d29a4a67d9aaa6a081f71cc8189076cece466418b1ee9fda24e8372093821e2ab84de7e7418706288a1060c93e1ee8b4a27d914a8be90ae42da46241a82d20af416b45881f695840db02b83ca0368bc203680ae0fa83ca4a2a1e295891a2327893aac989f205a899a35aa65e06099fa0619aae74c9a4d060c1823cc9a527a499fe95e9ab1060da4a44e946a6aa416b08c9ada6b7913a6a0a48e5118ddd036c0ae2e483ea40e8a5e0dfa1e271081820b980da57b99f667f98c649997b1036c0ae0b981822e483ea40e8a5e0df828e71080da6ac962a6aa98f249997f1036c0ae0b981822e483ea40e8a5e0dfa56624e9c423ba87520cc964a3e093aa4eb9ade0a680e246f990a9808ff63fe8fe23f1a41e036825205a81d90dfeb0629443330b981820faa56624e903a2978b620f28b920e2a3561c4829a4fc837e0cc8afa0cd8372)) (q (ReplayFast.packedGroup 6 0xa7e834212e857e4f54e5361ca839050d03a4488b5e00a857e0519fba1e78e523c081422634e932d7898e9334e7b542a23e3aba249394cd0eaa64e4f00f80220584e33134a019378c4d68134ddf37784d2132a0c9377e04e138a1b10a0c0720a048af22b9f4d373dd7e1329d7936dcb62917928a26c8da2004a75a2724d7f4ef93d533fcbee33f4d1f4a58e1d345c8420dc4cff2ff866533cc21a9194cdb0dc807e9914c7b1dc80a12e1ca8294a47132f78711060cabe0604a3f2db8a3d2d3d2224b149bb3948b4d105c41626e48a710688a505ac3e605a441f0208db50f4c41e39183d122ccb8622c4bd725290fd2bcc9563774aef0da8e4d2aec14e7f54aa71058c79291c94a1ee914a07190f28be491324492351d0d0ea42e87ba2d2a9bd189cc5a3138e19167cb8a00a8b6290fa45e3d287421c38aa60a68aba16794ca5398abe18994fe291812294094862bb8af2615945e34a8ae619e87ba3c988b1291cf4a1d0870e2a98aba167862690f8b6291794ca00a94e653f87f22af829a2e28ffa40090ce9928f2644089f65178ae5286daa6a7a462790f91f200a94e62d8a45e53289b2a618bae2b98a6696e94f245b90f63c48d9a39689ca48d81664d890dd167c7422a9829a1c38f4a2d8a45e1678a4626c86262eba9ea2a68ff63f88a19291cf4a2d8a45e167802a67087422a9829a1c399d2252a55aa8e8fda2918a1b6e597b5167c7422a9870e3d2802a2af80e21678bd668681762558a192f5c02a3d2859e2a98abe1d0829a1c38626a7a8ff63f89b965f3459f2a980e22af8aba1d0870e3d2896e96b8a1a059859e0a6945e6998bd63f68fde8d58cd2048923698c98e52f5cabe6e597e52aec7422a9870e3d28f3e2d8a45e90f802a54e9a026958abe038896e96b8a1a1899a8d2a9d28a3bb87421c38f4a2d8a45e4a2a43e00a93fe57c960625b855e1c0961a26c8056a618baea36962e29987ba884a27a86ea2ae13485028ad8dfa24c49c72b993ea1ee93e51d0cf4a90f81ae4a2955a271945e1d08f4a90f81ae5c749c73d28f3e90f81ae5d047433d28f3e90f81ae5d08a0a1d08f4a2d8a45e90f81ae4a2802aa369426038855e271896e1ee901e3f0883a1dca5aa78f49c700a97011d0cf4a2d8a45e90f81ae5bb4667425896a3c5462b2d88bae2978bba00a8b923b68ee20984627059859d17dea6e21e8cda30045a72fa84123018d6e4f5459f26c8da227241af00a87b201f83ba2d881ae2ed42d30389bed0afcb6200aa496715418f0ee93c20b4818e64d859e0af99a5167c02a654a47244891a2576996a4a0997d0afc2be468997d0afcb620ee802a06399522d493c264d83aa1ec824e0af87ba43a90ba8bea70a65a418f0638f3200a995a4f082d2063859e397993e34e9b61167c3ba3cc85f5063c3ba06385a61ec807e0ee802a16745f74689985169d1a2660418f1ec807e4f083ba00a818e64e859f40e81af29ba31d063c2d21ec824e0ee8b6200aa70a0639942a3b9785063c3ba2d88bb629ba2f604a8bba24e87b2093802a06392fa06b87d9063caa61eea67206342d30ee93c200a949652a94922ae859e52ba47244891a24f8949a52c82d22b9459f52a8f3252c45933cc993514cd92603895c914ad70e76a44b318a92a212c866512fc00212f84c21349cc112fdc9e1319d1912cc626576446b5548956553402b9088ad600a4403033805100ac9c65a7a4222b49b3a04784022b1a38e053846a2999b6a29b8a6a4ba815ea6ca38a1eb84b2167802a12f852a04b93ce37880ce1488e1914acaf61c2933d12fc9c6167a4222b18ad2100a38e2d6a9b223b8b321eba38a057969e94585f614586da1c2881112cc9c6a6c8f8e2f8a38a057814e1048a6e299853216484b2033852a13d85f512ccac65a792ea1f6805244b82ba169874d11ac41229b8a661d6869a16d815ea6ca38a0148c7a033853224544039088a6e29a969e271957210084be10684b211a869a11e8742196815e31e446b271957210084be12c841a9088a662b49b3a0478a6e11a8bd60a2826e1f680ce14584e611396912f5cac627192eaa4fa33a38b84f2386446b4ba89c65a7a4226ce84be2b4811e2b184ee11a8bc60d5a93e0d9a56111ae42227184be14684ee14892ea2b19be611a8e2912fd2ea9088ac65a789c655c84022ab8b5a9c1836612fa93e8ce93d61418e1912fc12e2cba93e706aa7217c44039088a666da8ad26ce811e2b1969e2d689c64ba8af6057840212f8a8e33c8bc512fd69a8d98bde49f440305392ea5a79b3a9088ad22999b6a2bd811e29789c622a8b92351853623488c6345801276c9e3e77a840201b8c3e12f9e023838dfa9588d7e7919e4e8588c7233f8ee638c8bd5345d69e6cea4222b48bc64ba8cf333ca8660bca3320388e7933ccfaa0378eed2e9cc8e2e94ca3208883277b84ca76e4c77563968a4fc97e9302de361349de52f1ddbe7bd4b673738b6681184e28624b6713284d28274b4f1b28d1d2bdcaf637686e2) (ReplayFast.packedGroup 6 0x4229da918dcb7a6e4408f18e863635a8b7a0238f724a38f1225a8c5a2dea40a1cd921918ec08e1e68366a6c85f118de9b202385f20d9a8f50e9ceb2874408f314906e2de8f0202387a2ab08796a3283b60d78b020b683a618e86a618d463ba9d8a024a546370e98c5241b8f02023aac21e8aa762bb8e7624143a741b8c522de8f02023aac2a3287a20ed835e1e58b020b68d42a9d8f8641b808e1e58b021e883b60d7aac2a9d8c522de8f02a3282da0e986a696f80820088d4209883660f688029a88bf28eb85de0c7863a18c86363298cb62b746a7a6c8b7d0e9e9b24d042db2a0a60a35989c60b6a88297d8b9602093422ce42db2719a0e3fe80a20b6906672d84c271d42db00084c272c408f41b8f022de8c5245f808e0fa878a08583da0d78366a9d857e35983a67cda9b227182da2ce80a200084ca6de9c1e6fa8b167008f2a01c86a656f82d66bc48773a7aa5e329408f314808e15f8d65023d06e2de808e0dc8b322ca82021e68b02314917e3c08d4215ea5be14080823379a0e3fe8f81023c20241b879a2c08c5245f8f022de807e0d885da0238ab23428d42419931e2638a7202880021328b16083821ea0188760439c092c5e5f63fe9a0e7024ab3176807e080906e1e68b023c08b7a3148d660318e1296fa5660e0cab202842db2e58b1e2c58b920b69ce674283821329c7541bcc5235ba8523418d0aa6c89fa35a84aa858a8f50efc4a60ef506b35b8b6e41950630d985f103fc0fe2b786b540bd5666d348532149fe13aec12a053a6c527ac9ea3ae502783084ca86a501f6f19b8e1389bb1114cdc61144c0b3029e21400de7679184d277d4eb786d8eb686b4ffb24e82da8bb897d3f6c4ee3f64fdf2d98fde13c84e28914fdf2d984f28284fdb32f8ee13e0df827f784ca7d14f6709ea93d013c4ba2f78bfe0134f5f7d1a0021389fdd3cfe4062ce440329e8a722818401033ca6629b80cd3cbe23a89584e28254ef337790253a9deae42384e23a94ee32d98c9647d8eaa4878476134a0393aec2da0bdc2f63ae84d2138a0553aee1ca132a0dd3aadda61349dc53a9d34a7ab4da7a2da5bd32edf8e1329f552acc002279c4ca6e348537e184caa6c9f4918fcc361348fd506ac3ea2f5863e05081aa1e682aa4e2890e958885229989e62ac8b6506acbd61e081422e782aa0368b62243a5624d18cee27981aa13c8da613f9cd23598d6a3d08c52a779b460dc85ba32e41ab05082aa958890e2798cee4e28a662f593461e08b622e780da06a816201f83729548b3224d84ee13e9cd29cf87aa3d08cbb48b926a5de4bd70aa938a29983ea1e7a5622438142279986a2acd382147851aa8a463f197863ea324a5b08f87b118fc57a197885218f49c735a8d0a66d8c5235948530508d6a2d783ea4e2879a4bb8a5e2998836141850224d48372e48b2e2cc932a0dc463f19781420fa890e1e68cee13a863d050c3ea050a8f518fcebe0c6d1ee41b42bf9598e123c3414305083ea468a57600aa43e0af85fe2d89bd295893460c6883615f863e21485560398cba7838e0a8e28355214cc764a68f0e6d18d2a3828cda214463f24e863e2718a1603980e298b8c7e55e8e5e49149c734a8e0a27180e698b8c7e3979b61271ca5a1ba974e4ab855632e9e0d214e8123ab8ec120dc31a90f83ea46893469589bd217f82be050865e95d802a20d857e1e786f62148a163828a5a1ba974e2714a5b7918eae79448531e786f64b4a62e3cc974e27197be2ac95f920dc57e0c6a43e0fa91a24d19bd295d88365eaa62e4c1483700a83ea95d865e90f82be17f9bd20c6879e1bd81425d389c620d8d2a3c388525ee48370fa879e1bd831a6f485fe90f82be197a57600a8836271d6b256a98ba5db98be03792c920dc31a0faa56217fa43e0afa57600a89c615588363829fa9271c9f65e897be59b97a62d28ece0cd8bd520dc3ea1e786f60c69bd290f82be197a57620d885357d8ab25bc483790f83ea4d1929a214431b0faa56224e91a295d9bd2718a43e4d185fe0af814200a8ae63aa883634a8e12382831a50589c6533a8c651e83363b849c700a83ea468a576050a43e17f9bd24d1a56224e82be7188ae63aa883634a8e123828a5a0c6cae67188cba2719e7a3978319271cae603a95324fa89c622387f22d290750c6e65e7979e46783831a135929a770483700a83ea95d91a2050a43e0af85fe6f49c62958893a2b98eaa4d1a65e3c388363a98eba500831a03a9e613aeccba3978a1603a92853a9c3ea95d814290f8f0e5338a5b3cc94d120dcf0e20d94ce34e94b520dcf0e20d93ea53a80ea285483732e89f634e9402540942a03a88360a68ea62964eab27d93da50e944250f940a1ee8b4a0a68eaa34a8d3a3c394553aac7f22238e5341d8eaa22c41430fa8b629588e520508eba38498693b8c9f651e94d252e94b63b38b4a92d4ec33b09b6255d97c24fc96713b0d57e59e93f25f64ebb6c2a469394c3ea4688b6200a85d2a148e5291a85d6))) (q (q (ReplayFast.packedGroup 6 0x15f8d9e0768d56387a38a35f41db06a80464fda6aa519a6c251f87160a094f65178ae627d94de2d2888e07642839b0947e53c91e62de8cfe43d945e2b9886636694de00c82823c38f160ed8e5a2cb941ea81905906ac1aa9aa91c906acf469b094865178ae63b380464ff91f22de8b8a3a5829e1c582ae77588663558b3653f8f0e4ef81aa2cf89f62ad83b650983369409afa46688f63fd42af9b094865178ae647c8b7a00c94e63c38f163968b2e0a083b648394265328336227883e53f428300c9b0a3c38b7a33681ab91a8d3e0d6866e2d940474a29376011928a4dd83861a483da0d68b7a0aba45612a82822cd9dd696f40bb29e8a5e10f80ba0e8832a02e8b260af878a297938a02883a21048b2a02081aa16186d906ac0ba0e889fa06a83e2022844600084d2a6ca62e6cc43a302e808a37982af2ca8b060ab40bb0228b262c1a9b202080ba3e5820eab6858a3c6861205840bb10f840e0afa38a02084120d980ba0e884d20008587139813213b84010e8c2be0d9a38aa6c81aa10f89fa022a38e7509cfa7529b326e2882e0b595e502ec1aa10f89fa022a38e7419b1a02e9d0e20b95e50afe9b20af85da17083a2161844600145e71679abe3d89ab906ae9b206a44af28089fa29c8a7637e8ca64258e8906ac1aa17089fa022a38e06a85c630d8b262c18f1a12b84d21798001184c02a1b945e71118132139808202284122ca8b0613b8402083811e0dc8b820f686e512bc1aa27e808a8e385c21718fd506ac3a2111800212b85da16184d206a458710fa38a2c98b063c684460009cde3bf9d1a75486b23bd991512bc43e3e585e5111c08210484e604c969a13b8bdea5c840110fc9fa022a38e020a9b23e5842a17385b62f783a25a6800218f8b062ca85ce0dc878e085858a020a9b22c98f963c689fa10fa5f600a858510fc08a2c18b2a173837208591c2020842a2f785b60e8969a000a38aa6c89fa8e3843e7509b8a7379d4a6db9b3208e806910fc08210a8bde16d83a25a680021738f968e289fa022a38e1348c3674a9cd66e19d0e6d6823a74187c601a82ce3799b1901ac7a601a8e6a38d90810e8cb2a2c99b2d022e36a02241ab0d99bb1055c27a12c408b06a808a0558a72297a38a21f887209e929d06acf9606a42bf2ca8b060dc41ab0af800202081562038b2a29c8b06297a38a21f88727e2929e0dc9e1e0c280a213481a90afc1561048b2a2818a722c18a5ea6e83723cd9a69055c15623789be2708b262c18f963c680b506add427548efe6e28ef647141572c88b06a6c88ed046c9e66ec40ff514958a601912a5a1408f27b8deaa04403300c857a02380321e3a9b204680fe2978b062ca938a3368381046c20200c40ff03f808e00c878ea6c811a01f83620dba64605890662ae815635a889a35b8e1221e8c5295880a232e88523738f823bd843d055c032046807e0588aba991836e4ca808e1e0878ea6c8eda3c085ba05581aa87882be1114157046836e4ca8eda00c857e02385ba02380321e0807e991878e07a411b00c808e1e3811a2de8372919a3aa1e0a9b2055a73e4a387aa12b83a206aa1e2111460f77084ca77d444749a885246597750e8c08e00c878e2de83729cf87aa919a3aa0cfc78207ad26a460415715f8031046c03215f8d6903fc08e00c820e1a58b85031c0fe305403300c83661e78b0261a404b14a84d618e403300c8b028ea83460128b7a183a771012c0328ea8d0e023a9b2055987235b8c42314804a03183a29e583ea2a08add031c0322c0836a1e7404b00c8d6a2c0a79a3e2403300c8c520128072a6c8b7e4d0811a2de8f0296f83e207a8212031837295989eea2b89c6982833e24b8f36043411b023a9b24d08b7e00c8c52012807261c8d6a35b85a63428d06340a1621a5a83a4a78b6e74ea5be0cf8e2a3cd8ffd00cc08e1a5808e1118b6e6378b7a35a98720558b620da804a01ca9b22a4868aa42842e17b80a25d385b218d803214f811a3a68d9220386eaa048472119861118dd2e640b8ef65fe458f60286ea5dc4447012808ea6c82da18d98720e8c3721ea85ed0b6c0720f683e20e8404b023a9b224186960b6803200f804a0cf8e4e0f88aa20dc8b6248942db0238696a6c89060b6844603182aa36f44470b6808e1a5a9b22418d6a90f92250b6e9b24d084aa2ac8c520b6844635b42db2ac8c52a9d8a82023a9b24d0869612a868a2418b7a3c0a5563a18e768b182ca637873261a835e1e1a16241982da9f2858e43d47332de8bd60faa1e22ee88364c795f2581962e24e87312acc08e1a2a9b224185ee2ac8b7aa3196b63c44ab317b86961a2987216c92260faa9f9241c6a60f88e4e2a083ea023836a0d78b7e4d090662418ab20558d6e3108adf1a2845645486ad2ace40a3c48ed21a2a821241c6a60d7836a4d08b7e41983e2a9d8a820fa808e1e183b60b38c5235b8d663c089a23998262008868a39d8e863e182ca163c53a4d08b7e4518ade16396111a9e9b22f4463b) (ReplayFast.packedGroup 6 0x2f88bda160857e13a85061d381ca0dd881e2e4802a21b89d226c8ea22208b6602e8e4e2a08b8220282ca2a58baa4cd48973188b66220d28a12c486f010857e3868c4e2d9985a12c481f072837615f881d211c36a39543770e0804215f8e123148c5a17c836695886e5072c57e0728699092cb864c380a2506824a0dd80ea37344970e0816d072c1ca0e0d4f201042e722586ea5b899a60f59991072c57e4a286e5010cf8e125838215f81ca4a286e60109b0a2de9b2a0c284960e0857e4a2873202886e60fb881e0109856108870a0b941cb0e08e16616857e1b98f8e12581ca21484ce0e080426c28f0e3a18e7699582029f58846536a455214c086160857e04ca64600a88e21b99e0a4ed41cb125838215f928a072854b04c81061b941cb0e084961cc928a3e3857e07285023bc86e62068709072c4960e08582072928a1cc8a82a4b8e0215f854a207c6e6615874d072ce1615f802a1eb9dd61b940a7072882623f84620294613235808699144970e084963e3857e1848e12383858202886e64808d562078732214866b902834616f8669214e3aa1d3870a409481f08a822219f8ada20d881e450483725289763339a763d29a7d19fc22a25d896e23e99ea3d299f119ccf7e64b466b9dc84ea1b746130e0804215f86e6125ce12616438315f84b21a680420e08e121848d6e3418d0a1b98b92332a162958438312584f20e0858215f8f8e38686e600a89d2991807e6b99c190e0c58215f8e0e3808e1612584ea13b84e63e38f2e19a86720e0a25e7b486e61d78f2a23f805665c43830e08fdd19ccdb2028a242848a2467b3802a33e8b863259249125cf8e2d94423138842213991e21258466777442313884ca108831a1259df913dd77e5e1956e2bc96690fcc3f21398b65063c4ea139818d0f1ce321c543833be875e8ee418f063a0c50c9c4ea13baa9d0b9cdde8319f3e139830a063e02a11f9db5055c02a028404f0f19435010c58215f804e0108026104841a98f81569c48b65041cb7a61593b5013c58213d82e63848d420138eda0c9834606381062e6874654686da09884ee5be404f0b98e1213d804e1608e4ea6c831e2de8d425a6836601fa8d2958921a3c0838226842e713d82e641785822d98e4e991807e615831d13dc2e613d466b88ca252138a08d013c2e601384f73558b72782866a3c3404f01382e616084f606b86723538e123838b9a160857e2e18b7a0ce867e21e8caa0fd98de3998a661fe8b6a3c08f0919fc7c623e822119ccb7a3c3985619acf964ef8b65198e36a021a6462d9438f0e387c513dc04e0b9858215f81061c2874e13da4e64d444f70478bc67894107160857e6158dfa384818e0ff862a01589ca1408819013c2e6160857e19f8b7a1cc804e04198560c9e40a160818e3508d4e3848dfa3838eda0d1832613a84f614086de12b83d208092e209843270d983461b684ee3e2a6360c9820224c8261041c70a1d39cea73ba232198a2523838e12353a24e08a822223e8cce2b687f6220810645ba5bd198c4e2134a08ea6ea181013c7320b9857e3559e0a1c2874e88ca25213884d2823a18204c8f9601342e715f84b219882e65e5867e15f978e15faa590b9c57e160866212ca43a153866a19c94aa65f8b7a1cc99aa5b7871e19f998e2cf8a9ea1c919e53c88663688cfe65490f625d8b424f48802059911e0b9893519ac57e19884b2612857e613866a19fcad60f7903919acf46610466319a866219f98961678c7919ac83619a9822167a98d20dd7623d297651f1c11e2f180111ddc18252c47338c88502abe471780ea0e211f9dc51a4d036665466f4a28af508be29a08ba28118fca822d883ea345463b4a2a1e20be46370fa85c300c8b5a2378bb9161c21e95844472858b4e40043a739e844613483a64aa4447111a2623aba259111cebe3aca2c110fce7a4af8eb61348ebe894440f0fa87990e8de363be9e2105cc1724bf432b87d9e0287f822e84042bf7e787767f642af3468d024f5417350c9c6605c429f00a83890a4c182501428f02a8051060c0460608229063cb7a782a40a0d1a4663368291060cb9e011818e07d859e060928a4f8418f0118f523d094a9060c0463ea8b5e167802a93991d252a94965248e8e51794f22b9897233f90f606389b20609499063c046063941200a94962d289f6939949247481da526862a2238d5e51d884e3c89199076cb4a2d7916ea0da3923c5888a3968d2a230923506acf4205080d9011c04606a93762f0a1e24e283ea00a8b6206ba70a0508a9a2b194e650994fe4ff94ca54e8ae62d48d3a1ee829a21b89f63c988b106ac1aa0e18b9e07d8f420e18be62e781f60768b924e28a5e0df88de0fa8b7a3c39b0a0dc93be0a0c5da73441db87894ca2f9893a0a38ae600c94e63c38d36396a67506acb7a9b081aa87883ea00a828e06ba70a05094ca5398ae650994fe52187ba2d289f60cd8ece44d41ab06a81da42a941d076c1aa9b094f24798b7a33f90f6)) (q (ReplayFast.packedGroup 6 0x45a996d092d6ae62b976a51d989e45a98a1068c6ee1b8924e640417307282ba02982020049b1205b80ba104858215f8f8e0208626a2d804e96f83fe27080060478172765416f96d80126c4816e8e28e1905bc9b216081ae15f866e029caaa072404f0ce909d010c64ea46884d004c01216080423838dfa02981ca0ac804e1a3816ea9d827a09f91fe092866235090f505bc1a2010404f010804e15f816d092c68e3d940a7072801209e820202985f21778e460108c5298f80120ac824a3a289fa6cd8b6e0a188e60d78899092c0723848dfa38385823558d429c490f6449a396ab68662aaa40a7004868e0724043072804e00480a601084ce160857e0ac80721b98b7a3c59b0a3c38b1a390868e09e8e826caa63e199830e3a7a5321f4404301380a6004858215f82ea01086e60fb822a6c280e61cc824a31e868e2d9424b1b98b7a0ac868e09e9b2a8c19215010c24a00487320108bea2f88bde0e080a60ba804e028858215f941a0b180e60b0831a108847e12983f273483122b3887e03283c50b0ccb627f9216734424b0728012013857e0ac80861b98f0e1a3920209ea30699440a7029801213981ca1e4a3a905bcd4e1b940a704c8106013816d009ceda9014013013858215f80120ff802673484f20298b8604789c2386885e3db40a715f804e16080120ff802673484e613b84f2028818e0928e163d7885222b84e28059f667fe80a67a7424b36c8e1a184824a0bc84e2621424b7d39f4a7d08c667ca4027072857e013858200483fe00984ea8ea81a20d1a6f633641a315f804e068402715f804e00981a335586e5009c57e160804e00483fe0728e0e3848026028aa762a08b86373817221e8caa0fd808629f87fa210872a399896a2264173160857e2f186e22aa8171009cf823538d523158b8621e8249004c1ca0ce82c215f804e160874aaa78cbe13e83262e6839e0da80260048ef20d480a20dd8bc62aa83ee1b9a8ce3b88f163c38ed616f8dc632d86a1004cb9a0b0874a15f85820138326aa780260e7836a0d98cbe14284faaa88e0e3848012068438f0da90668f08261068ce0e17c88761918c5212b90660f440132ab875a0688086057887a0e38392004822220d82290e4d37a05c402704a804e160857e0098c06303aa76a88aa3e29d83928f0a7123b943933bc83520dd83ee08a80de482435313b8cbe0ba42f31389e9e7d99bde802418f75e9d861389d95013c58200a928a2a0a52a2d881ae15fa45e0138e1226ca8820638ea60ba8bc616782ca4a442eb2a38eaa13884ca77e42cb3659c6e03a8291063c58200a8b620138e120b28f161398a8206b89b2a208e169179ae6997928a94a857e153818e1dd8bc60ba902a0e4842217d871676e8efa1b042eb13d979d063c04e26c8e16384858200a8b629179ae64a28a8294a859e06397d65ef97fe5fb8d96452418f139902a108875e06342cb13981ca13a813290186ca191865e160802a991807e17b8e5a2d8804e38498562a081ae26c893a9179ae6997928a94a857e1538faa0ba82ca2928a562f18dda0798fbe3f090b242883523cc923e578993e8de99850bacb6291781ae00a8faa0b28bc637681e63ef8fc242c8fe20d49c623cc82ea57842cb2d8a45e00a859e0b885e64819c6e1ee9b6278f84e276e404f072802a4a28b622e4857e2ee8bae2978a6a29b804e13a84e604c8056051a48a245a16211ea405013c58200a8b622eb8a662ee83669179ae6072928a2a0a52a06b857e0b282f60138da22498e1a2cb8f160bc404f160802a4a281ae2a0857ea208ea6013859e0b8929225b893e541404f01387750bce86217b85f2185847a3bc95622a38a161d787550b2c58200a8b622eb8a5e2ee83660d781ca4a2aa762e4857e3838dfa41983a22ab86621bf8d4ea2d8c52098864a0b2843e1dd42cb160802a2d8a45e6b9a65e4a28a8294a857e0b2859e0b883aa36d8fce0bc43ab116896e40a86e263442cb1f1856e0b28f320ea46ff43d8d6d198ca6a299a7210e8cb9200a8b622ee835e2eb8a5e4198dfa0d981ca0e885f235b8f0209889ca13e85028dd45f765081765b2404f24e811e013849624289566504497648894a649445b5f5896e5ef443f167928a160829206b857e2ab948e51686fe50b43771d780a10b2d4b26568a0e25289a665c41cb125858206b838215f86e60e080422fa8bde2f6858215f8b9200a82ca0dd81ca6168a822e184562d884b20e88b663cb86620158146991969a01f834617c85f6311845a23ca8650e8cc52418a561072e36a6ef80423138c6231683760b2802a072858215f862613c985a8bc8b8612c8ad29588c0a0d982fa2f18aea1d7843d0ddc2ca15f985a1a642cb15fa85e26c89d23858e1200a8382010858215f82ca3968c6222584e60dd8f8a4a29ae611684b28cca86631d8ec20e88d3a31f43770dd899220a84590ddd7963e284590b2c9b23858e06384802a07280421608bda0b28612a6e8c690b2ca82a209365072c042) (ReplayFast.packedGroup 6 0x107cd4a00c847e1628d0e107986911fcd0e10783ca08786a5107c3ca35280323438d422de821a0d79ce641983fe16293410ffca72340841e0229b210f2cd0a34183ca07ccb7a2ee835e3a440cf07c820e03343cb3528d4200ca9c9061c10e054897d043c10e061897d0bec21a48a42a30d98bd1091c3fe2f441030a89ebd034c0d29118b9e878863a06a8171008c022006800615293d503ac07e05840230018b6203a893a4a2802a917a5aa0d58e7e00840eb001928a00a8b62917a5aa004835626c80232d8a45e00a8e4e06b801a4a28f0e2e493d62908132991814601f85ee17c84f69fc89ba2ce8346558401b1418132001876e290801a9918b7600883620d9974e0e44023141801a99180062dd8a421db813217b80225a682be0e48bfe091402317c85ee0018506006a646290876e41f8b760f28f0e10684fe1d486ca1b1a55246484b639583da00485aa32d91c20d581720be80ea3cc847d006c006290876e14184fe01f85ee17c813200884f61e7801a057836a0d782be1b2a1620408da239f891e151861aa4b44ff13f850700193d513fc006290876e04c8e1e38b845a367a3d2184974e31a91b285844f718586ba16c8bfe12e44af0af922911fd04656342cb24082c90a3c07204a828d11ac20e06d445b232876510fd2125cb442304c835e8589a36a7043f312ea87a8d9a3ed0f2c02a90fa6450f1c9d233a43ab83386f10e8cdaa38e439f10685a50e4e3663cf417f1af8f3d05ed27249e9b8e6e884d66ec400b05e800a05f437713784d27c043530dd83510e0c4c277e437f7c284c27c443538698352888437786984de130a1d50d4c4d285c433b7b19ec22849e810c9d5ea037968d0c4d44a2a2940903ac31203780ea5308a8a50543130a495ea09c8469091c2461b187aaa2285b10c3e3aa1b2a3c10bccb362c78b2a2c486c69da42e70b9a8a90bbcb7a46d42e73e784e2136a2090b4ca7228083c90b2de327239dad0b1cd5600c42c343895d10acdf7a32082ae36b42870b083e20b182860f882b254b42c70b083b60f8856615682c65f293150b1c2c20fa83e2156856651242c3a7283e69c042bf04ca366901a1610acc3ea0ed80ae0f594210a1c5569c098120fa83b602b83d65a0423f08f84da137a0b909fc35e1b58a3108fe2a6135a0e5072c00634741b70018589062cbc60be8f4a05c412336ca9ca06d81224a29119048cdb2a7281b60b38122062894e66a99528b99b3a39b8182038803622496dd00ddb3a8b98b622e487b20ee9572ac2803605388de297837e4ed82b23c3418b04882ce36ca9ca06d8f520b893ca8b99b3a6819bb6038857206297461ec83ba08f8036057814e7608502195418b06d8db2a729b3a6ed8f528b99a060bb8f69048cdb2a7281b60628f523da8b5e0729bb60489a062b4a95eac29bba2519745048c1b636ca9ca3da8f520488a3a6ae412306d8db2a7281ca6ed80e2203857225e8f6a22a8a0a1eea8da048a1f61dc883a41441233d482ce0728db26ed80e222a8f6a2038a0aa36827e0ee97461ee897a0a19e3e1dc883a78a8ff6048866a64642872038e6109fc80eaba41cb3d488aa0f99c4e983a65e6819aba1ee827e0af418b36ca9ca06d99aa0b3818a06081ca5b783ba468890e65f8e6e00d82d1062cdb2a728b6206d99aa25388aa0f99c4e598a60e958a65e39b996a65f8d7a0629b4219e41cb36ca9ca06d889225341b736c8fb23d08f76a728b5e06d8dee3708dea32b993e2b4a95e708997252cab0a96396e506dc1ca36ca9ca3ec8f763d082868b98e6e4a281b66ce814e578985652c810615880e262d856665c89425b987b20ee80360acc5da0ba42873968f4248f8d3636ca9ca3dd82861dd83e6713a60e9588e6e661893a99d42873d0923e34d8db2a728fb22d78f760a183ba5b9894665ca95e39b9ae66d899850a1cdb2a728f763d091a224399866d88e6d072cdb2a728fb28e48f0e3b58eda8ea81ca359a6da316a812162827f0f98585072cfb23c381b73d08f7636ca9ca4a295e2237a2e66ce957239b94b25b99bce1589971068c41210693d5040e9c62ce401349781b613784d68374007004a9b20018012160810200aa9b9040c00613a801215f81caa6a859a36286e5029e7aa245a44a1964007160857e029850a14181ca04081a200192f62b2400702981ca00482ba14181a20408412160857e020804e0ff91a60dd8005068c0a60728e0614184fe0048b622eba37616d8915040d28a02981ca14184fe004857e028a32e1a390566c4873206882e5029c0126c4810202e858208080a6028802a2d8816d092cbc6167817336582ca53480de57e416f3e380823694103004816e6c480a604081a205c40070048f8e3138c626c480a615f800505cc0126c480a615f8f968e2836a001e9421ba99a64c8800661d86b216d9fbd040c0126c480a6080816e02e8412160857e15381721cc827a3e3808218981a20b983722cd884296f8102267824a1ba99a652b96e25e6993a)))) (q (q (q (ReplayFast.packedGroup 6 0x508182112406702a80a201e800a8a984fe154877601983ea958809637fa29902ac0a22e7807a07d80a201e84fe156a20206da1e233b91ae8a6409713f848a1288472792a1424e9a0b501ec0a215ca20213f928a2d880967b881c6792807a00aa45e96a407b02a80967b89fe60d7807a2ea8b624a2857288081c6792807201e800a8a984fe7469d228c682b231b8c9a324a29a85086b6349847237b811240c880e21691128a08c2633140ab2d8857288080967b89fe601e81c6792928aa578225025c0960ee9fe5025c07a002a2a62488b6215ca20206884fe7469d22148852e4f5a14204aa882116a8560259e4a11b9fe62ea835e85880c23248e4a8c692964038db237f8c1a8aa98da8a6407b15ca2028a481ce0749ee279280a24a28a9101dd28a0e2400b13f807602c800901dc4fe07e807a01da20101ec0be6e7407702fa292375807a13f944d002e20202fa2920028d7613f81ce074855e0209ee27929fe604a903e02aa97601d8e2203c985a0ee8d1297841fb07e81b502fc22e792857288082360719ee2002825e85084fe8daa38a02f903d097c22e792857288082360719ee204a800a020842a2f68aa6a85423715b8572880807a13f8236564a24108ddfe615b8572880807a0028d7613f9d1a74894360288baa0f78dd21da944e89c8e1e2748c4e566422f15b822d01dc076104812a40f8b46194a8561cf83b6358422f15c84fe880a702002a9769bc41fb01e84fe011945902fc8aa08b407b15c807902cc56e06d407b880807a0e59e4901ec00a88084fe01e93a6850847202f407b00281fa89085d28aa84fe0b383027c9807aa6ea36a22a935e8a0407b07ea2420c584fe00280829d1a20201e8d767469d2208da29a11ca14202c88a2a4842378e2800907ec00a880849e02fe38a8a6407b002807a79284fe02fa20209e81b502fc082128846e8a6a14202fa92e0ae841501ec00a13f8076a1b80674a280a1002e0b6002806607e807a79280aa7469d22647a29a119849215fa14101ec486118807907edd2274684fe002806609793d604a9fe608d9e4a068828e01c83663e2835e0af88461b2a54e90ba85626581f908dc286850800a097a202019a0b613f805e08daa310a9e1621b282bd0a1c00a09785124f5427b13f8285097e0b611a9e4a017806600284fe13ea142a218237408900a161813f23580ef021a5f5019c00a03b9e4a01987222a44067002a0b68908066120845e01ee20213ea141019c00a03b9e4a89080aa82d84fe7469d2209e9f2601982d204f82360978c3a109a2aa3068c3e8a0885ea0b807a9798a2a289834e0a9a72a0c8835e287425f0028512850a0b6401917a10d840508dc2d282d827a7c9806600280ee79280aa8a48d7613fa29a2b88c2a31caabe404901a17c8fd24448cc620388228a0807a31787e6979834e28282ce08d825d0b4c0ee79284fe4f5856206d427b00280ee792827a2a440ef03ba20213f81b60a1c0d202840ef8a4a0b635d84fe15381d2375848603b8e2251340ef002854e4f58d8682d84868a481d2017888620388268a08c4a02182d21f9400b82d857288093d60a19e4a01784860f1a2028a48dd67b881c604c8d767469d22002858289080ee850888649288322098cf68a6a28212ea18e23888ce3e640ef880a2927b888fe0718d7613f9d1a748944224c892e9a288062c28b2e2cc8cda143827e399861a8a0a92e10ca299002e29237588fe071809a14280ee8508fa23eb8fb6443904a0028bca15d870e143a271161dc728a043c77b885728808286792a0b6121805e4f584fe184a28230f83c61c945830b5a0990f1c5728809ee20a19e4a13f93d6184a28210ca29a32381c682d8486374944e0088c460f180a10a1c5720a180724f5813213f8156058457f30ba2410a1c57288082867f9446b158846915cc56e13f81b515bc0a20fa9fe5158c4fe4d180a1152ca1201a43d331183d1142c46e02787e913fdfe6113c3e6028439712884868a6a38a82d42d390680a10b1e43e02841fb02a81fa61142a30489175031cc52031850a0a884f635942a31428f0217688d20d98179031c0c610682a1031c0c60a8c5da0a840c70318d0e3e184fd031c50a3558f063c0807e1768c5212a80c637d8e0a0b1932a8b1896649e42c72fe8bee29d8a064d082d204c844d031c50a3c180c60d98bb9031cba6175850a0b185da03183960fb40c71428f023228c863358ba6175a3ae35582c62fe85da02882220fba03219f80c6a87836609bc14605e40c712a934239c842e11d826e09e80c6012450b17682a213fcc523438d6e23484fe2fca58913fc36604c85da46c817907be7f61308de104dc006367813614f41533558b7a3c48e763a0945e637819213d8bf67498f86a9b81ee4a583462fd8b7a0018ba638a853e322813224ca43618a840208883ee054867e08a855672c41ef0d1a99617285c616f837207b8a82a2080062e984fe08883ee19fa03113fc0064a2805612c8e7113dcd42) (ReplayFast.packedGroup 6 0x2dfaa2204b88d23008ede2e99611034c096006806603487822f440d300c802a0118b7695485ba1b34097006806618893d5006c0960348096011801a61540970fa801a0199cd2a3284ea103401b18d801a019803200080d1006c0320198b021e683660068b924da85de2978095006c0322378b021e584f213ba68a1e6a3aa9a880660ed835e0348f4e3b683862a280da00684aa25881766d9a3c1034c20202d40bb25481ce4a984a6045406702e83ea019835a02d406708d81fa011834602e83da0eda36a0d6841249b836a03482261e385ce16d86cea6c80823e3a38a9918e1e304975214892b609c80660c480fe59f8a8a6029ef2285427310f8a8a0c98a165499aa269e855605d8339097dace2a29741034c1fa0344237174822707e82039a8804507ec3ea02e416f5d3804502ecf8e2f780baa6e969a4e08b761e685ce95440bb02e928a02e8696034879902ec706089879a02e80d31cb804502ec706089879a08080ba3e38c628e28082a6c835a10480d207e863e0db872e05b42273e38c628e28082a6c835a104878217385b61b38046034863e07ee2e600a811e11141eb2a69b0220541ab2f081aa0388c9d06acb9e0368afe3d681aa68241db2a28f39030d3d6290876e12b40671d495820a482725514047011a9b201980c207681ea1e18bd107ac04612a806603081ea00c88d2239934203c80021e783668f9a16226285ed07ac03223493420008b763148bd20d7a1626dd8d46a1e41db0308066011803223488e64d080f200084aa1e883668f985ea85840c38ea8045019c0468ea804600c80c207640470198046076c00602d40ab02a800a7c184c67c341170458382784411713484de77840ab0dd837d019c0aa1e88796ab0804601983b60f686f61d4811502ac0aa0f886fa02a83e2a6a922902ac0aa01180b502ac68a01180aa174a9aa07686f902ac0aa4f541db0d78786008a9aa3e380828e281fa12f83522f78be238b80a23bd8ee65a98845045d2123a6937661b83d609ca97e3fb8bb1011c04608b825d011cb7a6c28f1608b80c2045a4526dc835a0f6878e1e2822e4c08b660b682ea01180de928a741011c04634f868654f41173c385da0454067089806602b81ea08d81da07a806602b8f0e03098fe6b49a3e34d827a1e283b685e972a171871a3bc427b6c28f0e0a0a451076c1ea07693d5097c35a4f542376b3933a34c800907ac06607a822608d80ae028835a8e2858e32c92a508dc22607a806602b835a8e28f9608d85b61e3878249a837908dce7a0e98cb216341eb07a8227089822f2de93bd089c06602d41eb01980ae02d93d615e80023c39b0a2de8e822a089eaa9d8f169ab8b2e25a8cb236a831a3aea6c63238aa21e38fd9019c00607a8066076c35a4ce80a1019c1ea0d6a6aa089806617487863e3a38a2f790be0d480a23ab92a5019c7a20f6822e8d9851e1438e1ea5d80a234b81da19d808204c835e0da806673f84de726422f0288d2e0768676073c1ce13484c287a42271e783b64e881fba6a881107ac50602ac41a001969a04c8bde2fb8bfe0ab81060728cea38989da218885602a8021076d87e1ba982d073e156137a189060e40a0d19d99046cb7225a811a39d8f11046c96a0fea4a9030c35a000401b69d8f4269f400304684aa2dc815a053815e006818200083da0ed83660d785f298f85de07393d6133a6061e287120308ef20ae93024e880060e1912a3d341cf00680020d985de17c835e057814e04684aa35288d23c0a3c20d29342181878a0304003734811a00686061e6815e12a8b721cd8eca48683623c080028f0418304683ea1709cd1006c15a046801a4d183ea03485c20ba401b006811a1a5815a073818203c808e02b838a0e18bd244a83b63d341830068182046a8c61e3878291485ba07a401b060815a0468b72355801a0c193d5073c11a9b6818233881ce1e3878614e41cfa31a45216e833e2f441830d78bd20469b0a0d785c26d185be2cd9dd6a31833d05fe28e87184ca836411b056817d000c11a000417f060817ea72418306088de2dc8bba0d988d207c8f0217c936a2b5a2e605f91c2162a7020628529060d3d605fa9ca6ce81b500dc38a8b9999a659993203893f200d417f3558505050c14287084ca835414313884d2814411323788d207c403700d96d903cc8de4f540c339185b23a085be11440bf187863217740970bc830d019c41a05f851a10040430198faa2d8a45e4a2829206b802a02f8f0e6158e5a1dd804216794d253b942e523a97e3fc8cd202540bf2d8a45e4a2829200a8d42353877616794d253b91fa02f89b2a61916e2b9a3921ee81da3e140bf06b859e50b829a2d8a45e5348abe00a94ee34a95065178ae654f893e22387f227d8b4a1ee8e5102cc1a23898e1e32d89e102ace8a9629b01025d2366b98ae501ed94252599525b299224fc95c5019c142060953d002c00a01e84fe0609459002c0a201e800a8a984fe02a80668808e0606da29287885fe)) (q (ReplayFast.packedGroup 6 0x7081fe0558a820288056274928a06b81166b9a88203883267b587ba0b544178e79d867f8882e7f6440f21a9e01101c4066e998fd101cf4aa6742ff29c89fa44540cb08b80ca0bf8e3e53644031008406780848e8194407126848276c4403788a08a121a1dd0adc02e04a82b50fec47e35943cb31588e633083ca35943f37f79fda2089fe10d0c3420d1a9a50e6de4e8a1882e8a741ff21e81fe04542b70ad839908ae74e33b404308a8b9e010812207d43ef1d18a590fae4da04543e30019ccd0c9c326038829d0f7c20e4f541374a2816d006c01a04d407b006807900dc01a00d42a300682a1054c01a054424700682450b0c01a0b0418b00681890f6c01a19f43d700685f50f3c01a1a443c700686a90edc01a14c43a700684b10e5c01a11e43870068dd90e0c01a9c0437f006919d0dec01a1c2422b0068229088c01a08843770069e69042c01a042436f006a8cd0dac01a0fb4363006923d0d6c01a641419300681910d4c01a4c4434f00693190d2c01a4c241b700681b50cfc01a650433b00696c90cbc01a653432700694950c8c01a65a4317006995d0c4c01a659430f00699710c1c01a572430300698a10bcc01a5b342db00699610b5c01a57342d3006997d0b3c01a65b42bb006999d0acc01a66042af00699a50aac01a655429f00695c50a4c01a576428700695dd0a0c01a62b427f00695a509ec01a4c9427700696dd09cc01a5b5426b00696d9097c01a5b4425700696ad092c01a5b84237006954908bc01a1a64227006874d080c01a66a41fb006999907ac01a66841db0069995075c01a62d41b300698b106ac01a62a40570158006691405701589b206a8c4200a81b235b405700689b206a8df2272819e01080562698116383802a9338ad69d6903e27b896e48f859e57180e2012c52a012904106cc9f296e41ab001a6d103dc8e600680f600a9b0a1b9417300686e503de36a05c88e6001802a4f5813203da40505cc01a23981728da8a4206d81728da88e62908216407417300688ce23881922ce416f006824905ac01a3c38e5a4839755059cb0a2cb8f1504be43e06b4117045812206a816a67f98d2059812e4a295fa05b9a061b4a43e05c416f059812e06a812267f81d6681411705a816e045812206a99fd045c02a06a928a57e834605a9a061a08f626828eda8e49856045805626c81b21b7881a06089ca16f850239c411700a81aa67181d690f94d205a855e3d89a0a6158eda0d18b92045862a1c08e121bd875e1b69c9e1089f95075c1aa05a96f606b83ce43541670598169073c59e01d41ab05a81ce06a859e33941cf05b816906acf5205a41a72e48a5105ac01a19c801a06a992207381164a295c205a96c60699492075993a0768ec63b6989e0cd8a4e2d28a3a64a41db006816a5b181aa64881ce04581a652484962238176075993a64f8ba242b8fba2d88f168e48d2a22e81de22f87b61538b4a031946264a41d700699363cc993d069c01a90f81a5073c01a64f81ce1649939073c01a64f928a570816a5b181ce62783363b3a6021c68ff2069801a64f81aa648928a570816a5b1829a2e38b6226ca98664d8bae64a8e8e299832e79c41cf00696624a2816a2d88eda3c581ce07589b2272a75a05441d700681a5073e40a3b68b623c581aa06ccd023148da23594123006812106ac01a00a81a505ac01a05a81ae069c12264c418fabe81b270a81a609a416f04b81673de8f56681412f67c801a64b8f4a67a4117674801a6498f4a67540ff87e9e02209a1f503dc01a3b686e502fd872314906aa0e406702f8632187806503cd69a4f540db7c3a3f208e91b9034d3d6780809a05980f616883667c3a3f217e982902dc5d214585ce16da20a856a1da7c3823a152408f4a2829e58240470a6a44d00ce9ca006c0d2023801a011815a00c80b5034c01a0f8808e05b409707382d6045408f0aa8019019c0c6178401b0348046036a6c24dd80da02380d20118096019801a9b083da1e380f200c8f8a0d5922603786ad03cc0da02380d201180960d9836a019801a028a6c20f687861e3841a03c8efa12a868a1ab8a62489855603784b603f80222909e1216f91c22a4827e5d489c24e38ede09d40ff037834635488e623488de07a8c020958ba63678fe61518fc607540f3036808e034804604c80960daa6c20d1801a0f683b61e1878e106825e489843e2a280f235488e62378c1269e93f267b938e44291b216aa38503cc0d203680469b08096019801a0ed843e2a29ad61e1878e9fc871e1a28a6102dd85602d40db034801a011a8c602d40d30fa8097023809608b809691b8019025c09602d816e025c08e468a5624e2a1e24a2934629780962d88b92019802a00c8cda0088346a1483f1025c06606a873a063408f025808e170809600c806600080d202d408f0198096034801a1e3803223a8b7e4d080f200083ea0ed835e011a3fe02381da03640d3019809600c801a3518d5200a80462dd8346034878e1e180f2) (ReplayFast.packedGroup 6 0x4f5813204181924f58a422d882be12d83664a28076026835602782a2015802a5cca64609880861b28ede28d85de3a28c46387851608b80a605b409f06493d629082be0d9928a17c839617b409b01d93d63e2928a8b9811d01dc09a01d8171026dfca4f540770f9922901addf213491da8ad406379d88268ae405b20c882279884d277b400f35580f627387ae92a400b003805a00281b60028006002821608a80a1016c00a07f801308781b5003c00a06d8086003832e07e87dd003c00a087844e35c80a1002c00a00498de27e8c5614d88e60218016018839e01a800e0fd832e016400f0028012003853501acc561ca8a7e1ff8842226406300280122398c56005831214d4013028800a00480620178c4207f8c5a33084f68b6814a0708b9e2e49c4ea1d89b604581f636b8326103839a6bd8dca8eaa811018c2c6004405f05683fa330401300481fe016c00a310804201680a22e4928a2d8a5622eb835e2978ad28ff9066045a95a359834202b8c8238e855e00d405b01087d6028802304a802a01581ae2a081bd004c04200280120088076103a1f6045800e002802287fa066780819a2378d6a13d8d66314a20a016816201f8c227c3405b00288de35a84f63598c528828eea008a1fe010812a16883663ab91c67c340232378c42382801735984f635a401300288de0208c5a05881920048e0a35983fe1df4013002819223780820588c5a01080761039c9e045877e003c9d2028400b086800e008a38a016805e1038116005800a004a9b9005c05a008a38a017840e045800e086801240f400b016805e008a38a10381160038012016a15a0408126780809a0868042168840a017a1f6008800a8e2a1fe2a0836602a801601880ba3e380b62f688a211540630169e02026a15a017a1f601880228e2840e87f80d203e806a804823a16da1d9005de0287d80621e9a1fe3e88fa600590860368e69017e36a008405b008a38a003821a010807604f88d6184810207181a9002c05a008805e027a36a87fa102002937e0be409f8e28021017c00a0be8022003821a01081c6040813e8e28075016c022003821a0108612a6e88aa8e280760ca4023086804200283564f58022159855613681c67aa8522182823d008d3d60d5876e290800e0868042016809e3238022017840203985122a18116168a72e18b80ca3a8402308693d601680fe7c3809e323800e184a1f60d58042002886204580e203080220bb82e68fc8a3e68a935d030cc8e810405f0868a421db93d601680fe7c3809e0d5a066017800e18480426c080c240490163f4909204e80ee876aa86038811621280d503bcc8e01083d234882a603b413b7c3a1f600280220bb82e68fc9a2a41340ff010836603bc51216840d7002a06630c805e87d876e2909f0e03090124058fd242487be03b88aa2a080d503bc00a8198c3201792f2804825a48c40d715aa92d030c00aa93a065027c00a4f5805a145a206003821a184a06630c8356017840e363819a630405b003821a4f5861201681161038356840809e04e804200280c20d985a2148851a06940c301081160389f0e819805e4f5800aa949006404917a3f48266aa1a3f28768c4639188a6a21a205016c356840809e04e800a8198c32017800e08693d6184a1f604c880e016816201f9f0e0358a2e1f082e6a94923240190164bc917a3fa8fae16f80fa8768252030869e1658bce10e40d7002a06630c805e4249016109405b003801326f80a1003c21a01087d600380120d9800a03583564f581d21489f0e819a206144805a30c813a8409bc2a2140d78e2a36a07f401376181d27e5400f003880e08680421f5800a87e9e420048556131a19a148a296144a13aa8c90324448c1e8e2a28d003c21a01087d600281160d080ae15584c60039e4286680d6148a296144851a33ea13a360a269003c00a08680ae131804215583421f581d22559b1a6c7835606a9dea761852279385121468cfa7749e3a717915e3e4800e1809e1a8e282a623381fd02bc0420d087d687e80fe780898203b80e203d838a4a280ad0d0c566261a1f9086c21a7df80a10cbdc4e02842fb78084c677a421b028832e2758116056821a10582f90cbe38a0be409396980910c9db1a741882e743431393980a107edb3a02841a7881a1f233e8dba36041570649af501dc56615781c207f81560d480766c69b1e06988da237800a0d584c677a832602883ee4a289be942826a0e281160c493f207e432704c83420e441a76c681aa06980a106ac00a0d584c6a6e9de9069cd6a13d81a6359a3aa3168049055c55e07081fe01d80a278f802a01589d206b8a82045a8821689d6628883d60dd87ba05d831501dc56605580a206a82ba8b9811603880750aec1c22a0a5f62d8928a01f838a1ec80e2a20a95e04541ab05580a2071856615781fe24e85a26d69ed67b78baa20b81168b9a4f221f832e0c487eea6b888e4a283ba431838a09a90b24dca6fe06a81a60ae4157071855e))) (q (q (ReplayFast.packedGroup 6 0x6449ade5cf86d207a401f0f9800d004c01204c801e01688de041405b007801204c802604188d207c800d007c01204c810600483e20a5a3a9004c01e00481b6001820e056805a13d84420fe83ca3168069016c1b6056820e004801e0bd805a018805d01ac00a05f887a0459df213283a9018c092045a39e01a8009017e1c68af84d28a3405b8e282f500fc19e26b80a1007c1b6027893a00180ae007a8ae00f8d0e0858b5613c802612e84e613aa4668e182423058186033949d00fc03e007809e045805a3108c56083800a0178062209a0d2132a1bd018c60e002405f3288009016c01e001805d00fe9b2007c0ae0278116007805a8e7a38a083803d016c1160f7800a0ba882620c831a453814100fc00a01690020188826134a1bd007c4f202b80060278106106893a007803e04383e62d540af6ce800d024e38a0248879028c7f6026a2ee24a8206982409f003893a951409b2d7800d022c59e003407b05da9a29238a1a43487623f281e1013c1ae010805600aa576045808a40e8ac6a36807a028859e0139722503809e5c5404f028859e01e808a00aa57640e8ac6a368116010928a015804e02b809a58d404f010a8da0459a6e5889a921ee80e21b49d8a63b87ce01340a301e808a00aa57640e8ac6a368a9a958893a04581ae010928a01580a202c83b6aba831502cc04202c80ae0b540b3a6890ca42887f24fca37a0b440a30458042097837602782f101ee57606b928a015802a01e408b468808901ec07a16782e1022c08a95d802a997811606b928a01580a202c80b602b915a58240b75878f6258640b357f962d02bc0421ee809f2d28a4602740a304580420a783860b583060a48742477409f0019f9d022c04206ba576045808a167809e028805603897164529721028c02a4559701027c08a00a8056010a5760458abe958893a0a6809e02881764fc80b65f340a36878f62686409f022859e00a805601081ae95d8116038a65e4a2809e6fb87ba1f3a8567a581766a4804205d859e0158f626a5409f015809a68b9a65026e57604593f21fc83c24dc824ea7e98f5022c02a015804206ba5760458abe038a65e4a2807a0e1808a02683164fc82d1026e5764a281ae015802a01e811601080e2958893a6fb87ba1f3a8567f69e9605d832239792d9022c1160bc825e0dd810a2444067767a73a7eb4033089837a07b400f05c80320039e0a3b682222dea40a2fd98560d18e5a3148d2a3509c321bf83c601980426d881163358192350a59e02689aa90d8a5e022aa823e28e124d0409b33587faa9b887201c8a5e26840672de98562fda40a3b680060ec80c69548cf20828151013c0ea919400f05c803202e8b7a53c80ae0d28cfe43d804e0038802a87400f05c80ba0db803251783c6013800e08880ae0d283b209c83360d68b7a53c8cfe43d81da3b382da4d68ff205284baa7f8019013c06600f801e03080ba02b80a205c80322de94f20d28cfe43d8bf25a6814e0019296006809e01380b20eb8e0a0da842a2e1822e026406703080ba02b817200c8b7a53c834a33f90f62fc84ba0328a8239381621f68082001929600680660eb822e0c740cb05c803253c80d9030c0ba02b80a205c80322de94f20d28cfe04a84ba036804205c80322a08e4e40f81be0a380060eb804a0b080de0da40a305c803202e836e2de94f202b834a33f90f60768ece2e2945e0f189f62198d9a20082222d280c209c8336032812a05c80ba0db8b7a00c945e0f189f602b81da2e28ece53c834a33f90f6366880221982222d280c209c8336032a5f600c817202e836e2de94f202b834a33f945e0f189f60768b8a3b390f6366880221982222d280c209c8336032903e00c817202e836e2de945e0f189f602b81da2e28ece53c834a33f90f6366880221982222d280c209c833603284ba01c80a1032c17200ca4a624d83da222a66e08c40a302b80ba03082720d68032028800601281ee0918226149868e10b836a11d8e71030c17200c80ba2de94f202b834a33f90f62008d9a219804206392c20b084ba058807202081ba929893624c811605980e2384804902bc17202e803251783c653c8b7a03280ae3d18cfe43d80d20df886608880c205c80322de94f233f90f60ec91660f381962b040d305c803202e8b7a53c80ca02b8cfe43d8bf251783c60348222a5e811632d8f1e07240d305c803202e8b7a53c80ca02b8cfe03940cb05c80ba0db803251783c653c8b7a0d38cfe43d8bf203283220348042257a69a44790b20358222039d69a036c15e10a8001035c95e2cf803222388b622f87ba34a811632d81c9034c2023b380320d3817251783c60ec800e09d82220cd883d032c17200c80ba2de94f20d38cfe43d945e0f188662008222a8780c33668a9e2cf804225d93d244790b208caa06045816a1ee8d2a2ef40bb02886e210140b76e590c20b740af09e8f460d240a73cc81d5027cba68c440674f5853e0198541026c2ca0ef92b22569dc101dd22a) (ReplayFast.packedGroup 5 0x8855e7e586e21d787720179f9a7e485ce00c8bd1008c00e008802600f40170148015004c0120054027009801501ac08a005406304b801500cd73200c405fa7e8031016c34600c402b003802a005405723580861f8801a3179cd9014c0560b3928a04b82869238249013c056005404b01c803a00b8035010c00206480bd001c006005403f958800d008c0220034033003803e01281b20a080162de803204b805600482560c093f2010404b00c800e2d8801604b802a015859e5b0836263b801201e80430098022958401300483e900fc00e00f8016167918500fc0a60a0403300c800e00f827e07395bd00fc27e3dd95b500ec1c241e40370708161009c9de01040230f98041007cb4a291401b20387dd005c0020a840132748115000c016004800201c809a3c58f0e3b58eda6e080f1000c0160078042004809a000841a3e281328ea8d0e35688de23988d20098346006a976008899a0648c026bd8c8e320925670b9b4a6f89cca16b806e30f9ba2a3a845e6d4830a08b4023005801e0008f8a3558381006c01600780023e28d560e08016007800204ca3aa0d18f8a234809a009898e23988de00481560bf80220454003006a9b200040334a2800d008cb2a2c99caa72c8822246401b00780162a0800e4a2a529005c022004809a0058f164f5813200940170038022006800a0078042004809a00d803e4ef804a0008a82393a8ae4a380164a28c5201380320628122243803a0ae836636b864a14f404f1ec83baac2807e29b82b6014403f003801a0268eda3c48c5200f4037006841d008c02204ca9b20414023104801a00780420208022316801623788e6046804e045800e04883a20cc838a060957200d80e2016805e1578f4a2bc9a81013c06221e403f0448015008c01a00280123c385da174812202a83320258389006c012026801a0688f163c38ed63b68ed203c8c628e281c9006c00e0648d423538d56007a4e6015aa7600886fe01381ae4a2835e0068eda749838e04d822e0e99b0d006e3aa006401f007803d018cc4e10a403f004803e1be809a7ee803f00f800a13d815a0188d663158c42a6c801201a8116190809e135809101ac03e004815a01a8b562318026919a9b2462826d024dd7a20b9f4100fcb5601a88c6919802613d815a0188d663158c42a6c8012084817a051803e04583f2024809e2089f9e1359f41027df4a1359fa5024df461359fa101ae9b20048bd1018e482003405f5cd8f4a09a405b)) (q (ReplayFast.packedGroup 4 0xa6880e24348fca077801e0009631005c02a00b800a0038b620048022000808e00582a900bc02a002800e2d880124a2806200b80320ce806a5c24033008914a0388002557402f00183660038b62004801a518806200b806a5c8401b00a808600687e2317a3d500bc0060d9800e2d88012018825e00ba419002c02a00183660038b620048062013802200280e22af803200d82f20ce914a2d4825ea6287c900dc02a00c800e2d88012008800a038806201380360f5833e60c89562c387f23ee8afa44f4037008800e2d8801200280e2009800e00c804e0c38f320c840330038b6200480220028062013806a3d897466a48017038801500bc05651840172558b0e1fc80162be9b3d005c0e243290d23f88fca011877a079400b00183660038b62004928a018804e008800a0054027a68a4d2989401700a829e08d83062d4a9a243190b2a6f87b61ee94620b5400b0038eea4a28eed001c00e2d880124a28022009800a0018015009c02a012401700a800e2d88012468a56224e8bb62a680020098016297928a0088ef61ba805a0dc828a00d802e04a803a01980421768075005c02a003804e00880160aa82b20ab82ce3aca70d009c02a0038b622ed8a5e0138b92) (ReplayFast.packedGroup 1 0x122001800e002804e00082ce01a9a95001c0060d9800e2d880120069462002928a008895600b81760058026))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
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
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  intro h16 h22 h64 h70 h78 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34868 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 5 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,11,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z176,(zb 42 5 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z176⟩,⟨(R u87 Z1182 87),(zp true [7,38,61] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,(zp true [28,47,61] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z386,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z386⟩,⟨Z1371,(zp true [11,37,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2873,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z605,(zp true [31,38] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1576,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3189,(zp false [9,20,23] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z962 u23 23),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,(zp true [26,31,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.1.2.2.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 2 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1198 87),(R (zp true [7,61,62] [] 0 0 (by decide)) u127 127),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,(zp true [31,37,38] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2762,(zp false [33,53] [40] 1 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨Z1404,(zp true [11,47,61] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.2.2.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [35,61] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1609 87),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.2.2.1.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 Z3269 64),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 33 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1000,(zp true [7,28,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1888,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1888,Z1888⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z328,(zb 57 4 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),Z328⟩,⟨(R u87 Z1237 87),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2067,(zp true [31,41,61] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R Z2809 u23 23),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u90 Z499 90)⟩,⟨Z1432,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u90 Z2990 90),(zp false [6,9,23] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1656,Z1656⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u64 Z3290 64),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 0 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1097 22),(zp true [7,35,47] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1968 u6 6),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2650,(zp false [23,53] [40] 1 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z353,(zp true [7,11] [32] 0 1 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z353⟩,⟨(R u90 Z1341 90),(zp true [11,31,35] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2087,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z2087,Z2087⟩,⟨(R u64 Z2845 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1507,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1507,Z1507⟩,⟨bk43.2.2.1.1.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3076,(zp false [6,23,33] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z809,(R (zp true [59,61] [16] 1 0 (by decide)) u124 124),Z809,Z809⟩,⟨Z1755,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3394,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 17 3 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,14,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1838,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),Z1838,Z1838⟩,⟨bk113.1.1.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z189,(zb 44 5 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z189⟩,⟨(R u87 Z1186 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z2020,Z2020⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z392 70),(zp true [11,37] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨Z1385,(zp true [11,38,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2175,(zp true [37,38,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2882,(zp false [3,23,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z610,(zp true [31,55] [16] 1 0 (by decide)),Z610,Z610⟩,⟨Z1584,(zp true [14,38,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.1.2,(zp false [3,27] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R (R Z3207 u94 94) u128 128),(zp false [9,23,53] [] 0 0 (by decide)),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 1 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z982,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z982,Z982⟩,⟨Z1873,(zp true [26,35,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 53 1 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u22 Z1212 22),(zp true [11,14,38] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2055,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨Z2772,(zp false [53,57] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z463,(zp true [14,41] [32] 0 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),Z463⟩,⟨Z1410,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [37,55] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1625,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,27] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 Z3273 64),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 4 (by decide)),(zp false [17,27,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1004,(zp true [7,31,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 59 2 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2073,(zp true [31,47,61] [] 0 0 (by decide)),Z2073,Z2073⟩,⟨Z2816,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1445,(zp true [14,26,28] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z756,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),Z756,Z756⟩,⟨(R Z1672 u94 94),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3322,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,(zb 38 5 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),Z141⟩,⟨(R u22 Z1104 22),(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u70 Z1979 70),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2654,(zp false [23,57] [46] 0 1 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z372,(zp true [7,31] [16] 1 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z372⟩,⟨(R u90 Z1348 90),(zp true [11,31,47] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2092,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z2092,Z2092⟩,⟨(R u64 Z2849 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z567,(zp true [28,41] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R Z1514 u94 94),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z813,(R (zp true [61,62] [16] 1 0 (by decide)) u127 127),Z813,Z813⟩,⟨Z1772,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1772,Z1772⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3417,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 1 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z883,(zp true [7,14,55] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1849,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u124 124) u127 127),Z1849,Z1849⟩,⟨bk49.1.2.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 47 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z193 u84 84)⟩,⟨(R u87 Z1190 87),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,(zp true [31,35,37] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z396,(zp true [11,55] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z396⟩,⟨Z1392,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1392,Z1392⟩,⟨Z2179,(R (zp true [37,38,62] [] 0 0 (by decide)) u127 127),Z2179,Z2179⟩,⟨Z2889,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨Z614,(zp true [31,61] [32] 0 1 (by decide)),Z614,Z614⟩,⟨(R Z1594 u23 23),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3213 64),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z992,(zp true [7,26,31] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1880,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Z1880,Z1880⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(m.conC 3 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R (R u70 Z296 70) u86 86)⟩,⟨(R u22 Z1216 22),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2059,(zp true [31,38,47] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨(R Z2782 u86 86),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [27,53,57] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1418,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk107.1.2.2.2.2.2,(zp true [38,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2968 u26 26),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1630,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,30] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3277 64),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 2 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1008,(zp true [7,31,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z340 87)⟩,⟨(R u90 Z1284 90),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2079,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z2079,Z2079⟩,⟨(R u87 Z2823 87),(zp false [3,17,18] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [19,62] [32] 0 1 (by decide)) u84 84) u127 127),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1467,(zp true [14,26,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3047 u124 124) u127 127),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z774,(zp true [47,61] [32] 0 1 (by decide)),Z774,Z774⟩,⟨(R (R Z1677 u94 94) u128 128),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u64 Z2449 64),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3351,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,(zb 41 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),Z159⟩,⟨(R u22 Z1113 22),(zp true [7,37,55] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1987 70),(zp true [28,38,55] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [7,38] [16] 1 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2097,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2097,Z2097⟩,⟨(R u64 Z2854 64),(zp false [3,20,23] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u22 Z1521 22),(zp true [14,31,61] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z817 78),(zp true [7,11,31] [] 0 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1780,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3434,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 5 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z957 u23 23),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1856,(zp true [26,28,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 48 2 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u87 Z1194 87),(zp true [7,55,61] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,(zp true [31,35,55] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u22 Z2749 22),(zp false [30,39] [46] 0 1 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z404,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z404⟩,⟨Z1397,(zp true [11,41,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2202,(zp true [37,41,61] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2893,(zp false [3,27,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z618,(zp true [35,38] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1601,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1601,Z1601⟩,⟨bk109.1.2.1.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3265 64),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(m.conC 5 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z996,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),Z996,Z996⟩,⟨Z1884,(zp true [26,41,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z305,(zb 57 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z305⟩,⟨Z1221,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1221,Z1221⟩,⟨Z2063,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z2063,Z2063⟩,⟨(R Z2786 u86 86),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨Z1422,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk107.1.2.2.1.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2978,(zp false [3,39,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u64 Z1638 64),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk109.2.1.2.1.2,(zp false [6,53] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u64 Z3281 64),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 1 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨(R u87 Z1082 87),(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,(zp true [28,31,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2646,(zp false [23,39] [40] 1 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z344,(zb 62 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z344⟩,⟨Z1306,(zp true [11,28,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2083,(zp true [35,37,38] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2840,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,55] [32] 0 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1471,(zp true [14,28,35] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3065 64),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2483,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2483,Z2483⟩,⟨Z3359,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,(zb 42 0 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),Z163⟩,⟨(R u87 Z1178 87),(zp true [7,38,41] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(zp true [28,41,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [27,39] [40] 1 0 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z382 70),(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u70 Z382 70)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2101,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z2101,Z2101⟩,⟨Z2867,(zp false [3,20,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z596,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z596,Z596⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [14,35,61] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 Z3169 64),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z821,(zp true [7,11,41] [] 0 0 (by decide)),Z821,Z821⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3462,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 0 (by decide)),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 44 0 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z182⟩,⟨(R u87 Z1183 87),(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2015,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z2015,Z2015⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z387,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z387⟩,⟨Z1377,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1377,Z1377⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [35,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2876,(zp false [3,23,30] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z607,(zp true [31,41] [32] 0 1 (by decide)),Z607,Z607⟩,⟨Z1578,(zp true [14,37,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23] [40] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3201,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 2 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z979 87),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1866,(zp true [26,31,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 3 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨(R u87 Z1199 87),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2052,(zp true [31,37,41] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2763,(zp false [39,54] [46] 0 1 (by decide)),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨Z1407,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1407,Z1407⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1612 87),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 33 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1001,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1889,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨bk113.2.1.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 2 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨Z1247,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1247,Z1247⟩,⟨Z2068,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z2068,Z2068⟩,⟨(R Z2810 u23 23),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u90 Z501 90)⟩,⟨Z1433,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1433,Z1433⟩,⟨bk107.2.1.1.1.2.1,(zp true [38,55,61] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2991 90),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [41,55] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1657,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1657,Z1657⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3317,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 1 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1099 22),(zp true [7,35,55] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1969 u6 6),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2651,(zp false [23,53] [46] 0 1 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z359,(zp true [7,14] [32] 0 1 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z359⟩,⟨(R u90 Z1342 90),(zp true [11,31,37] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2089,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z2089,Z2089⟩,⟨Z2846,(zp false [3,17,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1509,(zp true [14,31,35] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.1.2.2,(zp true [47,55,61] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3105,(zp false [6,23,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z810,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z810,Z810⟩,⟨Z1756,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3395,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 4 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,14,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1840,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(zp false [17,53] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),(m.conC 4 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R u87 Z1187 87),(zp true [7,41,61] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z2021,Z2021⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u70 Z393 70),(zp true [11,38] [32] 0 1 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),(R u70 Z393 70)⟩,⟨Z1387,(zp true [11,38,55] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2176,(zp true [37,38,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2885,(zp false [3,23,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z611,(zp true [31,55] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1585,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R (R Z3208 u94 94) u128 128),(zp false [9,23,54] [] 0 0 (by decide)),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 24 2 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z35⟩,⟨(R Z986 u84 84),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1875,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨bk113.1.2.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z286 70),(zb 54 0 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u70 Z286 70)⟩,⟨(R u22 Z1213 22),(zp true [11,14,55] [] 0 0 (by decide)),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2056,(zp true [31,37,61] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2774,(zp false [53,57] [46] 0 1 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z474,(zp true [14,47] [32] 0 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z474⟩,⟨Z1411,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1411,Z1411⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2942,(zp false [3,30,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1626,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨bk109.2.2.1.1.1,(zp false [6,27] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 Z3274 64),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 33 5 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),Z88⟩,⟨Z1005,(zp true [7,31,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z333,(m.conC 8 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z333⟩,⟨(R Z1279 u26 26),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z512,(R (R (zp true [19,59] [16] 1 0 (by decide)) u84 84) u124 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z512⟩,⟨(R u90 Z1451 90),(zp true [14,26,31] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2241 107),(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z767,(zp true [47,55] [16] 1 0 (by decide)),Z767,Z767⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3324,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,(zb 39 2 (by decide)),(zp false [17,33,53] [] 0 0 (by decide)),Z148⟩,⟨(R u22 Z1106 22),(zp true [7,37,38] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u70 Z1982 70),(zp true [28,37,55] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2660,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zp true [7,31] [32] 0 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z374 u6 6) u16 16)⟩,⟨(R u90 Z1349 90),(zp true [11,31,55] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2093,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z2093,Z2093⟩,⟨Z2850,(zp false [3,18,39] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z579,(zp true [28,47] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R Z1515 u94 94),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1774,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2505 49),(zp false [17,18] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 2 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R Z907 u26 26),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1850,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u127 127),Z1850,Z1850⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 3 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1191 87),(zp true [7,47,61] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,(zp true [31,35,38] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2731,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z397,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z397⟩,⟨Z1393,(zp true [11,41,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2195,(zp true [37,41,47] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R Z2890 u128 128),(zp false [3,27,30] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z615,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z615,Z615⟩,⟨(R Z1596 u23 23),(zp true [14,47,55] [] 0 0 (by decide)),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk109.1.2.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3216 64),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 2 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z993,(zp true [7,26,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1881,(zp true [26,38,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.1.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 54 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z300⟩,⟨(R u22 Z1217 22),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2060,(zp true [31,38,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2783 u86 86),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,61] [32] 0 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1419,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2970 u26 26),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [38,41] [32] 0 1 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u64 Z1632 64),(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk109.2.1.2.2.1,(zp false [6,39] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3278 64),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 35 3 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1009,(zp true [7,31,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1939,(zp true [28,31,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2626,(zp false [23,30] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z341,(m.conC 7 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z341⟩,⟨(R u90 Z1286 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z2080,Z2080⟩,⟨(R u87 Z2829 87),(zp false [3,17,20] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1468,(zp true [14,26,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3053 64),(zp false [6,17,20] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z775,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z775,Z775⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2457 u16 16),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,(zb 41 2 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z160⟩,⟨(R u87 Z1175 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1988 70),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2677 u84 84),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [7,47] [16] 1 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2098,(zp true [35,47,55] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨(R u64 Z2855 64),(zp false [3,20,27] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z589,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z589,Z589⟩,⟨Z1523,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u127 127),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3153 u127 127),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u78 Z818 78),(zp true [7,11,35] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1781,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u84 84) u124 124),Z1781,Z1781⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3436,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z958 u23 23),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1858,(zp true [26,28,61] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,27] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 48 4 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u87 Z1195 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨(R u22 Z2750 22),(zp false [30,51] [46] 0 1 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z406,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z406⟩,⟨Z1398,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1398,Z1398⟩,⟨Z2203,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z2203,Z2203⟩,⟨bk49.2.2.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1603 87),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3266 64),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z997,(zp true [7,28,31] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1885,(zp true [26,47,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 57 1 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),Z309⟩,⟨(R Z1226 u23 23),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2064,(zp true [31,41,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2787,(zp false [3,9,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u78 Z496 78)⟩,⟨Z1423,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u90 Z2979 90),(zp false [3,51,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z724,(zp true [38,61] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u64 Z1640 64),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3282 64),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 37 2 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1083 87),(zp true [7,35,37] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1965 u6 6),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2647,(zp false [23,39] [46] 0 1 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z345 87),(zb 62 4 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨(R u90 Z1335 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2084,(zp true [35,37,41] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2841,(zp false [3,17,30] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(zp false [33,39,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1477,(zp true [14,28,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3067,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z806 78),(zp true [55,61] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1731,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),Z1731,Z1731⟩,⟨(R Z2484 u128 128),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3382,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z164,(zb 42 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z164⟩,⟨(R u87 Z1179 87),(zp true [7,38,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1997,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1997,Z1997⟩,⟨Z2681,(zp false [27,51] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u70 Z383 70)⟩,⟨Z1360,(zp true [11,35,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2869,(zp false [3,20,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z597,(zp true [31,35] [32] 0 1 (by decide)),Z597,Z597⟩,⟨Z1572,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u64 Z3171 64),(zp false [9,17,23] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z822,(zp true [7,11,47] [] 0 0 (by decide)),Z822,Z822⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3463,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 1 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1833,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 44 1 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),Z185⟩,⟨(R u87 Z1184 87),(zp true [7,41,47] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z2017,Z2017⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z390 70),(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u70 Z390 70)⟩,⟨Z1378,(zp true [11,37,61] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2155,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Z2155,Z2155⟩,⟨Z2878,(zp false [3,23,39] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z608,(zp true [31,47] [16] 1 0 (by decide)),Z608,Z608⟩,⟨Z1579,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1579,Z1579⟩,⟨bk109.1.2.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3205 u128 128),(zp false [9,20,53] [] 0 0 (by decide)),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 23 4 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R u87 Z980 87),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1869,Z1869⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 51 4 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1200 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2053,(zp true [31,37,47] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2768,(zp false [51,53] [40] 1 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z455,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z455⟩,⟨Z1408,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u87 Z1615 87),(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.1.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 2 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1002,(zp true [7,28,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1890,(zp true [26,55,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 59 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z330⟩,⟨(R (R Z1253 u84 84) u86 86),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2069,(zp true [31,47,55] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨(R Z2811 u23 23),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z2993 u124 124),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z750,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z750,Z750⟩,⟨Z1659,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1659,Z1659⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3318,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1100 22),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u70 Z1973 70),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2652,(zp false [23,54] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z360,(zp true [7,28] [16] 1 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z360⟩,⟨(R u90 Z1343 90),(zp true [11,31,38] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2090,(zp true [35,38,47] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2847,(zp false [3,18,23] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z559,(zp true [28,38] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1510,(zp true [14,31,37] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z811,(R (R (zp true [59,62] [16] 1 0 (by decide)) u124 124) u127 127),Z811,Z811⟩,⟨Z1768,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3399,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 5 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1841,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),Z1841,Z1841⟩,⟨Z2522,(zp false [17,53] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),(zb 47 0 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨(R u87 Z1188 87),(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2025,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2025,Z2025⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z394 70),(zp true [11,41] [32] 0 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R u70 Z394 70)⟩,⟨Z1388,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨Z2177,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨(R Z2887 u128 128),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z612,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z612,Z612⟩,⟨Z1588,(zp true [14,41,55] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3209 u94 94),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 3 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z990,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z990,Z990⟩,⟨Z1876,(zp true [26,37,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,27] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 54 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u22 Z1214 22),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2057,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),Z2057,Z2057⟩,⟨Z2777,(zp false [3,6,17] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,55] [16] 1 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(zp false [3,33,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [37,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1627,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u64 Z3275 64),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 35 0 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1006,(zp true [7,31,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z334 87),(zb 59 5 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u87 Z334 87)⟩,⟨(R u90 Z1281 90),(zp true [11,26,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2077,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z2077,Z2077⟩,⟨Z2819,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [19,59] [32] 0 1 (by decide)) u84 84) u124 124),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨(R (R Z1464 u84 84) u124 124),(zp true [14,26,38] [] 0 0 (by decide)),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2242,(zp true [41,47,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z772,(zp true [47,55] [32] 0 1 (by decide)),Z772,Z772⟩,⟨(R (R Z1674 u94 94) u128 128),(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3326,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z156,(zb 39 4 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z156⟩,⟨(R u22 Z1108 22),(zp true [7,37,41] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u70 Z1984 70),(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2666,(zp false [24,30] [46] 0 1 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [7,35] [32] 0 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1353 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2094,(zp true [35,41,55] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R u64 Z2851 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1516 u94 94),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z815 78),(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1778,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨bk113.1.1.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3432,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 3 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z932 u84 84) u86 86),(zp true [7,14,61] [] 0 0 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1852,(zp true [26,28,31] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk49.1.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 10 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u87 Z1192 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,(zp true [31,35,41] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2734,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z398,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z398⟩,⟨Z1394,(zp true [11,41,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2198,(zp true [37,41,55] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨(R Z2891 u128 128),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z616,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z616,Z616⟩,⟨Z1599,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3220 64),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 30 2 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z994,(zp true [7,26,55] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1882,(zp true [26,38,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2574,(zp false [20,30] [46] 0 1 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z302,(m.conC 9 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z302⟩,⟨Z1218,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1218,Z1218⟩,⟨Z2061,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z2061,Z2061⟩,⟨(R Z2784 u86 86),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u78 Z486 78)⟩,⟨Z1420,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk107.2.1.1.1.1,(zp true [38,41,61] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z2971 u26 26),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [38,47] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u64 Z1634 64),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u64 Z3279 64),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 5 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1042,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1943,(zp true [28,31,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2628,(zp false [23,33] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),(zb 62 0 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨(R u90 Z1287 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2081,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z2081,Z2081⟩,⟨(R u87 Z2832 87),(zp false [3,17,23] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨Z1469,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1469,Z1469⟩,⟨bk43.2.1.2.1.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3057 64),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z776,(R (zp true [55,59] [16] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2479,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3353,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,(zb 41 3 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),Z161⟩,⟨(R u87 Z1176 87),(zp true [7,37,61] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u70 Z1989 70),(zp true [28,38,61] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [27,30] [40] 1 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z380 70),(zp true [7,47] [32] 0 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),(R u70 Z380 70)⟩,⟨(R u90 Z1357 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2099,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z2099,Z2099⟩,⟨(R u64 Z2857 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [28,61] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u22 Z1528 22),(zp true [14,35,55] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk45.1.2.2.2.1,(zp false [20] [40,46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3158,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z819 78),(zp true [7,11,37] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1782,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3439,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 3 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z959 u23 23),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1859,Z1859⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 51 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1196 87),(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,(zp true [31,35,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u22 Z2754 22),(zp false [30,53] [46] 0 1 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1399,(zp true [11,47,55] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2204,(zp true [37,47,55] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2916,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [35,55] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1604,(zp true [14,55,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 Z2328 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3267 64),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 2 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z998,(zp true [7,28,35] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1886,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z324 u23 23),(zb 57 2 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R Z324 u23 23)⟩,⟨(R u87 Z1235 87),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2065,(zp true [31,41,55] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2795,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [19,37] [16] 1 0 (by decide)) u84 84),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1430,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1430,Z1430⟩,⟨bk107.1.2.2.1.1,(zp true [38,47,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u90 Z2982 90),(zp false [3,51,57] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [38,62] [16] 1 0 (by decide)) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1643 64),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [9,17] [40] 1 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3283 64),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 37 3 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨(R Z1093 u86 86),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1966 u6 6),(zp true [28,35,37] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2648,(zp false [23,51] [40] 1 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),(zb 62 5 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨(R u90 Z1336 90),(zp true [11,28,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2085,(zp true [35,37,47] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u64 Z2842 64),(zp false [3,17,33] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(zp false [33,51,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1503,(zp true [14,28,55] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3069 64),(zp false [6,20,53] [] 0 0 (by decide)),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [55,62] [16] 1 0 (by decide)) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1742,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨(R Z2485 u128 128),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3392,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,(zb 42 2 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z165⟩,⟨(R u87 Z1180 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2000,(zp true [28,47,55] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk49.2.2.1.1.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z384,(R (zp true [7,62] [16] 1 0 (by decide)) u127 127),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z384⟩,⟨Z1362,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [35,55,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2870,(zp false [3,20,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z599,(zp true [31,37] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1573,(zp true [14,37,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z823,(zp true [7,11,55] [] 0 0 (by decide)),Z823,Z823⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3464,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 2 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,14,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1837,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Z1837,Z1837⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 44 2 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨(R u87 Z1185 87),(zp true [7,41,55] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,(zp true [28,55,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u70 Z391 70),(zp true [11,31] [32] 0 1 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨Z1383,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z1383,Z1383⟩,⟨Z2173,(zp true [37,38,41] [] 0 0 (by decide)),Z2173,Z2173⟩,⟨Z2879,(zp false [3,23,51] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z609,(zp true [31,47] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1582,(zp true [14,38,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.1.1,(zp false [3,27] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u87 Z981 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1870,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1870,Z1870⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 51 5 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1201,(zp true [11,14,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2054,(zp true [31,37,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2771,(zp false [53,54] [46] 0 1 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z459,(zp true [14,38] [32] 0 1 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z459⟩,⟨Z1409,(zp true [11,55,61] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.1,(zp true [37,55,61] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [37,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1621 u127 127),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3272 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 3 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1003,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),Z1003,Z1003⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z331,(zb 59 1 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z331⟩,⟨(R Z1276 u26 26),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2072,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z2072,Z2072⟩,⟨(R Z2812 u23 23),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1442 90),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z755,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z755,Z755⟩,⟨Z1668,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1668,Z1668⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3320,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,(zb 38 3 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),Z139⟩,⟨(R u22 Z1102 22),(zp true [7,35,61] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u70 Z1976 70),(zp true [28,35,61] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2653,(zp false [23,54] [46] 0 1 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z363,(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z363⟩,⟨(R u90 Z1347 90),(zp true [11,31,41] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2091,(zp true [35,38,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u64 Z2848 64),(zp false [3,18,27] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z565,(zp true [28,38] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R Z1513 u94 94),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.2.1.1,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z812,(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),Z812,Z812⟩,⟨Z1769,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),Z1769,Z1769⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3412,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 0 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,14,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1847,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),Z1847,Z1847⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 47 1 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z192 u84 84)⟩,⟨(R u87 Z1189 87),(zp true [7,47,55] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2026,(R (zp true [28,61,62] [] 0 0 (by decide)) u127 127),Z2026,Z2026⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z395 70),(zp true [11,47] [32] 0 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u70 Z395 70)⟩,⟨Z1391,(zp true [11,38,61] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2178,(zp true [37,38,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2888 u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z613,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z613,Z613⟩,⟨Z1591,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z991,(zp true [7,26,28] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1879,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨bk113.2.1.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 54 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u22 Z1215 22),(zp true [11,14,61] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2058,(zp true [31,38,41] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2781,(zp false [3,6,18] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,55] [32] 0 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R Z483 u26 26)⟩,⟨Z1413,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2958,(zp false [3,33,51] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (zp true [37,62] [16] 1 0 (by decide)) u127 127),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u64 Z1629 64),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk109.2.2.1.1.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R u64 Z3276 64),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1007,(zp true [7,31,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,31,35] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(m.conC 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z336 87)⟩,⟨(R u90 Z1283 90),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2078,(zp true [31,55,61] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u87 Z2820 87),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1466,(zp true [14,26,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z773,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z773,Z773⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2435,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2435,Z2435⟩,⟨Z3339,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,(zb 41 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),Z158⟩,⟨(R u22 Z1110 22),(zp true [7,37,47] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u70 Z1985 70),(zp true [28,38,47] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2675 u124 124),(zp false [24,53] [40] 1 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,31,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2095,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z2095,Z2095⟩,⟨Z2852,(zp false [3,18,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),(zp true [28,55] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2294 u124 124),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z816 78),(zp true [7,11,28] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1779,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3433,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 4 (by decide)),(zp false [17,18,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z936,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z936,Z936⟩,⟨Z1853,(zp true [26,28,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,23] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 47 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u87 Z1193 87),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,(zp true [31,35,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2748,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z399,(zp true [11,61] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z399⟩,⟨Z1395,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨Z2201,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2201,Z2201⟩,⟨(R Z2892 u128 128),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z617,(zp true [35,37] [32] 0 1 (by decide)),Z617,Z617⟩,⟨(R u87 Z1600 87),(zp true [14,47,61] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.1.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3237,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 30 3 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z995,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1883,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1883,Z1883⟩,⟨Z2575,(zp false [20,33] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z304,(zb 56 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z304⟩,⟨Z1219,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1219,Z1219⟩,⟨Z2062,(zp true [31,38,61] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2785 u86 86),(zp false [3,6,51] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1421,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2972 u26 26),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [38,55] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1636,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3280 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 37 0 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨(R Z1068 u23 23),(zp true [7,31,61] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2645,(zp false [23,33] [46] 0 1 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R u87 Z343 87),(m.conC 6 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨Z1293,(zp true [11,28,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2082,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z2082,Z2082⟩,⟨(R Z2834 u127 127),(zp false [3,17,27] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,55] [16] 1 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1470,(zp true [14,28,31] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.2.2.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [55,59] [32] 0 0 (by decide)) u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2482 u128 128),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3357,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,(zb 41 5 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),Z162⟩,⟨(R u87 Z1177 87),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1990,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1990,Z1990⟩,⟨(R (R Z2679 u84 84) u124 124),(zp false [27,30] [46] 0 1 (by decide)),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z381 70),(zp true [7,55] [32] 0 1 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),(R u70 Z381 70)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,35,55] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2100,(zp true [35,47,61] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨(R u64 Z2858 64),(zp false [3,20,33] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u22 Z1534 22),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3160 64),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z820,(zp true [7,11,38] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1784,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Z1784,Z1784⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3460,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 0 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z960,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z960,Z960⟩,⟨Z1862,(zp true [26,31,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1197 87),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z2050,Z2050⟩,⟨Z2755,(zp false [30,54] [46] 0 1 (by decide)),Z2755,Z2755⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1403,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨Z2206,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2206,Z2206⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1606 87),(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3268 64),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 11 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z999,(zp true [7,28,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1887,(zp true [26,47,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.1.1.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z325 u23 23),(zb 57 3 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z325 u23 23)⟩,⟨(R u87 Z1236 87),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2066,Z2066⟩,⟨Z2801,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u78 Z498 78)⟩,⟨Z1431,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2989,(zp false [3,53,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1646 u16 16),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2382,(zp false [9,20] [40] 1 0 (by decide)),Z2382,Z2382⟩,⟨(R u64 Z3284 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 5 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1096 22),(zp true [7,35,41] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1967 u6 6),(zp true [28,35,38] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2649,(zp false [23,51] [46] 0 1 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z348,(zb 63 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z348⟩,⟨(R u90 Z1337 90),(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(zp true [35,37,55] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2843,(zp false [3,17,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,31] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1506,(zp true [14,28,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z808,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),Z808,Z808⟩,⟨Z1754,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1754,Z1754⟩,⟨(R Z2486 u128 128),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3393,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z174,(zb 42 3 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z174⟩,⟨(R u87 Z1181 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2006,Z2006⟩,⟨bk49.2.2.1.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z385,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z385⟩,⟨Z1365,(zp true [11,37,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2872,(zp false [3,23,27] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z603,(zp true [31,37] [32] 0 1 (by decide)),Z603,Z603⟩,⟨Z1575,(zp true [14,37,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(zp false [3,20] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z828,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z828,Z828⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3465,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
